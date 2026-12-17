#!/usr/bin/env python3
"""
Independent Deterministic Verifier for Erdős Problem #699.

Conjecture (#699, main):
  For every integer n >= 4 and 1 <= i < j <= n // 2, there exists a prime p >= i
  such that p | gcd(C(n, i), C(n, j)).

Strict variant (OEIS A399402):
  Whether there always exists a prime p > i such that p | gcd(C(n, i), C(n, j)).

Zero floating-point arithmetic. Zero heuristics. Two independent verification
engines cross-checked on all n <= 25000.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path
from typing import Any

# Deterministic Miller-Rabin threshold for bases [2..37] (Sorenson & Webster, 2015)
DETERMINISTIC_MR_LIMIT = 3317044064679887385961981
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
DIRECT_COMB_MAX_N = 25000


def is_exact_int(x: Any) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def validate_domain(n: Any, i: Any, j: Any) -> tuple[bool, str | None]:
    if not (is_exact_int(n) and is_exact_int(i) and is_exact_int(j)):
        return False, "n, i, j must be exact integers (not bool/float)"
    if n < 4:
        return False, "n must be >= 4"
    if i < 1:
        return False, "i must be >= 1"
    if i >= j:
        return False, "must satisfy i < j"
    if 2 * j > n:
        return False, "must satisfy 2 * j <= n"
    return True, None


def is_prime_deterministic(n: int) -> bool:
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False
    if n < 41 * 41:
        return True
    if n >= DETERMINISTIC_MR_LIMIT:
        raise ValueError(f"Integer {n} exceeds deterministic Miller-Rabin bound")

    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1

    for a in MR_BASES:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _pollard_rho_split(n: int) -> int:
    if (n & 1) == 0:
        return 2
    for c in range(1, 200):
        x = 2 + (c % (n - 2))
        y = x
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if 1 < d < n:
            return d
    # Fallback deterministic trial division if Pollard-rho loops exhausted
    limit = math.isqrt(n)
    f = 3
    while f <= limit:
        if n % f == 0:
            return f
        f += 2
    return n


def factor_exact(n: int) -> dict[int, int]:
    """Return exact prime factorization of integer n >= 1 with postcondition check."""
    if n < 1:
        raise ValueError(f"Cannot factor n={n} < 1")
    original = n
    factors: dict[int, int] = {}

    for p in (2, 3, 5):
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p

    # Wheel trial division up to 1000
    d = 7
    inc = (4, 2, 4, 2, 4, 6, 2, 6)
    idx = 0
    while d <= 1000 and d * d <= n:
        if n % d == 0:
            cnt = 0
            while n % d == 0:
                cnt += 1
                n //= d
            factors[d] = factors.get(d, 0) + cnt
        d += inc[idx]
        idx = (idx + 1) & 7

    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime_deterministic(m):
            factors[m] = factors.get(m, 0) + 1
        else:
            split = _pollard_rho_split(m)
            if split == m:
                raise RuntimeError(f"Failed to split composite integer {m}")
            stack.append(split)
            stack.append(m // split)

    # Mandatory exact postcondition
    prod = 1
    for p, e in factors.items():
        if not is_prime_deterministic(p):
            raise AssertionError(f"Non-prime factor {p} produced")
        prod *= p ** e
    if prod != original:
        raise AssertionError(f"Factorization product mismatch: {prod} != {original}")
    return factors


def vp_factorial(m: int, p: int) -> int:
    cnt = 0
    while m >= p:
        m //= p
        cnt += m
    return cnt


def vp_binom(n: int, k: int, p: int) -> int:
    if k < 0 or k > n:
        return 0
    return vp_factorial(n, p) - vp_factorial(k, p) - vp_factorial(n - k, p)


def primes_below(limit: int) -> list[int]:
    if limit <= 2:
        return []
    sieve = bytearray([1]) * limit
    sieve[0] = 0
    sieve[1] = 0
    for p in range(2, math.isqrt(limit - 1) + 1):
        if sieve[p]:
            sieve[p * p : limit : p] = bytearray(len(range(p * p, limit, p)))
    return [idx for idx, val in enumerate(sieve) if val]


def verify_direct_comb(n: int, i: int, j: int) -> dict[str, Any]:
    """Engine 1: exact math.comb + math.gcd + stripping primes < i (for n <= 25000)."""
    if n > DIRECT_COMB_MAX_N:
        raise ValueError(f"Engine 1 restricted to n <= {DIRECT_COMB_MAX_N}, got {n}")
    g = math.gcd(math.comb(n, i), math.comb(n, j))
    rem = g
    for q in primes_below(i):
        while rem % q == 0:
            rem //= q
    g_ge_i = rem
    main_holds = g_ge_i > 1

    g_gt_i = g_ge_i
    if is_prime_deterministic(i):
        while g_gt_i % i == 0:
            g_gt_i //= i
    strict_holds = g_gt_i > 1
    return {
        "engine": "direct_comb",
        "main_holds": main_holds,
        "strict_holds": strict_holds,
        "g_ge_i": g_ge_i,
        "g_gt_i": g_gt_i,
    }


def verify_kummer_exact(n: int, i: int, j: int) -> dict[str, Any]:
    """Engine 2: exact factorization of {n - r : 0 <= r < i} + Kummer/Legendre valuations."""
    candidate_primes: set[int] = set()
    for r in range(i):
        fac = factor_exact(n - r)
        for p in fac:
            if p >= i:
                candidate_primes.add(p)

    witnesses: dict[int, dict[str, int]] = {}
    for p in sorted(candidate_primes):
        v_i = vp_binom(n, i, p)
        v_j = vp_binom(n, j, p)
        if v_i > 0 and v_j > 0:
            witnesses[p] = {
                "vp_binom_ni": v_i,
                "vp_binom_nj": v_j,
                "vp_gcd": min(v_i, v_j),
            }

    witness_primes = sorted(witnesses.keys())
    strict_primes = [p for p in witness_primes if p > i]
    return {
        "engine": "kummer_exact",
        "main_holds": len(witness_primes) > 0,
        "strict_holds": len(strict_primes) > 0,
        "witness_primes_ge_i": witness_primes,
        "strict_primes_gt_i": strict_primes,
        "max_prime_ge_i": max(witness_primes) if witness_primes else None,
        "witness_valuations": witnesses,
    }


def verify_triple(n: Any, i: Any, j: Any, cross_check_direct: bool = True) -> dict[str, Any]:
    valid, err = validate_domain(n, i, j)
    if not valid:
        return {
            "n": n,
            "i": i,
            "j": j,
            "valid_domain": False,
            "error": err,
        }

    kummer_res = verify_kummer_exact(n, i, j)
    result: dict[str, Any] = {
        "n": n,
        "i": i,
        "j": j,
        "valid_domain": True,
        "main_holds": kummer_res["main_holds"],
        "strict_holds": kummer_res["strict_holds"],
        "witness_primes_ge_i": kummer_res["witness_primes_ge_i"],
        "strict_primes_gt_i": kummer_res["strict_primes_gt_i"],
        "max_prime_ge_i": kummer_res["max_prime_ge_i"],
        "witness_valuations": kummer_res["witness_valuations"],
        "cross_checked_direct": False,
    }

    if cross_check_direct and n <= DIRECT_COMB_MAX_N:
        direct_res = verify_direct_comb(n, i, j)
        if direct_res["main_holds"] != kummer_res["main_holds"]:
            raise AssertionError(
                f"Engine mismatch on main_holds for {(n, i, j)}: "
                f"{direct_res['main_holds']} != {kummer_res['main_holds']}"
            )
        if direct_res["strict_holds"] != kummer_res["strict_holds"]:
            raise AssertionError(
                f"Engine mismatch on strict_holds for {(n, i, j)}: "
                f"{direct_res['strict_holds']} != {kummer_res['strict_holds']}"
            )
        # Reconstruct exact p>=i part of gcd from Engine 2 and verify equality with Engine 1's g_ge_i
        prod_ge_i = 1
        for p, vals in kummer_res["witness_valuations"].items():
            prod_ge_i *= p ** vals["vp_gcd"]
        if prod_ge_i != direct_res["g_ge_i"]:
            raise AssertionError(
                f"Engine mismatch on g_ge_i for {(n, i, j)}: "
                f"direct={direct_res['g_ge_i']} != kummer={prod_ge_i}"
            )
        result["cross_checked_direct"] = True

    return result


def run_benchmarks(path: Path) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    failures: list[dict[str, Any]] = []
    checked = {"strict_exceptions": 0, "positive_controls": 0, "invalid_inputs": 0}

    for item in data["strict_exceptions_A399402"]:
        res = verify_triple(item["n"], item["i"], item["j"])
        checked["strict_exceptions"] += 1
        if (
            not res["valid_domain"]
            or res["main_holds"] != item["expected_main_holds"]
            or res["strict_holds"] != item["expected_strict_holds"]
            or res["max_prime_ge_i"] != item["expected_max_prime_ge_i"]
        ):
            failures.append({"kind": "strict_exception", "item": item, "got": res})

    for item in data["positive_controls"]:
        res = verify_triple(item["n"], item["i"], item["j"])
        checked["positive_controls"] += 1
        if (
            not res["valid_domain"]
            or res["main_holds"] != item["expected_main_holds"]
            or res["strict_holds"] != item["expected_strict_holds"]
        ):
            failures.append({"kind": "positive_control", "item": item, "got": res})

    for item in data["invalid_inputs"]:
        res = verify_triple(item["n"], item["i"], item["j"])
        checked["invalid_inputs"] += 1
        if res["valid_domain"]:
            failures.append({"kind": "invalid_input", "item": item, "got": res})

    return {
        "passed": len(failures) == 0,
        "checked": checked,
        "failures": failures,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Independent deterministic verifier for Erdős #699")
    parser.add_argument("--triple", nargs=3, type=int, metavar=("N", "I", "J"), help="Verify single triple (n, i, j)")
    parser.add_argument("--benchmarks", type=Path, help="Run benchmark JSON suite")
    parser.add_argument("--batch-json", type=Path, help="Verify list of {n, i, j} triples in JSON")
    args = parser.parse_args()

    if args.triple:
        res = verify_triple(args.triple[0], args.triple[1], args.triple[2])
        print(json.dumps(res, indent=2))
        if not res["valid_domain"] or not res["main_holds"]:
            return 1
        return 0

    if args.benchmarks:
        report = run_benchmarks(args.benchmarks)
        print(json.dumps(report, indent=2))
        return 0 if report["passed"] else 1

    if args.batch_json:
        triples = json.loads(args.batch_json.read_text(encoding="utf-8"))
        out = []
        all_main_hold = True
        for entry in triples:
            if isinstance(entry, dict):
                res = verify_triple(entry["n"], entry["i"], entry["j"])
            else:
                res = verify_triple(entry[0], entry[1], entry[2])
            if not res.get("valid_domain") or not res.get("main_holds"):
                all_main_hold = False
            out.append(res)
        print(json.dumps({"count": len(out), "all_main_hold": all_main_hold, "results": out}, indent=2))
        return 0

    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
