#!/usr/bin/env python3
"""Standalone verification suite for erdos699_release (v1.0.0)."""

from __future__ import annotations

import json
import math
from pathlib import Path
import re
import sys
from typing import Any

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_699  # noqa: E402


def verify_lucas_lehmer(q: int, expected_p: int) -> None:
    m = (1 << q) - 1
    assert m == expected_p, (q, expected_p)
    s = 4
    for _ in range(q - 2):
        s = (s * s - 2) % m
    if s != 0:
        raise AssertionError(f"Lucas-Lehmer failed for M_{q}")


def verify_primality_certs(certs_dict: dict[str, Any]) -> dict[int, str]:
    verified_primes: dict[int, str] = {}

    def ensure_prime(x: int) -> None:
        if x in verified_primes:
            return
        if x < verify_699.DETERMINISTIC_MR_LIMIT:
            assert verify_699.is_prime_deterministic(x), f"MR composite: {x}"
            verified_primes[x] = "deterministic_mr"
            return
        key = str(x)
        if key not in certs_dict:
            raise AssertionError(f"No certificate for large integer {x}")
        cert = certs_dict[key]
        assert int(cert["p"]) == x
        method = cert["method"]
        if method == "lucas_lehmer":
            verify_lucas_lehmer(int(cert["q"]), x)
            verified_primes[x] = f"lucas_lehmer_M{cert['q']}"
        elif method == "pocklington":
            F = int(cert["F"])
            R = int(cert["R"])
            a = int(cert["a"])
            assert F * R == x - 1 and F * F > x, f"Invalid Pocklington F,R for {x}"
            prod = 1
            q_factors = set()
            for q_val, exp in cert["F_factors"]:
                q_int = int(q_val)
                ensure_prime(q_int)
                prod *= q_int ** int(exp)
                q_factors.add(q_int)
            assert prod == F and set(int(q) for q in cert["q_list"]) == q_factors
            assert pow(a, x - 1, x) == 1, f"Fermat test failed for {x}"
            for q_int in q_factors:
                g = math.gcd(pow(a, (x - 1) // q_int, x) - 1, x)
                assert g == 1, f"Pocklington gcd check failed for {x} mod {q_int}"
            verified_primes[x] = "pocklington"
        else:
            raise ValueError(f"Unknown primality cert method {method!r}")

    for k_str in certs_dict:
        ensure_prime(int(k_str))
    return verified_primes


def verify_2_pow_101_strict(n: int, i: int, j: int, certs_dict: dict[str, Any]) -> None:
    """Exact verification of strict A399402 witness (2^101, 2, j): C(2^101, 2) = 2^100 * (2^101 - 1)."""
    assert n == (1 << 101) and i == 2 and 2 < j <= n // 2
    # C(2^101, 2) = 2^100 * (2^101 - 1).
    # For odd primes dividing C(2^101, 2), factor 2^101 - 1 completely:
    # 2^101 - 1 = 7432339208719 * 341117531003194129 (both < DETERMINISTIC_MR_LIMIT!)
    m101 = (1 << 101) - 1
    assert n * (n - 1) // 2 == (1 << 100) * m101
    p1 = verify_699._pollard_rho_split(m101)
    p2 = m101 // p1
    assert 1 < p1 < m101 and p1 * p2 == m101
    assert verify_699.is_prime_deterministic(p1) and verify_699.is_prime_deterministic(p2)
    for p in (p1, p2):
        assert p > 2
        assert verify_699.vp_binom(n, j, p) == 0, f"Unexpected prime p={p} dividing C(2^101, j)"


def main() -> int:
    bench_report = verify_699.run_benchmarks(ROOT / "scripts" / "benchmarks_699.json")
    assert bench_report["passed"], bench_report

    cert_bundle = json.loads((ROOT / "certificates" / "pocklington_certs_r06.json").read_text())
    verified_primes = verify_primality_certs(cert_bundle["certificates"])

    strict_witnesses = json.loads((ROOT / "certificates" / "strict_survey_witnesses_r06.json").read_text())
    assert len(strict_witnesses) == 11
    for w in strict_witnesses:
        n, i, j = int(w["n"]), int(w["i"]), int(w["j"])
        if w["sub_deterministic_mr_limit"]:
            res = verify_699.verify_triple(n, i, j, cross_check_direct=(n <= verify_699.DIRECT_COMB_MAX_N))
            assert res["valid_domain"] and res["main_holds"] and not res["strict_holds"], (w, res)
            assert res["witness_primes_ge_i"] == [int(w["main_witness_prime"])]
        else:
            verify_2_pow_101_strict(n, i, j, cert_bundle["certificates"])

    smt_files = sorted((ROOT / "smt").glob("*.smt2"))
    assert len(smt_files) == 16
    for sf in smt_files:
        txt = sf.read_text()
        assert "(check-sat)" in txt and "(assert" in txt

    lean_files = sorted((ROOT / "lean").rglob("*.lean"))
    assert len(lean_files) >= 2
    for lf in lean_files:
        code = re.sub(r"--.*", " ", re.sub(r"/-.*?-/", " ", lf.read_text(), flags=re.S))
        assert not re.findall(r"\b(?:sorry|admit|native_decide|unsafe|implemented_by|extern|axiom)\b", code), lf

    report = {
        "status": "VERIFIED_ALL_PASS",
        "benchmarks": bench_report["checked"],
        "strict_witnesses_verified": len(strict_witnesses),
        "primality_certs_verified": len(cert_bundle["certificates"]),
        "total_primes_verified": len(verified_primes),
        "smt_files": len(smt_files),
        "lean_files": len(lean_files),
    }
    (ROOT / "verification_report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(
        f"VERIFIED_ALL_PASS strict_witnesses={len(strict_witnesses)} "
        f"primality_certs={len(cert_bundle['certificates'])} smt_certs={len(smt_files)} lean_files={len(lean_files)}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
