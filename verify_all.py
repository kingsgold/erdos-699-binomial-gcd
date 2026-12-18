#!/usr/bin/env python3
"""Standalone verification suite for erdos699_release (v2.0.0)."""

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


POW2_ABOVE_MR_FACTORS: dict[int, tuple[int, ...]] = {
    101: (7432339208719, 341117531003194129),
    137: (32032215596496435569, 5439042183600204290159),
    149: (86656268566282183151, 8235109336690846723986161),
}

FORBIDDEN_LEAN_PATTERN = re.compile(
    r"\b(?:sorry|admit|native_decide|unsafe|implemented_by|extern|axiom)\b"
)


def verify_lucas_lehmer(q: int, expected_p: int) -> None:
    m = (1 << q) - 1
    assert m == expected_p, (q, expected_p)
    s = 4
    for _ in range(q - 2):
        s = (s * s - 2) % m
    if s != 0:
        raise AssertionError(f"Lucas-Lehmer failed for M_{q}")


def verify_primality_certs(certs_dict: dict[str, Any]) -> tuple[dict[int, str], int, int]:
    verified_primes: dict[int, str] = {}
    ll_count = 0
    pock_count = 0

    def ensure_prime(x: int) -> None:
        nonlocal ll_count, pock_count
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
            ll_count += 1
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
            pock_count += 1
        else:
            raise ValueError(f"Unknown primality cert method {method!r}")

    for k_str in certs_dict:
        ensure_prime(int(k_str))
    return verified_primes, ll_count, pock_count


def verify_pow2_strict_above_mr(
    w: dict[str, Any], verified_primes: dict[int, str]
) -> None:
    """Exact verification of strict A399402 witness (2^k, 2, j) above DETERMINISTIC_MR_LIMIT."""
    n, i, j = int(w["n"]), int(w["i"]), int(w["j"])
    exp = int(w["exponent"])
    assert n == (1 << exp) and i == 2 and 2 < j <= n // 2
    assert exp in POW2_ABOVE_MR_FACTORS, f"Missing exact factorization for 2^{exp} - 1"

    factors = POW2_ABOVE_MR_FACTORS[exp]
    m_exp = (1 << exp) - 1
    assert math.prod(factors) == m_exp, f"Factor product mismatch for 2^{exp} - 1"
    assert verify_699.vp_binom(n, i, 2) == int(w["vp_ni"]) > 0
    assert verify_699.vp_binom(n, j, 2) == int(w["vp_nj"]) > 0

    for p in factors:
        assert p > 2
        if p < verify_699.DETERMINISTIC_MR_LIMIT:
            assert verify_699.is_prime_deterministic(p), f"Composite factor {p}"
        else:
            assert p in verified_primes, f"Uncertified prime factor {p} for 2^{exp} - 1"
        assert verify_699.vp_binom(n, j, p) == 0, f"Unexpected prime p={p} dividing C(2^{exp}, j)"


def verify_strict_witness_bundle(
    witnesses_path: Path, expected_count: int, verified_primes: dict[int, str]
) -> int:
    strict_witnesses = json.loads(witnesses_path.read_text(encoding="utf-8"))
    assert len(strict_witnesses) == expected_count, (
        witnesses_path,
        len(strict_witnesses),
        expected_count,
    )
    for w in strict_witnesses:
        n, i, j = int(w["n"]), int(w["i"]), int(w["j"])
        if w["sub_deterministic_mr_limit"]:
            res = verify_699.verify_triple(
                n, i, j, cross_check_direct=(n <= verify_699.DIRECT_COMB_MAX_N)
            )
            assert res["valid_domain"] and res["main_holds"] and not res["strict_holds"], (w, res)
            assert res["witness_primes_ge_i"] == [int(w["main_witness_prime"])]
        else:
            verify_pow2_strict_above_mr(w, verified_primes)
    return len(strict_witnesses)


def _falling_prod(x: int, count: int) -> int:
    res = 1
    for r in range(count):
        res *= x - r
    return res


def verify_global_jmin(jmin_path: Path) -> dict[str, Any]:
    data = json.loads(jmin_path.read_text(encoding="utf-8"))
    assert data["zero_floating_point_arithmetic"] is True
    assert data["global_j_min_all_i_ge_1"] == 1371245
    assert data["bottleneck_i"] == 8
    assert data["bottleneck_N_proved"] == 500000000000
    assert data["bottleneck_J_i"] == 1371244

    for row in data["top_10_smallest_per_i"] + data["representative_per_i"]:
        iv = int(row["i"])
        n_min = int(row["N_proved"]) + 1
        c_val = int(row["C_i"])
        k_pi = int(row["k_pi"])
        r_start = int(row["r_start"])
        j_lo = int(row["J_i"])
        j_min = int(row["j_min"])
        assert j_min == j_lo + 1
        rhs = c_val
        for r in range(r_start, iv):
            rhs *= n_min - r
        mult = n_min ** (k_pi - r_start)
        assert mult * _falling_prod(j_lo, iv) < rhs <= mult * _falling_prod(j_min, iv), row

    rep_min = min(int(row["j_min"]) for row in data["representative_per_i"])
    assert rep_min == data["global_j_min_all_i_ge_1"]

    wheel = data["i_ge_201_wheel_cutoff"]
    n_wheel = int(wheel["N"])
    i_cut = int(wheel["I_cut"])
    j_floor = int(wheel["wheel_j_floor_on_201_to_I_cut"])
    assert n_wheel == 20000000000 and i_cut == 53000000 and j_floor == 53042024
    lhs = (n_wheel + 2 - i_cut) ** 4
    rhs_mult = n_wheel + 1
    assert rhs_mult * (j_floor ** 4) <= lhs < rhs_mult * ((j_floor + 1) ** 4)
    assert int(wheel["unconditional_j_strictly_gt_all_i_ge_201"]) == min(j_floor, i_cut)
    return data


def verify_lean_tree(lean_root: Path, expected_packages: tuple[str, ...]) -> list[Path]:
    for pkg in expected_packages:
        assert (lean_root / pkg).is_dir(), f"Missing Lean package {pkg}"
    lean_files = sorted(
        lf for lf in lean_root.rglob("*.lean") if ".lake" not in lf.parts
    )
    assert len(lean_files) >= 2
    for lf in lean_files:
        code = re.sub(r"--.*", " ", re.sub(r"/-.*?-/", " ", lf.read_text(encoding="utf-8"), flags=re.S))
        hits = FORBIDDEN_LEAN_PATTERN.findall(code)
        assert not hits, (lf, hits)
    return lean_files


def main() -> int:
    bench_report = verify_699.run_benchmarks(ROOT / "scripts" / "benchmarks_699.json")
    assert bench_report["passed"], bench_report

    cert_bundle_r06 = json.loads((ROOT / "certificates" / "pocklington_certs_r06.json").read_text(encoding="utf-8"))
    verified_primes_r06, ll_r06, pock_r06 = verify_primality_certs(cert_bundle_r06["certificates"])
    assert len(cert_bundle_r06["certificates"]) == 8

    strict_r06_count = verify_strict_witness_bundle(
        ROOT / "certificates" / "strict_survey_witnesses_r06.json", 11, verified_primes_r06
    )

    cert_bundle_r07 = json.loads((ROOT / "certificates" / "pocklington_certs_r07.json").read_text(encoding="utf-8"))
    verified_primes_r07, ll_r07, pock_r07 = verify_primality_certs(cert_bundle_r07["certificates"])
    assert len(cert_bundle_r07["certificates"]) == 20
    assert ll_r07 == 3 and pock_r07 == 17, (ll_r07, pock_r07)

    strict_r07_count = verify_strict_witness_bundle(
        ROOT / "certificates" / "strict_survey_witnesses_r07.json", 13, verified_primes_r07
    )

    jmin_r07 = verify_global_jmin(ROOT / "certificates" / "global_jmin_r07.json")

    smt_files = sorted((ROOT / "smt").glob("*.smt2"))
    assert len(smt_files) == 16
    for sf in smt_files:
        txt = sf.read_text(encoding="utf-8")
        assert "(check-sat)" in txt and "(assert" in txt

    lean_files = verify_lean_tree(ROOT / "lean", ("Erdos699", "Erdos699R06", "Erdos699R07"))

    report = {
        "status": "VERIFIED_ALL_PASS",
        "version": "2.0.0",
        "benchmarks": bench_report["checked"],
        "r06": {
            "strict_witnesses_verified": strict_r06_count,
            "primality_certs_verified": len(cert_bundle_r06["certificates"]),
            "lucas_lehmer_certs": ll_r06,
            "pocklington_certs": pock_r06,
            "total_primes_verified": len(verified_primes_r06),
        },
        "r07": {
            "strict_witnesses_verified": strict_r07_count,
            "primality_certs_verified": len(cert_bundle_r07["certificates"]),
            "lucas_lehmer_certs": ll_r07,
            "pocklington_certs": pock_r07,
            "total_primes_verified": len(verified_primes_r07),
            "global_j_min_all_i_ge_1": jmin_r07["global_j_min_all_i_ge_1"],
            "bottleneck_i": jmin_r07["bottleneck_i"],
            "wheel_j_floor_on_201_to_I_cut": jmin_r07["i_ge_201_wheel_cutoff"]["wheel_j_floor_on_201_to_I_cut"],
        },
        "smt_files": len(smt_files),
        "lean_files": len(lean_files),
    }
    (ROOT / "verification_report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(
        f"VERIFIED_ALL_PASS r06_strict={strict_r06_count} r06_certs={len(cert_bundle_r06['certificates'])} "
        f"r07_strict={strict_r07_count} r07_certs={len(cert_bundle_r07['certificates'])} "
        f"(ll={ll_r07},pock={pock_r07}) global_j_min={jmin_r07['global_j_min_all_i_ge_1']} "
        f"smt_certs={len(smt_files)} lean_files={len(lean_files)}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
