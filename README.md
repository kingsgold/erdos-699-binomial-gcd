# Computational and Formal Advances on Erdős Problem #699

**Author:** Zining Li (`kingsgold`, Independent Researcher)  
**Repository:** <https://github.com/kingsgold/erdos-699-binomial-gcd>  
**Concept DOI:** <https://doi.org/10.5281/zenodo.25341167>  
**Problem:** [Erdős Problem #699](https://www.erdosproblems.com/699) (Erdős–Szekeres Binomial GCD Conjecture, OEIS `A399402`)

## Key Results (`v2.0.0`)
- **Exhaustive Counterexample Search**: Zero counterexamples up to $N = 2 \times 10^{10}$ ($2{,}000\times$ extension over $10^7$, $2\times$ over `v1.0.0`), and unconditional global counterexample lower bound $j_{\min} \ge 1{,}371{,}245$ across all $1 \le i < j \le n/2$ (certificates in `certificates/global_jmin_r07.json`).
- **Ultrasharp Smooth-$U_i(n)$ Bounds & Wheel Cutoff**: Zero-exception universal inequalities $200\,U_8(n) \le n^3(n-1)$, $960\,U_{12}(n) \le n^5$, $5{,}040\,U_{14}(n) \le n^6$, $630\,U_{15}(n) \le n^6$, and $2{,}880\,U_{20}(n) \le n^8$, plus a mod-$210$ wheel cutoff yielding $j > 53{,}000{,}000$ for all $i \ge 201$ above $2 \times 10^{10}$.
- **Structured Small-$i$ Exclusions**: $i=3 \implies 2^{47} \mid n, n > 10^{21}$; $i=4,5 \implies n > 5 \times 10^{13}$; $i=6 \implies n > 10^{12}$; $i=7,8 \implies n > 5 \times 10^{11}$; $i=9 \implies n > 2 \times 10^{11}$.
- **Strict Variant (`p > i`, OEIS `A399402`)**: `13` exact verified witnesses across $n = 2^k$ ($4 \le k \le 149$, witnesses $k \in \{4, 9, 11, 41, 67, 101, 137, 149\}$) and $n = 3^m + 1$ ($2 \le m \le 82$, witnesses $m \in \{2, 3, 5, 7, 13\}$) in `certificates/strict_survey_witnesses_r07.json`, certified by `20` primality proofs (`3` Lucas–Lehmer $M_{89}, M_{107}, M_{127}$ and `17` Pocklington proofs) in `certificates/pocklington_certs_r07.json`.
- **Formal Certificates**: `16` SMT-LIB2 `QF_NIA` UNSAT certificates (`smt/`) + `3` standalone Lean `v4.36.0` packages (`lean/Erdos699/`, `lean/Erdos699R06/`, `lean/Erdos699R07/`, zero Mathlib, `0 sorry`, `0 native_decide`, standard axioms only, passing `lake build` and `leanchecker -v`).

## Verification

```bash
python3 -B verify_all.py
```

For Lean `v4.36.0`:
```bash
cd lean/Erdos699 && lake build && lake env leanchecker -v Erdos699
cd ../Erdos699R06 && lake build && lake env leanchecker -v Erdos699R06
cd ../Erdos699R07 && lake build && lake env leanchecker -v Erdos699R07 && lake env lean Erdos699R07/CheckAxioms.lean
```
