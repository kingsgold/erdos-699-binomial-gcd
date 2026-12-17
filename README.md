# Computational and Formal Advances on Erdős Problem #699

**Author:** Zining Li (`kingsgold`, Independent Researcher)  
**Repository:** <https://github.com/kingsgold/erdos-699-binomial-gcd>  
**Problem:** [Erdős Problem #699](https://www.erdosproblems.com/699) (Erdős–Szekeres Binomial GCD Conjecture, OEIS `A399402`)

## Key Results
- **Exhaustive Counterexample Search**: Zero counterexamples up to $N = 10^{10}$ ($1000\times$ extension over $10^7$), and unconditional global counterexample lower bound $j_{\min} \ge 784{,}770$ across all $1 \le i < j \le n/2$.
- **Structured Small-$i$ Exclusions**: $i=3 \implies 2^{47} \mid n, n > 10^{21}$; $i=4,5 \implies n > 5 \times 10^{13}$.
- **Strict Variant (`p > i`, OEIS `A399402`)**: `11` exact verified witnesses (including $n = 2^{67}$ and $n = 2^{101}$), certified by `8` Lucas–Lehmer (`M_89`, `M_107`) and Pocklington primality proofs (`certificates/pocklington_certs_r06.json`).
- **Formal Certificates**: `16` SMT-LIB2 `QF_NIA` UNSAT certificates (`smt/`) + `2` standalone Lean `v4.36.0` packages (`lean/Erdos699/`, `lean/Erdos699R06/`, `0 sorry`, `0 native_decide`, both passing `lake build` and `leanchecker -v`).

## Verification

```bash
python3 -B verify_all.py
```

For Lean `v4.36.0`:
```bash
cd lean/Erdos699 && lake build && lake env leanchecker -v Erdos699
cd ../Erdos699R06 && lake build && lake env leanchecker -v Erdos699R06
```
