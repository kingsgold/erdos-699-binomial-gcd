# Verification & Audit Summary (`erdos699_release`)

1. **Exact Witness & Primality Replay (`verify_all.py`)**: Cold-replayed `scripts/benchmarks_699.json`, all `11` strict `A399402` witnesses in `certificates/strict_survey_witnesses_r06.json` (including `n = 2^67` and `n = 2^101`), and all `8` recursive Lucas–Lehmer / Pocklington primality certificates in `certificates/pocklington_certs_r06.json`.
2. **Standalone Lean `v4.36.0` Kernel Replay (`checks/lean_check.txt`)**: Both `lean/Erdos699` and `lean/Erdos699R06` passed clean `lake build` and `lake env leanchecker -v` with `0` forbidden tokens (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`).
3. **SMT Certificates**: All `16` `.smt2` proof queries (`i = 3..7` modular & gap-ceiling exclusions) are archived in `smt/`.
4. **Scope Note**: The exhaustive $N = 10^{10}$ and smooth-branch $j_{\min} \ge 784{,}770$ scans originate from audited multi-chunk C sweeps on the research host; all strict witnesses, primality proofs, SMT files, and Lean 4 formalizations are directly replayed in this release.
