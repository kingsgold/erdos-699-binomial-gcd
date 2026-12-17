/-
  Erdos699/GapFilter.lean
  Pure Lean 4 (Init-only) formalization of Theorem 7(a)-(b):
  - Prime-gap arithmetic ceiling (Theorem 7(a))
  - Monotone Gap-Ceiling Sieve soundness (Theorem 7(b))
  - Divisibility-premise monotone filter soundness
  - Joint cubic monotone filter soundness
-/

namespace Erdos699

/-- Theorem 7(a): If `n - p < i` with `1 <= i < j` and `2 * j <= n`, `p <= n`,
    then `p` lies strictly in `(n - i, n]` and satisfies `i < j < p`. -/
theorem thm7_gap_arithmetic (n i j p : Nat)
    (hi : 1 <= i) (hij : i < j) (hjn : 2 * j <= n) (hpn : p <= n)
    (hgap : n - p < i) :
    n - i < p /\ p <= n /\ j < p /\ i < p := by
  omega

/-- Theorem 7(b): Monotone quadratic filter soundness under inequality hypotheses. -/
theorem thm7_monotone_filter_sound (Si Sd Mi Md : Nat)
    (_hSd : 0 < Si) (hSiSd : Si <= Sd) (_hMd_pos : 0 < Md) (hMdMi : Md <= Mi)
    (hkill : Sd * Sd < 4 * Md) :
    ¬ (4 * Mi <= Si * Si) := by
  have hS_sq : Si * Si <= Sd * Sd := Nat.mul_le_mul hSiSd hSiSd
  have hM_mul : 4 * Md <= 4 * Mi := Nat.mul_le_mul_left 4 hMdMi
  omega

/-- Theorem 7(b): Monotone quadratic filter soundness under divisibility hypotheses. -/
theorem thm7_monotone_filter_dvd_sound (Si Sd Mi Md : Nat)
    (hSd : 0 < Sd) (hSiSd : Si ∣ Sd) (hMi : 0 < Mi) (hMdMi : Md ∣ Mi)
    (hkill : Sd * Sd < 4 * Md) :
    ¬ (4 * Mi <= Si * Si) := by
  have hSi_le : Si <= Sd := Nat.le_of_dvd hSd hSiSd
  have hMd_le : Md <= Mi := Nat.le_of_dvd hMi hMdMi
  have hS_sq : Si * Si <= Sd * Sd := Nat.mul_le_mul hSi_le hSi_le
  have hM_mul : 4 * Md <= 4 * Mi := Nat.mul_le_mul_left 4 hMd_le
  omega

/-- Joint cubic monotone filter soundness under divisibility hypotheses. -/
theorem thm7_joint_cubic_filter_sound (Si Sd M1d M1i M2d M2i : Nat)
    (hSd : 0 < Sd) (hSiSd : Si ∣ Sd)
    (hM1i : 0 < M1i) (hM1 : M1d ∣ M1i)
    (hM2i : 0 < M2i) (hM2 : M2d ∣ M2i)
    (hkill : 1000 * Sd * Sd * Sd < 10392 * M1d * M2d) :
    ¬ (10392 * M1i * M2i <= 1000 * Si * Si * Si) := by
  have hSi_le : Si <= Sd := Nat.le_of_dvd hSd hSiSd
  have hM1_le : M1d <= M1i := Nat.le_of_dvd hM1i hM1
  have hM2_le : M2d <= M2i := Nat.le_of_dvd hM2i hM2
  have hS_sq : Si * Si <= Sd * Sd := Nat.mul_le_mul hSi_le hSi_le
  have hS_cu : 1000 * Si * Si * Si <= 1000 * Sd * Sd * Sd := by
    have h1 : 1000 * Si <= 1000 * Sd := Nat.mul_le_mul_left 1000 hSi_le
    have h2 : 1000 * Si * Si <= 1000 * Sd * Sd := Nat.mul_le_mul h1 hSi_le
    exact Nat.mul_le_mul h2 hSi_le
  have hM_prod : 10392 * M1d * M2d <= 10392 * M1i * M2i := by
    have h1 : 10392 * M1d <= 10392 * M1i := Nat.mul_le_mul_left 10392 hM1_le
    exact Nat.mul_le_mul h1 hM2_le
  omega

end Erdos699
