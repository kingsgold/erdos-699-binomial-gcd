/-
  Erdos699/SOS.lean
  Pure Lean 4 (Init-only) formalization of Theorem 4(b):
  - Exact Sum-of-Squares / polynomial factorization of S^6 - 108 t^2 (S - 2t)^2 (S - t)^2
  - Nonnegativity on 0 <= 2t <= S
  - Joint (M1, M2) product inequality
  - Bound (k - 1)^2 * 10392 < 1000 * (d1 * d2) * S for k >= 2, S >= 16
-/

namespace Erdos699

private theorem int_sq_nonneg (x : Int) : 0 <= x ^ 2 := by
  have hx : x ^ 2 = x * x := by grind
  rw [hx]
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hnx : 0 <= -x := by omega
    have hneg : x * x = (-x) * (-x) := by grind
    rw [hneg]
    exact Int.mul_nonneg hnx hnx

private theorem int_sq_le_sq {a b : Int} (ha : 0 <= a) (hab : a <= b) : a ^ 2 <= b ^ 2 := by
  have hdiff : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by grind
  have h1 : 0 <= b - a := by omega
  have h2 : 0 <= b + a := by omega
  have hmul : 0 <= (b - a) * (b + a) := Int.mul_nonneg h1 h2
  omega

private theorem int_sq_lt_sq {a b : Int} (ha : 0 <= a) (hab : a < b) : a ^ 2 < b ^ 2 := by
  have hdiff : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by grind
  have h1 : 0 < b - a := by omega
  have h2 : 0 < b + a := by omega
  have hmul : 0 < (b - a) * (b + a) := Int.mul_pos h1 h2
  omega

private theorem int_lt_of_sq_lt_sq {a b : Int} (hb : 0 < b) (hsq : a ^ 2 < b ^ 2) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hba : b <= a := by omega
    have hle : b ^ 2 <= a ^ 2 := int_sq_le_sq (by omega) hba
    omega

/-- Theorem 4(b) exact polynomial identity in `Int`. -/
theorem thm4_sos_identity (S t : Int) :
    S ^ 6 - 108 * t ^ 2 * (S - 2 * t) ^ 2 * (S - t) ^ 2 =
      (S ^ 2 - 6 * S * t + 6 * t ^ 2) ^ 2 * (S ^ 2 + 12 * S * t - 12 * t ^ 2) := by
  grind

/-- Theorem 4(b) nonnegativity inequality for `0 <= t` and `2 * t <= S`. -/
theorem thm4_sos_ineq (S t : Int) (ht0 : 0 <= t) (htS : 2 * t <= S) :
    108 * t ^ 2 * (S - 2 * t) ^ 2 * (S - t) ^ 2 <= S ^ 6 := by
  have hid := thm4_sos_identity S t
  have hsq : 0 <= (S ^ 2 - 6 * S * t + 6 * t ^ 2) ^ 2 :=
    int_sq_nonneg (S ^ 2 - 6 * S * t + 6 * t ^ 2)
  have hSt : 0 <= S - t := by omega
  have h12t : 0 <= 12 * t := by omega
  have hterm : 0 <= 12 * t * (S - t) := Int.mul_nonneg h12t hSt
  have hS2 : 0 <= S ^ 2 := int_sq_nonneg S
  have hlin : S ^ 2 + 12 * S * t - 12 * t ^ 2 = S ^ 2 + 12 * t * (S - t) := by grind
  have hfac2 : 0 <= S ^ 2 + 12 * S * t - 12 * t ^ 2 := by omega
  have hprod : 0 <= (S ^ 2 - 6 * S * t + 6 * t ^ 2) ^ 2 * (S ^ 2 + 12 * S * t - 12 * t ^ 2) :=
    Int.mul_nonneg hsq hfac2
  omega

/-- Theorem 4(b) joint `(n1, n2)` product bound. -/
theorem thm4_product_bound (S t d1 d2 n1 n2 : Int)
    (hn1 : 0 < n1) (hn2 : 0 < n2) (ht0 : 0 <= t) (htS : 2 * t <= S)
    (hprod : n1 * n2 <= d1 * d2 * (t * (S - 2 * t) * (S - t))) :
    108 * n1 ^ 2 * n2 ^ 2 <= (d1 * d2) ^ 2 * S ^ 6 := by
  have hn12_pos : 0 < n1 * n2 := Int.mul_pos hn1 hn2
  have hsq_le : (n1 * n2) ^ 2 <= (d1 * d2 * (t * (S - 2 * t) * (S - t))) ^ 2 :=
    int_sq_le_sq (by omega) hprod
  have hmul108 :
      108 * (n1 * n2) ^ 2 <= 108 * (d1 * d2 * (t * (S - 2 * t) * (S - t))) ^ 2 :=
    Int.mul_le_mul_of_nonneg_left hsq_le (by omega)
  have hlhs : 108 * n1 ^ 2 * n2 ^ 2 = 108 * (n1 * n2) ^ 2 := by grind
  have hrhs :
      108 * (d1 * d2 * (t * (S - 2 * t) * (S - t))) ^ 2 =
        (d1 * d2) ^ 2 * (108 * t ^ 2 * (S - 2 * t) ^ 2 * (S - t) ^ 2) := by grind
  have hsos := thm4_sos_ineq S t ht0 htS
  have hd_sq : 0 <= (d1 * d2) ^ 2 := int_sq_nonneg (d1 * d2)
  have hstep :
      (d1 * d2) ^ 2 * (108 * t ^ 2 * (S - 2 * t) ^ 2 * (S - t) ^ 2) <= (d1 * d2) ^ 2 * S ^ 6 :=
    Int.mul_le_mul_of_nonneg_left hsos hd_sq
  omega

/-- Theorem 4(b) cofactor bound `(k - 1)^2 * 10392 < 1000 * (d1 * d2) * S`. -/
theorem thm4_k_bound (S k n d1 d2 : Int)
    (hS : 16 <= S) (hk : 2 <= k) (hn : n = S * k) (hd : 0 < d1 * d2)
    (hineq : 108 * (n - 1) ^ 2 * (n - 2) ^ 2 <= (d1 * d2) ^ 2 * S ^ 6) :
    (k - 1) ^ 2 * 10392 < 1000 * (d1 * d2) * S := by
  have hk1_pos : 0 < k - 1 := by omega
  have hS_pos : 0 < S := by omega
  have hSk1_pos : 0 < S * (k - 1) := Int.mul_pos hS_pos hk1_pos
  have hn2_gt : S * (k - 1) < n - 2 := by
    have : S * (k - 1) = n - S := by grind
    omega
  have hn1_gt : S * (k - 1) < n - 1 := by omega
  have hsq1 : (S * (k - 1)) ^ 2 < (n - 1) ^ 2 :=
    int_sq_lt_sq (by omega) hn1_gt
  have hsq2 : (S * (k - 1)) ^ 2 < (n - 2) ^ 2 :=
    int_sq_lt_sq (by omega) hn2_gt
  have hsq_pos : 0 < (S * (k - 1)) ^ 2 := by
    have : (S * (k - 1)) ^ 2 = (S * (k - 1)) * (S * (k - 1)) := by grind
    rw [this]
    exact Int.mul_pos hSk1_pos hSk1_pos
  have hmul_step1 : (S * (k - 1)) ^ 2 * (S * (k - 1)) ^ 2 < (n - 1) ^ 2 * (S * (k - 1)) ^ 2 :=
    Int.mul_lt_mul_of_pos_right hsq1 hsq_pos
  have hn1_sq_pos : 0 < (n - 1) ^ 2 := by omega
  have hmul_step2 : (n - 1) ^ 2 * (S * (k - 1)) ^ 2 < (n - 1) ^ 2 * (n - 2) ^ 2 :=
    Int.mul_lt_mul_of_pos_left hsq2 hn1_sq_pos
  have hpow4_lt : S ^ 4 * (k - 1) ^ 4 < (n - 1) ^ 2 * (n - 2) ^ 2 := by
    have heq : (S * (k - 1)) ^ 2 * (S * (k - 1)) ^ 2 = S ^ 4 * (k - 1) ^ 4 := by grind
    rw [heq] at hmul_step1
    omega
  have h108_lt : 108 * (S ^ 4 * (k - 1) ^ 4) < (d1 * d2) ^ 2 * S ^ 6 := by
    have hmul108 : 108 * (S ^ 4 * (k - 1) ^ 4) < 108 * ((n - 1) ^ 2 * (n - 2) ^ 2) :=
      Int.mul_lt_mul_of_pos_left hpow4_lt (by omega)
    have hassoc : 108 * ((n - 1) ^ 2 * (n - 2) ^ 2) = 108 * (n - 1) ^ 2 * (n - 2) ^ 2 := by grind
    omega
  have hS2_pos : 0 < S ^ 2 := by
    have heq : S ^ 2 = S * S := by grind
    rw [heq]
    exact Int.mul_pos hS_pos hS_pos
  have hS4_pos : 0 < S ^ 4 := by
    have heq : S ^ 4 = S ^ 2 * S ^ 2 := by grind
    rw [heq]
    exact Int.mul_pos hS2_pos hS2_pos
  have hcancel : 108 * (k - 1) ^ 4 < (d1 * d2) ^ 2 * S ^ 2 := by
    by_cases hlt : 108 * (k - 1) ^ 4 < (d1 * d2) ^ 2 * S ^ 2
    · exact hlt
    · have hge : (d1 * d2) ^ 2 * S ^ 2 <= 108 * (k - 1) ^ 4 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hge (by omega : 0 <= S ^ 4)
      have hl : S ^ 4 * ((d1 * d2) ^ 2 * S ^ 2) = (d1 * d2) ^ 2 * S ^ 6 := by grind
      have hr : S ^ 4 * (108 * (k - 1) ^ 4) = 108 * (S ^ 4 * (k - 1) ^ 4) := by grind
      rw [hl, hr] at hmul
      omega
  have h10392_sq :
      ((k - 1) ^ 2 * 10392) ^ 2 < (1000 * (d1 * d2) * S) ^ 2 := by
    have hl : ((k - 1) ^ 2 * 10392) ^ 2 = 107993664 * (k - 1) ^ 4 := by grind
    have hr : (1000 * (d1 * d2) * S) ^ 2 = 1000000 * ((d1 * d2) ^ 2 * S ^ 2) := by grind
    have hkm1_4_nonneg : 0 <= (k - 1) ^ 4 := by
      have heq : (k - 1) ^ 4 = ((k - 1) ^ 2) ^ 2 := by grind
      rw [heq]
      exact int_sq_nonneg ((k - 1) ^ 2)
    have hgap : 107993664 * (k - 1) ^ 4 <= 108000000 * (k - 1) ^ 4 := by
      have h6336 : 0 <= 6336 * (k - 1) ^ 4 := Int.mul_nonneg (by omega) hkm1_4_nonneg
      have hsub : 108000000 * (k - 1) ^ 4 - 107993664 * (k - 1) ^ 4 = 6336 * (k - 1) ^ 4 := by grind
      omega
    have hscaled : 108000000 * (k - 1) ^ 4 < 1000000 * ((d1 * d2) ^ 2 * S ^ 2) := by
      have hmul := Int.mul_lt_mul_of_pos_left hcancel (by omega : (0 : Int) < 1000000)
      have hl' : 1000000 * (108 * (k - 1) ^ 4) = 108000000 * (k - 1) ^ 4 := by grind
      omega
    omega
  have hrhs_pos : 0 < 1000 * (d1 * d2) * S := by
    have : 0 < 1000 * (d1 * d2) := by omega
    exact Int.mul_pos this hS_pos
  exact int_lt_of_sq_lt_sq hrhs_pos h10392_sq

end Erdos699
