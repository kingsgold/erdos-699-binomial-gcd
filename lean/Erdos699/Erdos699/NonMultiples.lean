/-
  Erdos699/NonMultiples.lean
  Pure Lean 4 (Init-only) formalization of:
  - Exact polynomial division identities in Int for Theorems 2, 6, 8, 9B(a)
  - Elementary exponential-difference lemmas (3^v - 3^u = 6, 2^v - 2^u = 4)
  - Levi ben Gerson's theorem (|3^b - 2^a| = 1 impossible for b >= 3)
-/

namespace Erdos699

/-! ### Exact Polynomial Division Identities (Theorems 2, 6, 8, 9B(a)) -/

theorem poly_2j_r1 (j : Int) :
    4 * (j * (j - 1)) = (2 * j - 1) ^ 2 - 1 := by
  grind

theorem poly_2j_r3 (j : Int) :
    16 * (j * (j - 1) * (j - 2) * (j - 3)) =
      (2 * j - 3) * (8 * j ^ 3 - 36 * j ^ 2 + 34 * j + 3) + 9 := by
  grind

theorem poly_3j_r1 (j : Int) :
    9 * (j * (j - 1)) = (3 * j - 1) * (3 * j - 2) - 2 := by
  grind

theorem poly_3j_r2 (j : Int) :
    27 * (j * (j - 1) * (j - 2)) =
      (3 * j - 2) * (9 * j ^ 2 - 21 * j + 4) + 8 := by
  grind

theorem poly_4j_r3 (j : Int) :
    256 * (j * (j - 1) * (j - 2) * (j - 3)) =
      (4 * j - 3) * (64 * j ^ 3 - 336 * j ^ 2 + 452 * j - 45) - 135 := by
  grind

theorem poly_6j_r4 (j : Int) :
    7776 * (j * (j - 1) * (j - 2) * (j - 3) * (j - 4)) =
      (6 * j - 4) * (1296 * j ^ 4 - 12096 * j ^ 3 + 37296 * j ^ 2 - 39936 * j + 4480) + 17920 := by
  grind

theorem poly_2j_r5 (j : Int) :
    64 * (j * (j - 1) * (j - 2) * (j - 3) * (j - 4) * (j - 5)) =
      (2 * j - 5) * (32 * j ^ 5 - 400 * j ^ 4 + 1720 * j ^ 3 - 2900 * j ^ 2 + 1518 * j - 45) - 225 := by
  grind

theorem poly_2j_r7 (j : Int) :
    256 * (j * (j - 1) * (j - 2) * (j - 3) * (j - 4) * (j - 5) * (j - 6) * (j - 7)) =
      (2 * j - 7) * (128 * j ^ 7 - 3136 * j ^ 6 + 30240 * j ^ 5 - 145040 * j ^ 4 +
        358792 * j ^ 3 - 425124 * j ^ 2 + 184770 * j + 1575) + 11025 := by
  grind

/-! ### Exponential-Difference & Levi ben Gerson Lemmas -/

private theorem nat_pow_pos (a n : Nat) (ha : 0 < a) : 0 < a ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih ha

private theorem nat_pow_strict_mono (a m n : Nat) (ha : 1 < a) (hmn : m < n) :
    a ^ m < a ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [Nat.pow_succ]
    have hpos : 0 < a ^ k := nat_pow_pos a k (by omega)
    have hstep : a ^ k < a ^ k * a := by
      calc a ^ k = a ^ k * 1 := (Nat.mul_one _).symm
        _ < a ^ k * a := Nat.mul_lt_mul_of_pos_left ha hpos
    by_cases hmk : m = k
    · subst hmk; exact hstep
    · have hlt : m < k := by omega
      exact Nat.lt_trans (ih hlt) hstep

private theorem nat_pow_le_of_le (a m n : Nat) (ha : 1 < a) (hmn : m <= n) :
    a ^ m <= a ^ n := by
  by_cases heq : m = n
  · subst heq; exact Nat.le_refl _
  · exact Nat.le_of_lt (nat_pow_strict_mono a m n ha (by omega))

private theorem nat_pow_lt_imp_lt (a m n : Nat) (ha : 1 < a) (hpow : a ^ m < a ^ n) :
    m < n := by
  by_cases hlt : m < n
  · exact hlt
  · have hle : n <= m := by omega
    have hge : a ^ n <= a ^ m := nat_pow_le_of_le a n m ha hle
    omega

private theorem nat_pow_inj (a m n : Nat) (ha : 1 < a) (hpow : a ^ m = a ^ n) :
    m = n := by
  by_cases hlt : m < n
  · have := nat_pow_strict_mono a m n ha hlt; omega
  · by_cases hgt : n < m
    · have := nat_pow_strict_mono a n m ha hgt; omega
    · omega

/-- Theorem 9B(a) helper: `3^v - 3^u = 6` forces `u = 1` and `v = 2`. -/
theorem pow3_diff_6 (u v : Nat) (h : 3 ^ v - 3 ^ u = 6) : u = 1 /\ v = 2 := by
  have hlt_pow : 3 ^ u < 3 ^ v := by omega
  have huv : u < v := nat_pow_lt_imp_lt 3 u v (by omega) hlt_pow
  match u with
  | 0 =>
    have hv : 3 ^ v = 7 := by simp at h; omega
    match v with
    | 0 => simp at hv
    | 1 => simp at hv
    | v' + 2 =>
      have hge : 3 ^ 2 <= 3 ^ (v' + 2) := nat_pow_le_of_le 3 2 (v' + 2) (by omega) (by omega)
      have h9 : 9 <= 3 ^ (v' + 2) := by simpa using hge
      omega
  | 1 =>
    have hv : 3 ^ v = 9 := by
      have : 3 ^ 1 = 3 := by decide
      omega
    have hv2 : 3 ^ v = 3 ^ 2 := by
      have : 3 ^ 2 = 9 := by decide
      omega
    exact ⟨rfl, nat_pow_inj 3 v 2 (by omega) hv2⟩
  | u' + 2 =>
    have hv_ge : 2 <= v := by omega
    have hu_eq : 3 ^ (u' + 2) = 9 * 3 ^ u' := by
      have h1 : 3 ^ (u' + 2) = 3 ^ u' * 3 ^ 2 := Nat.pow_add 3 u' 2
      have h2 : 3 ^ 2 = 9 := by decide
      rw [h1, h2, Nat.mul_comm]
    have hv_split : v = (v - 2) + 2 := by omega
    have hv_eq : 3 ^ v = 9 * 3 ^ (v - 2) := by
      conv => lhs; rw [hv_split]
      have h1 : 3 ^ ((v - 2) + 2) = 3 ^ (v - 2) * 3 ^ 2 := Nat.pow_add 3 (v - 2) 2
      have h2 : 3 ^ 2 = 9 := by decide
      rw [h1, h2, Nat.mul_comm]
    rw [hu_eq, hv_eq] at h
    omega

/-- Theorem 9B(a) helper: `2^v - 2^u = 4` forces `u = 2` and `v = 3`. -/
theorem pow2_diff_4 (u v : Nat) (h : 2 ^ v - 2 ^ u = 4) : u = 2 /\ v = 3 := by
  have hlt_pow : 2 ^ u < 2 ^ v := by omega
  have huv : u < v := nat_pow_lt_imp_lt 2 u v (by omega) hlt_pow
  match u with
  | 0 =>
    have hv : 2 ^ v = 5 := by simp at h; omega
    match v with
    | 0 => simp at hv
    | 1 => simp at hv
    | 2 => simp at hv
    | v' + 3 =>
      have hge : 2 ^ 3 <= 2 ^ (v' + 3) := nat_pow_le_of_le 2 3 (v' + 3) (by omega) (by omega)
      have h8 : 8 <= 2 ^ (v' + 3) := by simpa using hge
      omega
  | 1 =>
    have hv : 2 ^ v = 6 := by
      have : 2 ^ 1 = 2 := by decide
      omega
    match v with
    | 0 => simp at hv
    | 1 => simp at hv
    | 2 => simp at hv
    | v' + 3 =>
      have hge : 2 ^ 3 <= 2 ^ (v' + 3) := nat_pow_le_of_le 2 3 (v' + 3) (by omega) (by omega)
      have h8 : 8 <= 2 ^ (v' + 3) := by simpa using hge
      omega
  | 2 =>
    have hv : 2 ^ v = 8 := by
      have : 2 ^ 2 = 4 := by decide
      omega
    have hv3 : 2 ^ v = 2 ^ 3 := by
      have : 2 ^ 3 = 8 := by decide
      omega
    exact ⟨rfl, nat_pow_inj 2 v 3 (by omega) hv3⟩
  | u' + 3 =>
    have hv_ge : 3 <= v := by omega
    have hu_eq : 2 ^ (u' + 3) = 8 * 2 ^ u' := by
      have h1 : 2 ^ (u' + 3) = 2 ^ u' * 2 ^ 3 := Nat.pow_add 2 u' 3
      have h2 : 2 ^ 3 = 8 := by decide
      rw [h1, h2, Nat.mul_comm]
    have hv_split : v = (v - 3) + 3 := by omega
    have hv_eq : 2 ^ v = 8 * 2 ^ (v - 3) := by
      conv => lhs; rw [hv_split]
      have h1 : 2 ^ ((v - 3) + 3) = 2 ^ (v - 3) * 2 ^ 3 := Nat.pow_add 2 (v - 3) 3
      have h2 : 2 ^ 3 = 8 := by decide
      rw [h1, h2, Nat.mul_comm]
    rw [hu_eq, hv_eq] at h
    omega

private theorem odd_dvd_pow2 (k a : Nat) (hk : k % 2 = 1) (hd : k ∣ 2 ^ a) : k = 1 := by
  induction a with
  | zero =>
    simp at hd
    exact hd
  | succ a' ih =>
    have hpow : 2 ^ (a' + 1) = 2 * 2 ^ a' := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hd
    rcases hd with ⟨q, hq⟩
    have hq_even : q % 2 = 0 := by
      by_cases hq1 : q % 2 = 1
      · have hprod : (k * q) % 2 = 1 := by
          have hk_eq : k = 2 * (k / 2) + 1 := by omega
          have hq_eq : q = 2 * (q / 2) + 1 := by omega
          have : k * q = 2 * (2 * (k / 2) * (q / 2) + (k / 2) + (q / 2)) + 1 := by grind
          omega
        omega
      · omega
    let q2 := q / 2
    have hq_half : q = 2 * q2 := by omega
    have hd' : k ∣ 2 ^ a' := by
      refine ⟨q2, ?_⟩
      have : 2 * 2 ^ a' = 2 * (k * q2) := by
        calc 2 * 2 ^ a' = k * q := hq
          _ = k * (2 * q2) := by rw [hq_half]
          _ = 2 * (k * q2) := by grind
      omega
    exact ih hd'

private theorem pow3_odd (m : Nat) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem pow3_mod8 (b : Nat) : 3 ^ b % 8 = 1 \/ 3 ^ b % 8 = 3 := by
  induction b with
  | zero => left; decide
  | succ k ih =>
    rw [Nat.pow_succ]
    rcases ih with h | h <;> omega

private theorem pow3_odd_mod8 (m : Nat) : 3 ^ (2 * m + 1) % 8 = 3 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have heq : 3 ^ (2 * (k + 1) + 1) = 3 ^ (2 * k + 1) * 9 := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, Nat.pow_add]
    rw [heq]
    omega

/-- Levi ben Gerson's theorem: `3^b - 2^a = 1` is impossible for `b >= 3`. -/
theorem pow3_minus_pow2_eq_1 (a b : Nat) (hb : 3 <= b) (h : 3 ^ b - 2 ^ a = 1) : False := by
  by_cases hpar : b % 2 = 1
  · have hm : b = 2 * (b / 2) + 1 := by omega
    rw [hm] at h
    have hmod := pow3_odd_mod8 (b / 2)
    have ha2 : 2 ^ a % 8 = 2 := by
      have hpos : 0 < 2 ^ a := nat_pow_pos 2 a (by omega)
      omega
    match a with
    | 0 => simp at ha2
    | 1 =>
      have h3 : 3 ^ (2 * (b / 2) + 1) = 3 := by simp at h; omega
      have hge : 3 ^ 3 <= 3 ^ (2 * (b / 2) + 1) := by
        apply nat_pow_le_of_le 3 3 (2 * (b / 2) + 1) (by omega)
        omega
      have h27 : 27 <= 3 ^ (2 * (b / 2) + 1) := by simpa using hge
      omega
    | 2 => simp at ha2
    | a' + 3 =>
      have ha_eq : 2 ^ (a' + 3) = 8 * 2 ^ a' := by
        have h1 : 2 ^ (a' + 3) = 2 ^ a' * 2 ^ 3 := Nat.pow_add 2 a' 3
        have h2 : 2 ^ 3 = 8 := by decide
        rw [h1, h2, Nat.mul_comm]
      rw [ha_eq] at ha2
      omega
  · have hm_eq : b = 2 * (b / 2) := by omega
    let m := b / 2
    have hm_ge : 2 <= m := by omega
    have h3m_ge : 9 <= 3 ^ m := by
      have hge := nat_pow_le_of_le 3 2 m (by omega) hm_ge
      have h9 : 3 ^ 2 = 9 := by decide
      omega
    have h3b_eq : 3 ^ b = 3 ^ m * 3 ^ m := by
      conv => lhs; rw [hm_eq, Nat.two_mul, Nat.pow_add]
    have hfac : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ a := by
      have hsub : (3 ^ m - 1) * (3 ^ m + 1) = 3 ^ m * 3 ^ m - 1 := by
        have h1 : 1 <= 3 ^ m := by omega
        calc (3 ^ m - 1) * (3 ^ m + 1)
            = (3 ^ m - 1) * 3 ^ m + (3 ^ m - 1) := Nat.mul_succ _ _
          _ = (3 ^ m * 3 ^ m - 3 ^ m) + (3 ^ m - 1) := by rw [Nat.sub_mul, Nat.one_mul]
          _ = 3 ^ m * 3 ^ m - 1 := by
            have : 3 ^ m <= 3 ^ m * 3 ^ m := Nat.le_mul_of_pos_right _ (by omega)
            omega
      rw [hsub, ← h3b_eq]
      have hpos : 0 < 2 ^ a := nat_pow_pos 2 a (by omega)
      omega
    have h3m_odd : 3 ^ m % 2 = 1 := pow3_odd m
    by_cases hmod4 : 3 ^ m % 4 = 1
    · let k := (3 ^ m + 1) / 2
      have hk_eq : 3 ^ m + 1 = 2 * k := by omega
      have hk_odd : k % 2 = 1 := by omega
      have hk_gt : 1 < k := by omega
      have hdvd : k ∣ 2 ^ a := by
        refine ⟨(3 ^ m - 1) * 2, ?_⟩
        rw [← hfac]
        calc (3 ^ m - 1) * (3 ^ m + 1)
            = (3 ^ m - 1) * (2 * k) := by rw [hk_eq]
          _ = k * ((3 ^ m - 1) * 2) := by grind
      have hk1 := odd_dvd_pow2 k a hk_odd hdvd
      omega
    · let k := (3 ^ m - 1) / 2
      have hk_eq : 3 ^ m - 1 = 2 * k := by omega
      have hk_odd : k % 2 = 1 := by omega
      have hk_gt : 1 < k := by omega
      have hdvd : k ∣ 2 ^ a := by
        refine ⟨2 * (3 ^ m + 1), ?_⟩
        rw [← hfac]
        calc (3 ^ m - 1) * (3 ^ m + 1)
            = (2 * k) * (3 ^ m + 1) := by rw [hk_eq]
          _ = k * (2 * (3 ^ m + 1)) := by
            rw [Nat.mul_comm 2 k, Nat.mul_assoc]
      have hk1 := odd_dvd_pow2 k a hk_odd hdvd
      omega

/-- Combined Levi ben Gerson theorem: `|3^b - 2^a| = 1` is impossible for `b >= 3`. -/
theorem pow2_pow3_abs_diff_1 (a b : Nat) (hb : 3 <= b)
    (h : 3 ^ b - 2 ^ a = 1 \/ 2 ^ a - 3 ^ b = 1) : False := by
  rcases h with h1 | h2
  · exact pow3_minus_pow2_eq_1 a b hb h1
  · have h3b_ge : 27 <= 3 ^ b := by
      have hge := nat_pow_le_of_le 3 3 b (by omega) hb
      have h27 : 3 ^ 3 = 27 := by decide
      omega
    have ha_ge : 5 <= a := by
      by_cases ha5 : 5 <= a
      · exact ha5
      · have hle : 2 ^ a <= 2 ^ 4 := nat_pow_le_of_le 2 a 4 (by omega) (by omega)
        have h16 : 2 ^ 4 = 16 := by decide
        omega
    have ha_eq : 2 ^ a = 8 * 2 ^ (a - 3) := by
      have hsplit : a = (a - 3) + 3 := by omega
      conv => lhs; rw [hsplit]
      have h1 : 2 ^ ((a - 3) + 3) = 2 ^ (a - 3) * 2 ^ 3 := Nat.pow_add 2 (a - 3) 3
      have h2 : 2 ^ 3 = 8 := by decide
      rw [h1, h2, Nat.mul_comm]
    have hmod := pow3_mod8 b
    rw [ha_eq] at h2
    rcases hmod with hm | hm <;> omega

end Erdos699
