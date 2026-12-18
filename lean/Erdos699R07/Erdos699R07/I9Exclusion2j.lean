/-
  Erdos699R07/I9Exclusion2j.lean
  Pure Lean 4 (Init-only, zero Mathlib, zero grind) proof of Theorem 10B for i = 9, n = 2j.
-/

import Erdos699R07.I9SmoothBase

namespace Erdos699R07

theorem thm10b_i9_no_2j (j : Nat) (hj : 10 <= j)
    (hT1 : ∀ p r : Nat, 11 <= p -> IsPrime p -> r <= 8 -> p ∣ 2 * j - r -> p ∣ prodRange j r) :
    False := by
  have hsmooth : ∀ r, (r = 1 \/ r = 3 \/ r = 5 \/ r = 7) -> IsSmooth357 (2 * j - r) := by
    intro r hr
    have hr8 : r <= 8 := by rcases hr with rfl | rfl | rfl | rfl <;> omega
    refine ⟨by omega, ?_, fun p hp11 hp hpd => ?_⟩
    · rcases hr with rfl | rfl | rfl | rfl <;> omega
    · have hdabs := dvd_cprod_abs_of_linear (by omega) (by omega) hpd (hT1 p r hp11 hp hr8 hpd)
      rcases hr with rfl | rfl | rfl | rfl
      · exact no_ge11_prime_dvd_const hp11 hp (show (cprod 2 1 1).natAbs = 2^0*3^0*5^0*7^0 by decide) hdabs
      · exact no_ge11_prime_dvd_const hp11 hp (show (cprod 2 3 3).natAbs = 2^0*3^2*5^0*7^0 by decide) hdabs
      · exact no_ge11_prime_dvd_const hp11 hp (show (cprod 2 5 5).natAbs = 2^0*3^2*5^2*7^0 by decide) hdabs
      · exact no_ge11_prime_dvd_const hp11 hp (show (cprod 2 7 7).natAbs = 2^0*3^2*5^2*7^2 by decide) hdabs
  let x1 := 2 * j - 7; let x2 := 2 * j - 5; let x3 := 2 * j - 3; let x4 := 2 * j - 1
  have d12 : x2 - x1 = 2 := by omega
  have d13 : x3 - x1 = 4 := by omega
  have d14 : x4 - x1 = 6 := by omega
  have d23 : x3 - x2 = 2 := by omega
  have d24 : x4 - x2 = 4 := by omega
  have d34 : x4 - x3 = 2 := by omega
  have hb5 := bNat_sum_le_1_of_pairwise
    (p1 := (x1 % 5 == 0)) (p2 := (x2 % 5 == 0)) (p3 := (x3 % 5 == 0)) (p4 := (x4 % 5 == 0))
    (not_both_mod_eq0 (by omega) (by rw [d12]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d13]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d14]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d23]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d24]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d34]; decide))
  have hb7 := bNat_sum_le_1_of_pairwise
    (p1 := (x1 % 7 == 0)) (p2 := (x2 % 7 == 0)) (p3 := (x3 % 7 == 0)) (p4 := (x4 % 7 == 0))
    (not_both_mod_eq0 (by omega) (by rw [d12]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d13]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d14]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d23]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d24]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d34]; decide))
  have checkPair : ∀ u v, IsSmooth357 u -> IsSmooth357 v -> 11 <= u -> u < v ->
      (v - u = 2 \/ v - u = 4 \/ v - u = 6) ->
      (u % 5 == 0 || u % 7 == 0) = false -> (v % 5 == 0 || v % 7 == 0) = false -> False := by
    intro u v hsu hsv hu11 huv hdiff hu hv
    have hu5 : u % 5 ≠ 0 := by intro h; simp [h] at hu
    have hu7 : u % 7 ≠ 0 := by intro h; simp [h] at hu
    have hv5 : v % 5 ≠ 0 := by intro h; simp [h] at hv
    have hv7 : v % 7 ≠ 0 := by intro h; simp [h] at hv
    rcases smooth357_pow_only3 u hsu hu5 hu7 with ⟨bu, rfl⟩
    rcases smooth357_pow_only3 v hsv hv5 hv7 with ⟨bv, rfl⟩
    rcases hdiff with h2 | h4 | h6
    · have := pow3_diff_2_or_4 bu bv (Or.inl h2); omega
    · have := pow3_diff_2_or_4 bu bv (Or.inr h4); omega
    · rcases pow3_diff_6 bu bv h6 with ⟨rfl, rfl⟩
      have h31 : 3 ^ 1 = 3 := by decide
      omega
  have hs7 := hsmooth 7 (Or.inr (Or.inr (Or.inr rfl)))
  have hs5 := hsmooth 5 (Or.inr (Or.inr (Or.inl rfl)))
  have hs3 := hsmooth 3 (Or.inr (Or.inl rfl))
  have hs1 := hsmooth 1 (Or.inl rfl)
  rcases bool_pair_of_at_most_one _ _ _ _ _ _ _ _ hb5 hb7 with
    ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h1, h4⟩ | ⟨h2, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h4⟩
  · exact checkPair x1 x2 hs7 hs5 (by omega) (by omega) (Or.inl d12) h1 h2
  · exact checkPair x1 x3 hs7 hs3 (by omega) (by omega) (Or.inr (Or.inl d13)) h1 h3
  · exact checkPair x1 x4 hs7 hs1 (by omega) (by omega) (Or.inr (Or.inr d14)) h1 h4
  · exact checkPair x2 x3 hs5 hs3 (by omega) (by omega) (Or.inl d23) h2 h3
  · exact checkPair x2 x4 hs5 hs1 (by omega) (by omega) (Or.inr (Or.inl d24)) h2 h4
  · exact checkPair x3 x4 hs3 hs1 (by omega) (by omega) (Or.inl d34) h3 h4

end Erdos699R07
