/-
  Erdos699R07/I9Exclusion3j.lean
  Pure Lean 4 (Init-only, zero Mathlib, zero grind) proof of Theorem 10B for i = 9, n = 3j.
-/

import Erdos699R07.I9SmoothBase

namespace Erdos699R07

theorem thm10b_i9_no_3j (j : Nat) (hj : 10 <= j)
    (hT1 : ∀ p r : Nat, 11 <= p -> IsPrime p -> r <= 8 -> p ∣ 3 * j - r -> p ∣ prodRange j r) :
    False := by
  have hsmooth : ∀ r, (r = 1 \/ r = 2 \/ r = 4 \/ r = 5) -> IsSmooth257 (3 * j - r) := by
    intro r hr
    have hr8 : r <= 8 := by rcases hr with rfl | rfl | rfl | rfl <;> omega
    refine ⟨by omega, ?_, fun p hp11 hp hpd => ?_⟩
    · rcases hr with rfl | rfl | rfl | rfl <;> omega
    · have hdabs := dvd_cprod_abs_of_linear (by omega) (by omega) hpd (hT1 p r hp11 hp hr8 hpd)
      rcases hr with rfl | rfl | rfl | rfl
      · exact no_ge11_prime_dvd_const hp11 hp (show (cprod 3 1 1).natAbs = 2^1*3^0*5^0*7^0 by decide) hdabs
      · exact no_ge11_prime_dvd_const hp11 hp (show (cprod 3 2 2).natAbs = 2^3*3^0*5^0*7^0 by decide) hdabs
      · exact no_ge11_prime_dvd_const hp11 hp (show (cprod 3 4 4).natAbs = 2^6*3^0*5^1*7^0 by decide) hdabs
      · exact no_ge11_prime_dvd_const hp11 hp (show (cprod 3 5 5).natAbs = 2^4*3^0*5^2*7^1 by decide) hdabs
  let y1 := 3 * j - 5; let y2 := 3 * j - 4; let y3 := 3 * j - 2; let y4 := 3 * j - 1
  have d12 : y2 - y1 = 1 := by omega
  have d13 : y3 - y1 = 3 := by omega
  have d14 : y4 - y1 = 4 := by omega
  have d23 : y3 - y2 = 2 := by omega
  have d24 : y4 - y2 = 3 := by omega
  have d34 : y4 - y3 = 1 := by omega
  have hb5 := bNat_sum_le_1_of_pairwise
    (p1 := (y1 % 5 == 0)) (p2 := (y2 % 5 == 0)) (p3 := (y3 % 5 == 0)) (p4 := (y4 % 5 == 0))
    (not_both_mod_eq0 (by omega) (by rw [d12]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d13]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d14]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d23]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d24]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d34]; decide))
  have hb7 := bNat_sum_le_1_of_pairwise
    (p1 := (y1 % 7 == 0)) (p2 := (y2 % 7 == 0)) (p3 := (y3 % 7 == 0)) (p4 := (y4 % 7 == 0))
    (not_both_mod_eq0 (by omega) (by rw [d12]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d13]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d14]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d23]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d24]; decide))
    (not_both_mod_eq0 (by omega) (by rw [d34]; decide))
  have checkPair : ∀ u v, IsSmooth257 u -> IsSmooth257 v -> 22 <= u -> u < v -> v - u <= 4 ->
      (u % 5 == 0 || u % 7 == 0) = false -> (v % 5 == 0 || v % 7 == 0) = false -> False := by
    intro u v hsu hsv hu22 huv hle hu hv
    have hu5 : u % 5 ≠ 0 := by intro h; simp [h] at hu
    have hu7 : u % 7 ≠ 0 := by intro h; simp [h] at hu
    have hv5 : v % 5 ≠ 0 := by intro h; simp [h] at hv
    have hv7 : v % 7 ≠ 0 := by intro h; simp [h] at hv
    rcases smooth257_pow_only2 u hsu hu5 hu7 with ⟨au, rfl⟩
    rcases smooth257_pow_only2 v hsv hv5 hv7 with ⟨av, rfl⟩
    have := pow2_diff_le_4 au av (by omega) hle; omega
  have hs5 := hsmooth 5 (Or.inr (Or.inr (Or.inr rfl)))
  have hs4 := hsmooth 4 (Or.inr (Or.inr (Or.inl rfl)))
  have hs2 := hsmooth 2 (Or.inr (Or.inl rfl))
  have hs1 := hsmooth 1 (Or.inl rfl)
  rcases bool_pair_of_at_most_one _ _ _ _ _ _ _ _ hb5 hb7 with
    ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h1, h4⟩ | ⟨h2, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h4⟩
  · exact checkPair y1 y2 hs5 hs4 (by omega) (by omega) (by omega) h1 h2
  · exact checkPair y1 y3 hs5 hs2 (by omega) (by omega) (by omega) h1 h3
  · exact checkPair y1 y4 hs5 hs1 (by omega) (by omega) (by omega) h1 h4
  · exact checkPair y2 y3 hs4 hs2 (by omega) (by omega) (by omega) h2 h3
  · exact checkPair y2 y4 hs4 hs1 (by omega) (by omega) (by omega) h2 h4
  · exact checkPair y3 y4 hs2 hs1 (by omega) (by omega) (by omega) h3 h4

end Erdos699R07
