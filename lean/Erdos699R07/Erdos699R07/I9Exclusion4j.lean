/-
  Erdos699R07/I9Exclusion4j.lean
  Pure Lean 4 (Init-only, zero Mathlib, zero grind) formalization of Theorem 10B for i = 9, n = 4j:
  - Elementary mod-{3,4,5,7,8} elimination of A = 2j-3, B = 2j-1, C = 4j-3, D = 4j-1
  - Complete proof of `i9_no_4j_smooth_core` and `thm10b_i9_no_4j` for all j >= 10
-/

import Erdos699R07.I9SmoothBase

namespace Erdos699R07

private theorem mod_pow_step_dvd {q e m : Nat} (hq : q % m = 0) (he : 1 <= e) :
    (q ^ e) % m = 0 := by
  rw [pow_pred_mul (by omega)]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hq) (Nat.dvd_mul_right q _))

private theorem pow3_mod8 (e : Nat) : 3 ^ e % 8 = 1 \/ 3 ^ e % 8 = 3 := by
  induction e with
  | zero => left; decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> decide

private theorem pow5_mod8 (e : Nat) : 5 ^ e % 8 = 1 \/ 5 ^ e % 8 = 5 := by
  induction e with
  | zero => left; decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> decide

private theorem pow7_mod8 (e : Nat) : 7 ^ e % 8 = 1 \/ 7 ^ e % 8 = 7 := by
  induction e with
  | zero => left; decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> decide

private theorem pow5_mod4 (e : Nat) : 5 ^ e % 4 = 1 := by
  induction e with | zero => decide | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem pow7_mod3 (e : Nat) : 7 ^ e % 3 = 1 := by
  induction e with | zero => decide | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem smooth357_pow3_mod_facts (n : Nat) (hs : IsSmooth357 n) (h1 : 1 < n)
    (h5 : n % 5 ≠ 0) (h7 : n % 7 ≠ 0) : n % 3 = 0 /\ (n % 8 = 1 \/ n % 8 = 3) := by
  rcases smooth357_pow_only3 n hs h5 h7 with ⟨a, rfl⟩
  have ha1 : 1 <= a := by
    cases a with
    | zero => exact absurd h1 (by decide)
    | succ _ => omega
  exact ⟨mod_pow_step_dvd (by decide) ha1, pow3_mod8 a⟩

private theorem smooth357_pow5_mod_facts (n : Nat) (hs : IsSmooth357 n) (h1 : 1 < n)
    (h3 : n % 3 ≠ 0) (h7 : n % 7 ≠ 0) : n % 5 = 0 /\ n % 4 = 1 /\ (n % 8 = 1 \/ n % 8 = 5) := by
  rcases smooth357_pow_only5 n hs h3 h7 with ⟨b, rfl⟩
  have hb1 : 1 <= b := by
    cases b with
    | zero => exact absurd h1 (by decide)
    | succ _ => omega
  exact ⟨mod_pow_step_dvd (by decide) hb1, pow5_mod4 b, pow5_mod8 b⟩

private theorem smooth357_pow7_mod_facts (n : Nat) (hs : IsSmooth357 n) (h1 : 1 < n)
    (h3 : n % 3 ≠ 0) (h5 : n % 5 ≠ 0) : n % 7 = 0 /\ n % 3 = 1 /\ (n % 8 = 1 \/ n % 8 = 7) := by
  rcases smooth357_pow_only7 n hs h3 h5 with ⟨c, rfl⟩
  have hc1 : 1 <= c := by
    cases c with
    | zero => exact absurd h1 (by decide)
    | succ _ => omega
  exact ⟨mod_pow_step_dvd (by decide) hc1, pow7_mod3 c, pow7_mod8 c⟩

private theorem smooth357_gt1_has357 (n : Nat) (hs : IsSmooth357 n) (h1 : 1 < n) :
    n % 3 = 0 \/ n % 5 = 0 \/ n % 7 = 0 := by
  by_cases h3 : n % 3 = 0
  · exact Or.inl h3
  · by_cases h5 : n % 5 = 0
    · exact Or.inr (Or.inl h5)
    · have ⟨h7, _, _⟩ := smooth357_pow7_mod_facts n hs h1 h3 h5
      exact Or.inr (Or.inr h7)

private theorem arith_A_mod3_ne0_of_B1 {A B : Nat} (hB : 2 <= B) (hA : A = B - 2)
    (h : B % 3 = 1) : A % 3 ≠ 0 := by omega

private theorem arith_A_mod7_ne0_of_B0 {A B : Nat} (hB : 2 <= B) (hA : A = B - 2)
    (h : B % 7 = 0) : A % 7 ≠ 0 := by omega

private theorem arith_D_mod8_7 {A B D : Nat} (hB : 2 <= B) (hA : A = B - 2) (hD : D = 2 * B + 1)
    (hA4 : A % 4 = 1) (hB8 : B % 8 = 1 \/ B % 8 = 7) : D % 8 = 7 := by
  rcases hB8 with h | h <;> omega

private theorem arith_D_mod8_ne_13 {D : Nat} (h7 : D % 8 = 7) (h : D % 8 = 1 \/ D % 8 = 3) :
    False := by
  rcases h with h | h <;> omega

private theorem arith_D_mod8_ne_15 {D : Nat} (h7 : D % 8 = 7) (h : D % 8 = 1 \/ D % 8 = 5) :
    False := by
  rcases h with h | h <;> omega

private theorem arith_D_mod8_3 {B D : Nat} (hD : D = 2 * B + 1)
    (hB8 : B % 8 = 1 \/ B % 8 = 5) : D % 8 = 3 := by
  rcases hB8 with h | h <;> omega

private theorem arith_D_mod8_3_ne_17 {D : Nat} (h3 : D % 8 = 3) (h : D % 8 = 1 \/ D % 8 = 7) :
    False := by
  rcases h with h | h <;> omega

private theorem arith_A_mod3_2_of_D0 {A B D : Nat} (hB : 2 <= B) (hA : A = B - 2)
    (hD : D = 2 * B + 1) (hD3 : D % 3 = 0) : A % 3 = 2 := by omega

private theorem arith_A_mod5_ne0_of_B0 {A B : Nat} (hB : 2 <= B) (hA : A = B - 2)
    (hB5 : B % 5 = 0) : A % 5 ≠ 0 := by omega

private theorem arith_BD_mod8_contra {B D : Nat} (hD : D = 2 * B + 1)
    (hB8 : B % 8 = 1 \/ B % 8 = 3) (hD8 : D % 8 = 1 \/ D % 8 = 5) : False := by
  rcases hB8 with h1 | h1 <;> rcases hD8 with h2 | h2 <;> omega

private theorem arith_A_mod3_ne0_of_B0 {A B : Nat} (hB : 2 <= B) (hA : A = B - 2)
    (hB3 : B % 3 = 0) : A % 3 ≠ 0 := by omega

private theorem arith_A_mod5_ne0_of_C0 {A B C : Nat} (hB : 2 <= B) (hA : A = B - 2)
    (hC : C = 2 * B - 1) (hC5 : C % 5 = 0) : A % 5 ≠ 0 := by omega

private theorem arith_AD_mod7_contra {A B D : Nat} (hB : 2 <= B) (hA : A = B - 2)
    (hD : D = 2 * B + 1) (hA7 : A % 7 = 0) (hD7 : D % 7 = 0) : False := by omega

private theorem i9_4j_case_B7 (A B D : Nat) (hA1 : 1 < A) (hB1 : 1 < B) (hD1 : 1 < D)
    (hB2 : 2 <= B) (hA : A = B - 2) (hD : D = 2 * B + 1)
    (hsA : IsSmooth357 A) (hsB : IsSmooth357 B) (hsD : IsSmooth357 D)
    (hB_pure3 : ¬ (B % 3 = 0 /\ B % 7 = 0)) (hB_pure5 : ¬ (B % 5 = 0 /\ B % 7 = 0))
    (hD_pure35 : ¬ (D % 3 = 0 /\ D % 5 = 0)) (hBD7 : ¬ (B % 7 = 0 /\ D % 7 = 0))
    (hB7 : B % 7 = 0) : False := by
  have ⟨_, hB_m3, hB_m8⟩ :=
    smooth357_pow7_mod_facts B hsB hB1 (fun h => hB_pure3 ⟨h, hB7⟩) (fun h => hB_pure5 ⟨h, hB7⟩)
  have hA3 : A % 3 ≠ 0 := arith_A_mod3_ne0_of_B1 hB2 hA hB_m3
  have hA7 : A % 7 ≠ 0 := arith_A_mod7_ne0_of_B0 hB2 hA hB7
  have ⟨_, hA_m4, _⟩ := smooth357_pow5_mod_facts A hsA hA1 hA3 hA7
  have hD_m8 : D % 8 = 7 := arith_D_mod8_7 hB2 hA hD hA_m4 hB_m8
  have hD7 : D % 7 ≠ 0 := fun h => hBD7 ⟨hB7, h⟩
  by_cases hD3 : D % 3 = 0
  · have ⟨_, hD8⟩ := smooth357_pow3_mod_facts D hsD hD1 (fun h => hD_pure35 ⟨hD3, h⟩) hD7
    exact arith_D_mod8_ne_13 hD_m8 hD8
  · have ⟨_, _, hD8⟩ := smooth357_pow5_mod_facts D hsD hD1 hD3 hD7
    exact arith_D_mod8_ne_15 hD_m8 hD8

private theorem i9_4j_case_B5 (A B D : Nat) (hA1 : 1 < A) (hB1 : 1 < B) (hD1 : 1 < D)
    (hB2 : 2 <= B) (hA : A = B - 2) (hD : D = 2 * B + 1)
    (hsA : IsSmooth357 A) (hsB : IsSmooth357 B) (hsD : IsSmooth357 D)
    (hB_pure35 : ¬ (B % 3 = 0 /\ B % 5 = 0)) (hB_pure57 : ¬ (B % 5 = 0 /\ B % 7 = 0))
    (hD_pure37 : ¬ (D % 3 = 0 /\ D % 7 = 0)) (hBD5 : ¬ (B % 5 = 0 /\ D % 5 = 0))
    (hB5 : B % 5 = 0) : False := by
  have ⟨_, _, hB_m8⟩ :=
    smooth357_pow5_mod_facts B hsB hB1 (fun h => hB_pure35 ⟨h, hB5⟩) (fun h => hB_pure57 ⟨hB5, h⟩)
  have hD_m8 : D % 8 = 3 := arith_D_mod8_3 hD hB_m8
  have hD5 : D % 5 ≠ 0 := fun h => hBD5 ⟨hB5, h⟩
  have hD7 : D % 7 ≠ 0 := by
    intro hD7
    have ⟨_, _, hD8⟩ :=
      smooth357_pow7_mod_facts D hsD hD1 (fun h => hD_pure37 ⟨h, hD7⟩) hD5
    exact arith_D_mod8_3_ne_17 hD_m8 hD8
  have ⟨hD3, _⟩ := smooth357_pow3_mod_facts D hsD hD1 hD5 hD7
  have hA_m3_eq2 : A % 3 = 2 := arith_A_mod3_2_of_D0 hB2 hA hD hD3
  have hA3 : A % 3 ≠ 0 := by rw [hA_m3_eq2]; decide
  have hA5 : A % 5 ≠ 0 := arith_A_mod5_ne0_of_B0 hB2 hA hB5
  have ⟨_, hA_m3_eq1, _⟩ := smooth357_pow7_mod_facts A hsA hA1 hA3 hA5
  rw [hA_m3_eq2] at hA_m3_eq1
  exact absurd hA_m3_eq1 (by decide)

private theorem i9_4j_case_B3 (A B C D : Nat) (hA1 : 1 < A) (hB1 : 1 < B) (hC1 : 1 < C) (hD1 : 1 < D)
    (hB2 : 2 <= B) (hA : A = B - 2) (hC : C = 2 * B - 1) (hD : D = 2 * B + 1)
    (hsA : IsSmooth357 A) (hsB : IsSmooth357 B) (hsC : IsSmooth357 C) (hsD : IsSmooth357 D)
    (hB_pure35 : ¬ (B % 3 = 0 /\ B % 5 = 0)) (hB_pure37 : ¬ (B % 3 = 0 /\ B % 7 = 0))
    (hD_pure57 : ¬ (D % 5 = 0 /\ D % 7 = 0))
    (hBC3 : ¬ (B % 3 = 0 /\ C % 3 = 0)) (hBD3 : ¬ (B % 3 = 0 /\ D % 3 = 0))
    (hCD7 : ¬ (C % 7 = 0 /\ D % 7 = 0))
    (hB3 : B % 3 = 0) : False := by
  have ⟨_, hB_m8⟩ :=
    smooth357_pow3_mod_facts B hsB hB1 (fun h => hB_pure35 ⟨hB3, h⟩) (fun h => hB_pure37 ⟨hB3, h⟩)
  have hD3 : D % 3 ≠ 0 := fun h => hBD3 ⟨hB3, h⟩
  have hD5 : D % 5 ≠ 0 := by
    intro hD5
    have ⟨_, _, hD8⟩ :=
      smooth357_pow5_mod_facts D hsD hD1 hD3 (fun h => hD_pure57 ⟨hD5, h⟩)
    exact arith_BD_mod8_contra hD hB_m8 hD8
  have ⟨hD7, _, _⟩ := smooth357_pow7_mod_facts D hsD hD1 hD3 hD5
  have hC3 : C % 3 ≠ 0 := fun h => hBC3 ⟨hB3, h⟩
  have hC7 : C % 7 ≠ 0 := fun h => hCD7 ⟨h, hD7⟩
  have ⟨hC5, _, _⟩ := smooth357_pow5_mod_facts C hsC hC1 hC3 hC7
  have hA3 : A % 3 ≠ 0 := arith_A_mod3_ne0_of_B0 hB2 hA hB3
  have hA5 : A % 5 ≠ 0 := arith_A_mod5_ne0_of_C0 hB2 hA hC hC5
  have ⟨hA7, _, _⟩ := smooth357_pow7_mod_facts A hsA hA1 hA3 hA5
  exact arith_AD_mod7_contra hB2 hA hD hA7 hD7

private theorem pure_of_triple (X Y Z : Nat)
    (hY : Y % 3 = 0 \/ Y % 5 = 0 \/ Y % 7 = 0)
    (hZ : Z % 3 = 0 \/ Z % 5 = 0 \/ Z % 7 = 0)
    (hd : ∀ q, (q = 3 \/ q = 5 \/ q = 7) ->
      ¬ (X % q = 0 /\ Y % q = 0) /\ ¬ (X % q = 0 /\ Z % q = 0) /\ ¬ (Y % q = 0 /\ Z % q = 0)) :
    ¬ (X % 3 = 0 /\ X % 5 = 0) /\ ¬ (X % 3 = 0 /\ X % 7 = 0) /\ ¬ (X % 5 = 0 /\ X % 7 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨h3, h5⟩
    rcases hY with hY3 | hY5 | hY7
    · exact (hd 3 (Or.inl rfl)).1 ⟨h3, hY3⟩
    · exact (hd 5 (Or.inr (Or.inl rfl))).1 ⟨h5, hY5⟩
    · rcases hZ with hZ3 | hZ5 | hZ7
      · exact (hd 3 (Or.inl rfl)).2.1 ⟨h3, hZ3⟩
      · exact (hd 5 (Or.inr (Or.inl rfl))).2.1 ⟨h5, hZ5⟩
      · exact (hd 7 (Or.inr (Or.inr rfl))).2.2 ⟨hY7, hZ7⟩
  · intro ⟨h3, h7⟩
    rcases hY with hY3 | hY5 | hY7
    · exact (hd 3 (Or.inl rfl)).1 ⟨h3, hY3⟩
    · rcases hZ with hZ3 | hZ5 | hZ7
      · exact (hd 3 (Or.inl rfl)).2.1 ⟨h3, hZ3⟩
      · exact (hd 5 (Or.inr (Or.inl rfl))).2.2 ⟨hY5, hZ5⟩
      · exact (hd 7 (Or.inr (Or.inr rfl))).2.1 ⟨h7, hZ7⟩
    · exact (hd 7 (Or.inr (Or.inr rfl))).1 ⟨h7, hY7⟩
  · intro ⟨h5, h7⟩
    rcases hY with hY3 | hY5 | hY7
    · rcases hZ with hZ3 | hZ5 | hZ7
      · exact (hd 3 (Or.inl rfl)).2.2 ⟨hY3, hZ3⟩
      · exact (hd 5 (Or.inr (Or.inl rfl))).2.1 ⟨h5, hZ5⟩
      · exact (hd 7 (Or.inr (Or.inr rfl))).2.1 ⟨h7, hZ7⟩
    · exact (hd 5 (Or.inr (Or.inl rfl))).1 ⟨h5, hY5⟩
    · exact (hd 7 (Or.inr (Or.inr rfl))).1 ⟨h7, hY7⟩

theorem i9_no_4j_smooth_core (A B C D : Nat)
    (_hB_odd : B % 2 = 1) (hB19 : 19 <= B)
    (hA : A = B - 2) (hC : C = 2 * B - 1) (hD : D = 2 * B + 1)
    (hsA : IsSmooth357 A) (hsB : IsSmooth357 B) (hsC : IsSmooth357 C) (hsD : IsSmooth357 D) :
    False := by
  have hA1 : 1 < A := by omega
  have hB1 : 1 < B := by omega
  have hC1 : 1 < C := by omega
  have hD1 : 1 < D := by omega
  have hB2 : 2 <= B := by omega
  have hdisj : ∀ q, (q = 3 \/ q = 5 \/ q = 7) ->
      ¬ (B % q = 0 /\ C % q = 0) /\ ¬ (B % q = 0 /\ D % q = 0) /\ ¬ (C % q = 0 /\ D % q = 0) := by
    intro q hq
    refine ⟨?_, ?_, ?_⟩ <;> intro ⟨hx, hy⟩
    · have : C + 1 = 2 * B := by omega
      rcases hq with rfl | rfl | rfl <;> omega
    · have : D = 2 * B + 1 := by omega
      rcases hq with rfl | rfl | rfl <;> omega
    · have : D - C = 2 := by omega
      rcases hq with rfl | rfl | rfl <;> omega
  have hB357 := smooth357_gt1_has357 B hsB hB1
  have hC357 := smooth357_gt1_has357 C hsC hC1
  have hD357 := smooth357_gt1_has357 D hsD hD1
  have hd_perm1 : ∀ q, (q = 3 \/ q = 5 \/ q = 7) ->
      ¬ (D % q = 0 /\ B % q = 0) /\ ¬ (D % q = 0 /\ C % q = 0) /\ ¬ (B % q = 0 /\ C % q = 0) :=
    fun q hq => ⟨fun ⟨hd, hb⟩ => (hdisj q hq).2.1 ⟨hb, hd⟩, fun ⟨hd, hc⟩ => (hdisj q hq).2.2 ⟨hc, hd⟩, (hdisj q hq).1⟩
  have hBpure := pure_of_triple B C D hC357 hD357 hdisj
  have hDpure := pure_of_triple D B C hB357 hC357 hd_perm1
  rcases hB357 with h3 | h5 | h7
  · exact i9_4j_case_B3 A B C D hA1 hB1 hC1 hD1 hB2 hA hC hD hsA hsB hsC hsD
      hBpure.1 hBpure.2.1 hDpure.2.2
      (hdisj 3 (Or.inl rfl)).1 (hdisj 3 (Or.inl rfl)).2.1 (hdisj 7 (Or.inr (Or.inr rfl))).2.2 h3
  · exact i9_4j_case_B5 A B D hA1 hB1 hD1 hB2 hA hD hsA hsB hsD
      hBpure.1 hBpure.2.2 hDpure.2.1 (hdisj 5 (Or.inr (Or.inl rfl))).2.1 h5
  · exact i9_4j_case_B7 A B D hA1 hB1 hD1 hB2 hA hD hsA hsB hsD
      hBpure.2.1 hBpure.2.2 hDpure.1 (hdisj 7 (Or.inr (Or.inr rfl))).2.1 h7

theorem thm10b_i9_no_4j (j : Nat) (hj : 10 <= j)
    (hT1 : ∀ p r : Nat, 11 <= p -> IsPrime p -> r <= 8 -> p ∣ 4 * j - r -> p ∣ prodRange j r) :
    False := by
  have hsD : IsSmooth357 (4 * j - 1) := by
    refine ⟨by omega, by omega, fun p hp11 hp hpd => ?_⟩
    have hdabs := dvd_cprod_abs_of_linear (by omega) (by omega) hpd (hT1 p 1 hp11 hp (by omega) hpd)
    exact no_ge11_prime_dvd_const hp11 hp (show (cprod 4 1 1).natAbs = 2^0*3^1*5^0*7^0 by decide) hdabs
  have hsC : IsSmooth357 (4 * j - 3) := by
    refine ⟨by omega, by omega, fun p hp11 hp hpd => ?_⟩
    have hdabs := dvd_cprod_abs_of_linear (by omega) (by omega) hpd (hT1 p 3 hp11 hp (by omega) hpd)
    exact no_ge11_prime_dvd_const hp11 hp (show (cprod 4 3 3).natAbs = 2^0*3^3*5^1*7^0 by decide) hdabs
  have hsB : IsSmooth357 (2 * j - 1) := by
    refine ⟨by omega, by omega, fun p hp11 hp hpd => ?_⟩
    have h4 : p ∣ 4 * j - 2 := by
      have heq : 4 * j - 2 = 2 * (2 * j - 1) := by omega
      rw [heq]; exact Nat.dvd_trans hpd ⟨2, by rw [Nat.mul_comm]⟩
    have hdabs := dvd_cprod_abs_of_linear (by omega) (by omega) h4 (hT1 p 2 hp11 hp (by omega) h4)
    exact no_ge11_prime_dvd_const hp11 hp (show (cprod 4 2 2).natAbs = 2^3*3^1*5^0*7^0 by decide) hdabs
  have hsA : IsSmooth357 (2 * j - 3) := by
    refine ⟨by omega, by omega, fun p hp11 hp hpd => ?_⟩
    have h4 : p ∣ 4 * j - 6 := by
      have heq : 4 * j - 6 = 2 * (2 * j - 3) := by omega
      rw [heq]; exact Nat.dvd_trans hpd ⟨2, by rw [Nat.mul_comm]⟩
    have hdabs := dvd_cprod_abs_of_linear (by omega) (by omega) h4 (hT1 p 6 hp11 hp (by omega) h4)
    exact no_ge11_prime_dvd_const hp11 hp (show (cprod 4 6 6).natAbs = 2^7*3^4*5^1*7^1 by decide) hdabs
  exact i9_no_4j_smooth_core (2 * j - 3) (2 * j - 1) (4 * j - 3) (4 * j - 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) hsA hsB hsC hsD

end Erdos699R07
