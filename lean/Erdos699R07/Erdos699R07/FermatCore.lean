/-
  Erdos699R07/FermatCore.lean
  Pure Lean 4 (Init-only, zero Mathlib, zero grind) core algorithms & Fermat's Little Theorem:
  - `gcd`, fuel-based Kummer carry counter `kummerCarryCount`, modular exponentiation `modPowWithFuel`
  - Binomial theorem over `sumRange` and formal proof of `fermat_little_theorem`
-/

import Erdos699R07.PrimeCore

namespace Erdos699R07

def gcd (a b : Nat) : Nat := Nat.gcd a b

def kummerCarryLoop (fuel a b p carry acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    if a == 0 && b == 0 then acc
    else
      let s := (a % p) + (b % p) + carry
      let c := if s >= p then 1 else 0
      kummerCarryLoop fuel' (a / p) (b / p) p c (acc + c)

def kummerCarryCount (n j p : Nat) : Nat :=
  if p < 2 || j > n then 0
  else kummerCarryLoop (Nat.log2 n + 2) j (n - j) p 0 0

def kummerStepN (steps a b p carry acc : Nat) : Nat × Nat × Nat × Nat :=
  match steps with
  | 0 => (a, b, carry, acc)
  | s + 1 =>
    if a == 0 && b == 0 then (0, 0, carry, acc)
    else
      let sum := (a % p) + (b % p) + carry
      let c := if sum >= p then 1 else 0
      kummerStepN s (a / p) (b / p) p c (acc + c)

private theorem kummerCarryLoop_zero (s p carry acc : Nat) :
    kummerCarryLoop s 0 0 p carry acc = acc := by
  cases s with
  | zero => rfl
  | succ _ => unfold kummerCarryLoop; simp

theorem kummerCarryLoop_add (s1 s2 a b p carry acc : Nat) :
    kummerCarryLoop (s1 + s2) a b p carry acc =
      let st := kummerStepN s1 a b p carry acc
      kummerCarryLoop s2 st.1 st.2.1 p st.2.2.1 st.2.2.2 := by
  induction s1 generalizing a b carry acc with
  | zero => simp [kummerStepN]
  | succ k ih =>
    have hsucc : (k + 1) + s2 = (k + s2) + 1 := by omega
    rw [hsucc]
    conv => lhs; unfold kummerCarryLoop
    conv => rhs; dsimp only; unfold kummerStepN
    by_cases hdone : (a == 0 && b == 0) = true
    · have ha : a = 0 := by simp at hdone; exact hdone.1
      have hb : b = 0 := by simp at hdone; exact hdone.2
      subst ha; subst hb
      simp only [hdone, ↓reduceIte]
      exact (kummerCarryLoop_zero s2 p carry acc).symm
    · have hfalse : (a == 0 && b == 0) = false :=
        Bool.eq_false_iff.mpr (fun h => hdone h)
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      exact ih (a / p) (b / p) _ _

def modPowLoop (fuel b e m acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      modPowLoop fuel' ((b * b) % m) (e / 2) m acc'

def modPowWithFuel (fuel b e m : Nat) : Nat :=
  if m <= 1 then 0 else modPowLoop fuel (b % m) e m 1

def modPowStepN (steps b e m acc : Nat) : Nat × Nat × Nat :=
  match steps with
  | 0 => (b, e, acc)
  | s + 1 =>
    if e == 0 then (b, 0, acc)
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      modPowStepN s ((b * b) % m) (e / 2) m acc'

private theorem modPowLoop_zero (s b m acc : Nat) :
    modPowLoop s b 0 m acc = acc := by
  cases s with
  | zero => rfl
  | succ _ => unfold modPowLoop; simp

theorem modPowLoop_add (s1 s2 b e m acc : Nat) :
    modPowLoop (s1 + s2) b e m acc =
      let st := modPowStepN s1 b e m acc
      modPowLoop s2 st.1 st.2.1 m st.2.2 := by
  induction s1 generalizing b e acc with
  | zero => simp [modPowStepN]
  | succ k ih =>
    have hsucc : (k + 1) + s2 = (k + s2) + 1 := by omega
    rw [hsucc]
    conv => lhs; unfold modPowLoop
    conv => rhs; dsimp only; unfold modPowStepN
    by_cases h0 : (e == 0) = true
    · have he : e = 0 := beq_iff_eq.mp h0
      subst he
      simp only [h0, ↓reduceIte]
      exact (modPowLoop_zero s2 b m acc).symm
    · have hfalse : (e == 0) = false :=
        Bool.eq_false_iff.mpr (fun h => h0 h)
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      exact ih ((b * b) % m) (e / 2) _

/-! ### Fermat's Little Theorem -/

private theorem isPrime_dvd_fact_iff {p n : Nat} (hp : IsPrime p) :
    p ∣ fact n <-> p <= n := by
  induction n with
  | zero =>
    have hf0 : fact 0 = 1 := rfl
    constructor
    · intro hd
      rw [hf0] at hd
      have := Nat.le_of_dvd (by omega) hd
      have := hp.1
      omega
    · intro hle
      have := hp.1
      omega
  | succ k ih =>
    unfold fact
    constructor
    · intro hd
      rcases isPrime_dvd_mul hp hd with hk1 | hfk
      · exact Nat.le_of_dvd (by omega) hk1
      · have := ih.mp hfk; omega
    · intro hle
      by_cases heq : p = k + 1
      · subst heq; exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_trans (ih.mpr (by omega)) (Nat.dvd_mul_left _ _)

private theorem prime_dvd_pascalChoose (r k : Nat) (hr : IsPrime r) (hk0 : 0 < k) (hkr : k < r) :
    r ∣ pascalChoose r k := by
  have hmul := pascalChoose_mul_fact r k (by omega)
  have hdvd_fact : r ∣ fact r := (isPrime_dvd_fact_iff hr).mpr (Nat.le_refl r)
  rw [← hmul] at hdvd_fact
  rcases isPrime_dvd_mul hr hdvd_fact with hC | hrest
  · exact hC
  · exfalso
    rcases isPrime_dvd_mul hr hrest with hk | hrk
    · have := (isPrime_dvd_fact_iff hr).mp hk; omega
    · have := (isPrime_dvd_fact_iff hr).mp hrk; omega

private def sumRange : Nat -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

private theorem sumRange_add (n : Nat) (f g : Nat -> Nat) :
    sumRange n (fun k => f k + g k) = sumRange n f + sumRange n g := by
  induction n with | zero => rfl | succ k ih => simp only [sumRange, ih]; omega

private theorem sumRange_mul_left (n c : Nat) (f : Nat -> Nat) :
    c * sumRange n f = sumRange n (fun k => c * f k) := by
  induction n with | zero => simp [sumRange] | succ k ih => simp only [sumRange, Nat.mul_add, ih]

private theorem sumRange_succ_front (n : Nat) (f : Nat -> Nat) :
    sumRange (n + 1) f = f 0 + sumRange n (fun k => f (k + 1)) := by
  induction n with | zero => simp [sumRange] | succ k ih => simp only [sumRange] at ih ⊢; omega

private theorem sumRange_dvd (n r : Nat) (f : Nat -> Nat) (hf : ∀ k, k < n -> r ∣ f k) :
    r ∣ sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange]; exact Nat.dvd_add (ih fun m hm => hf m (by omega)) (hf k (by omega))

private theorem pascalChoose_zero (n : Nat) : pascalChoose n 0 = 1 := by
  cases n <;> rfl

private theorem sumRange_congr (n : Nat) (f g : Nat -> Nat)
    (h : ∀ k, k < n -> f k = g k) : sumRange n f = sumRange n g := by
  induction n with | zero => rfl | succ k ih => simp only [sumRange]; rw [ih (fun m hm => h m (by omega)), h k (by omega)]

private theorem add_pow_eq_sumRange (x y n : Nat) :
    (x + y) ^ n = sumRange (n + 1) (fun k => pascalChoose n k * x ^ k * y ^ (n - k)) := by
  induction n with
  | zero => simp [sumRange, pascalChoose]
  | succ n' ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add]
    have hsplit1 :
        sumRange (n' + 1) (fun k => pascalChoose n' k * x ^ k * y ^ (n' - k)) * x =
          sumRange n' (fun k => pascalChoose n' k * x ^ (k + 1) * y ^ (n' - k)) + x ^ (n' + 1) := by
      simp only [sumRange, Nat.add_mul]
      have htop : pascalChoose n' n' * x ^ n' * y ^ (n' - n') * x = x ^ (n' + 1) := by
        rw [pascalChoose_self, Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.mul_one, ← Nat.pow_succ]
      have hbody :
          sumRange n' (fun k => pascalChoose n' k * x ^ k * y ^ (n' - k)) * x =
            sumRange n' (fun k => pascalChoose n' k * x ^ (k + 1) * y ^ (n' - k)) := by
        rw [Nat.mul_comm, sumRange_mul_left]; apply sumRange_congr; intro k _
        rw [Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rw [htop, hbody]
    have hsplit2 :
        sumRange (n' + 1) (fun k => pascalChoose n' k * x ^ k * y ^ (n' - k)) * y =
          y ^ (n' + 1) + sumRange n' (fun k => pascalChoose n' (k + 1) * x ^ (k + 1) * y ^ (n' - k)) := by
      rw [Nat.mul_comm, sumRange_succ_front, Nat.mul_add, sumRange_mul_left]
      have hbot : y * (pascalChoose n' 0 * x ^ 0 * y ^ (n' - 0)) = y ^ (n' + 1) := by
        rw [pascalChoose_zero, Nat.pow_zero, Nat.sub_zero, Nat.pow_succ]
        simp only [Nat.mul_one, Nat.mul_comm]
      have hbody :
          sumRange n' (fun k => y * (pascalChoose n' (k + 1) * x ^ (k + 1) * y ^ (n' - (k + 1)))) =
            sumRange n' (fun k => pascalChoose n' (k + 1) * x ^ (k + 1) * y ^ (n' - k)) := by
        apply sumRange_congr; intro k _
        have hnk : n' - k = (n' - (k + 1)) + 1 := by omega
        calc y * (pascalChoose n' (k + 1) * x ^ (k + 1) * y ^ (n' - (k + 1)))
            = pascalChoose n' (k + 1) * x ^ (k + 1) * (y ^ (n' - (k + 1)) * y) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = pascalChoose n' (k + 1) * x ^ (k + 1) * y ^ (n' - k) := by
              have hy : y ^ (n' - k) = y ^ (n' - (k + 1)) * y := by
                conv => lhs; rw [hnk, Nat.pow_succ]
              rw [hy]
      rw [hbot, hbody]
    rw [hsplit1, hsplit2]
    have hsum_mid :
        sumRange n' (fun k => pascalChoose n' k * x ^ (k + 1) * y ^ (n' - k)) +
          sumRange n' (fun k => pascalChoose n' (k + 1) * x ^ (k + 1) * y ^ (n' - k)) =
          sumRange n' (fun k => pascalChoose (n' + 1) (k + 1) * x ^ (k + 1) * y ^ (n' + 1 - (k + 1))) := by
      rw [← sumRange_add]; apply sumRange_congr; intro k _
      have hsub : n' + 1 - (k + 1) = n' - k := by omega
      rw [hsub]; simp only [pascalChoose, Nat.add_mul]
    have hrhs_top :
        pascalChoose (n' + 1) (n' + 1) * x ^ (n' + 1) * y ^ (n' + 1 - (n' + 1)) = x ^ (n' + 1) := by
      rw [pascalChoose_self, Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    have hrhs_bot :
        pascalChoose (n' + 1) 0 * x ^ 0 * y ^ (n' + 1 - 0) = y ^ (n' + 1) := by
      rw [pascalChoose_zero, Nat.pow_zero, Nat.sub_zero]; simp only [Nat.one_mul]
    rw [sumRange, sumRange_succ_front, hrhs_top, hrhs_bot, ← hsum_mid]; omega

private theorem pow_prime_mod (r a : Nat) (hr : IsPrime r) : a ^ r % r = a % r := by
  have hr2 : 2 <= r := hr.1
  induction a with
  | zero => rw [Nat.zero_pow (by omega)]
  | succ a' ih =>
    have hexp := add_pow_eq_sumRange a' 1 r
    have hfront :
        sumRange (r + 1) (fun k => pascalChoose r k * a' ^ k * 1 ^ (r - k)) =
          1 + sumRange r (fun k => pascalChoose r (k + 1) * a' ^ (k + 1)) := by
      rw [sumRange_succ_front]
      have h0 : pascalChoose r 0 * a' ^ 0 * 1 ^ (r - 0) = 1 := by
        rw [pascalChoose_zero, Nat.pow_zero, Nat.one_pow]
      rw [h0]; congr 1; apply sumRange_congr; intro k _; rw [Nat.one_pow, Nat.mul_one]
    have hsplit_top :
        sumRange r (fun k => pascalChoose r (k + 1) * a' ^ (k + 1)) =
          sumRange (r - 1) (fun k => pascalChoose r (k + 1) * a' ^ (k + 1)) + a' ^ r := by
      have hr1 : r = (r - 1) + 1 := by omega
      conv => lhs; arg 1; rw [hr1]
      rw [sumRange]
      have hlast : pascalChoose r ((r - 1) + 1) * a' ^ ((r - 1) + 1) = a' ^ r := by
        have hrr : (r - 1) + 1 = r := by omega
        rw [hrr, pascalChoose_self, Nat.one_mul]
      rw [hlast]
    have hdvd_mid :
        r ∣ sumRange (r - 1) (fun k => pascalChoose r (k + 1) * a' ^ (k + 1)) := by
      apply sumRange_dvd; intro k hk
      exact Nat.dvd_trans (prime_dvd_pascalChoose r (k + 1) hr (by omega) (by omega)) (Nat.dvd_mul_right _ _)
    rcases hdvd_mid with ⟨q, hq⟩
    rw [hexp, hfront, hsplit_top, hq]
    have hmod_sum : (1 + (r * q + a' ^ r)) % r = (a' ^ r + 1) % r := by
      have : 1 + (r * q + a' ^ r) = (a' ^ r + 1) + r * q := by omega
      rw [this, Nat.add_mul_mod_self_left]
    rw [hmod_sum, Nat.add_mod (a' ^ r) 1 r, ih, ← Nat.add_mod a' 1 r]

theorem fermat_little_theorem {r a : Nat} (hr : IsPrime r) (hndvd : ¬ (r ∣ a)) :
    a ^ (r - 1) % r = 1 := by
  have hr2 : 2 <= r := hr.1
  have ha_pos : 0 < a := by
    by_cases h0 : a = 0
    · subst h0; exact False.elim (hndvd (Nat.dvd_zero r))
    · omega
  have hmod := pow_prime_mod r a hr
  have har : a ^ r = a * a ^ (r - 1) := by
    have hr1 : r = (r - 1) + 1 := by omega
    conv => lhs; rw [hr1, Nat.pow_succ, Nat.mul_comm]
  have hp_pos : 0 < a ^ (r - 1) := Nat.pow_pos ha_pos
  have hdvd : r ∣ a * a ^ (r - 1) - a := by
    rw [← har]
    have hle : a <= a ^ r := by rw [har]; exact Nat.le_mul_of_pos_right a hp_pos
    have hsub_mod : (a ^ r - a) % r = 0 := by
      have h1 : a ^ r = r * (a ^ r / r) + a ^ r % r := by have := Nat.mod_add_div (a ^ r) r; omega
      have h2 : a = r * (a / r) + a % r := by have := Nat.mod_add_div a r; omega
      have hdiv : a / r <= a ^ r / r := Nat.div_le_div_right hle
      have hsub : a ^ r - a = r * (a ^ r / r - a / r) := by
        have := (Nat.mul_sub_left_distrib r (a ^ r / r) (a / r)).symm; omega
      rw [hsub, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hsub_mod
  have hfac : a * a ^ (r - 1) - a = a * (a ^ (r - 1) - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hfac] at hdvd
  rcases isPrime_dvd_mul hr hdvd with ha | ⟨q, hq⟩
  · exact False.elim (hndvd ha)
  · have heq : a ^ (r - 1) = r * q + 1 := by omega
    rw [heq, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)

end Erdos699R07
