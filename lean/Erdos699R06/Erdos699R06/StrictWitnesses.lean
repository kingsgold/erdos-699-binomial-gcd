/-
  Erdos699R06/StrictWitnesses.lean
  Pure Lean 4 (Init-only, zero Mathlib, kernel-checked) certification of strict
  conjecture exceptions n = 2^k (i = 2) for k in {41, 67, 101}:
  - Fuel-based Kummer carry counter and modular exponentiation
  - Formal proof of Fermat's Little Theorem and two-prime Pocklington test
  - Multi-level kernel-checked Pocklington prime certificates for:
    * k = 41:  13367, 164511353
    * k = 67:  193707721, 761838257287
    * k = 101: 7432339208719, 341117531003194129 (via 44029, 195241, 295985357)
  - Pure kernel `decide` verification of Kummer carry counts establishing
    v_p1 >= 0 (no carry), v_p2 >= 0 (no carry), v_2(C(n, 2)) = k - 1, v_2(C(n, j)) = k
-/

import Erdos699R06.WheelBound
import Erdos699R06.I8Exclusions

namespace Erdos699R06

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

/-! ### Factorial, Pascal Identity, Fermat's Little Theorem & Two-Prime Pocklington -/

private def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem isPrime_dvd_fact_iff {p n : Nat} (hp : IsPrime p) :
    p ∣ fact n <-> p <= n := by
  induction n with
  | zero =>
    constructor
    · intro hd
      have hle : p <= 1 := Nat.le_of_dvd (by omega) hd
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
      · have hle := ih.mp hfk
        omega
    · intro hle
      by_cases heq : p = k + 1
      · subst heq; exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_trans (ih.mpr (by omega)) (Nat.dvd_mul_left _ _)

private def pascalChoose : Nat -> Nat -> Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => pascalChoose n k + pascalChoose n (k + 1)

private theorem pascalChoose_self (n : Nat) : pascalChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hgt : ∀ m r, m < r -> pascalChoose m r = 0 := by
      intro m
      induction m with
      | zero =>
        intro r hr
        match r with
        | 0 => omega
        | _ + 1 => rfl
      | succ m' ihm =>
        intro r hr
        match r with
        | 0 => omega
        | r' + 1 =>
          simp only [pascalChoose]
          rw [ihm r' (by omega), ihm (r' + 1) (by omega)]
    simp only [pascalChoose]
    rw [ih, hgt k (k + 1) (by omega)]

private theorem pascalChoose_mul_fact :
    ∀ n k, k <= n -> pascalChoose n k * (fact k * fact (n - k)) = fact n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    decide
  | succ n' ih =>
    intro k hk
    match k with
    | 0 =>
      simp only [pascalChoose, fact, Nat.sub_zero, Nat.one_mul]
    | k' + 1 =>
      by_cases heq : k' + 1 = n' + 1
      · rw [heq, pascalChoose_self]
        simp [fact]
      · have hk'le : k' <= n' := by omega
        have hk1le : k' + 1 <= n' := by omega
        have ih1 := ih k' hk'le
        have ih2 := ih (k' + 1) hk1le
        have hsub : n' + 1 - (k' + 1) = n' - k' := by omega
        have hnk : n' - k' = (n' - (k' + 1)) + 1 := by omega
        have hf1 : fact (k' + 1) = (k' + 1) * fact k' := rfl
        have hf3 : fact (n' - k') = (n' - k') * fact (n' - (k' + 1)) := by
          rw [hnk]; rfl
        simp only [pascalChoose]
        rw [hsub]
        have term1 :
            pascalChoose n' k' * (fact (k' + 1) * fact (n' - k')) =
              (k' + 1) * fact n' := by
          calc pascalChoose n' k' * (fact (k' + 1) * fact (n' - k'))
              = (k' + 1) * (pascalChoose n' k' * (fact k' * fact (n' - k'))) := by
                rw [hf1]; grind
            _ = (k' + 1) * fact n' := by rw [ih1]
        have term2 :
            pascalChoose n' (k' + 1) * (fact (k' + 1) * fact (n' - k')) =
              (n' - k') * fact n' := by
          calc pascalChoose n' (k' + 1) * (fact (k' + 1) * fact (n' - k'))
              = (n' - k') * (pascalChoose n' (k' + 1) * (fact (k' + 1) * fact (n' - (k' + 1)))) := by
                rw [hf3]; grind
            _ = (n' - k') * fact n' := by rw [ih2]
        calc (pascalChoose n' k' + pascalChoose n' (k' + 1)) * (fact (k' + 1) * fact (n' - k'))
            = pascalChoose n' k' * (fact (k' + 1) * fact (n' - k')) +
              pascalChoose n' (k' + 1) * (fact (k' + 1) * fact (n' - k')) := Nat.add_mul _ _ _
          _ = (k' + 1) * fact n' + (n' - k') * fact n' := by rw [term1, term2]
          _ = ((k' + 1) + (n' - k')) * fact n' := (Nat.add_mul _ _ _).symm
          _ = (n' + 1) * fact n' := by
            have : (k' + 1) + (n' - k') = n' + 1 := by omega
            rw [this]
          _ = fact (n' + 1) := rfl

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
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_mul_left (n c : Nat) (f : Nat -> Nat) :
    c * sumRange n f = sumRange n (fun k => c * f k) := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, Nat.mul_add, ih]

private theorem sumRange_succ_front (n : Nat) (f : Nat -> Nat) :
    sumRange (n + 1) f = f 0 + sumRange n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange] at ih ⊢
    omega

private theorem sumRange_dvd (n r : Nat) (f : Nat -> Nat) (hf : ∀ k, k < n -> r ∣ f k) :
    r ∣ sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    exact Nat.dvd_add (ih fun m hm => hf m (by omega)) (hf k (by omega))

private theorem pascalChoose_zero (n : Nat) : pascalChoose n 0 = 1 := by
  cases n <;> rfl

private theorem sumRange_congr (n : Nat) (f g : Nat -> Nat)
    (h : ∀ k, k < n -> f k = g k) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun m hm => h m (by omega)), h k (by omega)]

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
        rw [Nat.mul_comm, sumRange_mul_left]
        apply sumRange_congr
        intro k _
        rw [Nat.pow_succ]
        grind
      rw [htop, hbody]
    have hsplit2 :
        sumRange (n' + 1) (fun k => pascalChoose n' k * x ^ k * y ^ (n' - k)) * y =
          y ^ (n' + 1) + sumRange n' (fun k => pascalChoose n' (k + 1) * x ^ (k + 1) * y ^ (n' - k)) := by
      rw [Nat.mul_comm, sumRange_succ_front, Nat.mul_add, sumRange_mul_left]
      have hbot : y * (pascalChoose n' 0 * x ^ 0 * y ^ (n' - 0)) = y ^ (n' + 1) := by
        rw [pascalChoose_zero, Nat.pow_zero, Nat.sub_zero, Nat.pow_succ]
        grind
      have hbody :
          sumRange n' (fun k => y * (pascalChoose n' (k + 1) * x ^ (k + 1) * y ^ (n' - (k + 1)))) =
            sumRange n' (fun k => pascalChoose n' (k + 1) * x ^ (k + 1) * y ^ (n' - k)) := by
        apply sumRange_congr
        intro k _
        have hnk : n' - k = (n' - (k + 1)) + 1 := by omega
        rw [hnk, Nat.pow_succ]
        grind
      rw [hbot, hbody]
    rw [hsplit1, hsplit2]
    have hsum_mid :
        sumRange n' (fun k => pascalChoose n' k * x ^ (k + 1) * y ^ (n' - k)) +
          sumRange n' (fun k => pascalChoose n' (k + 1) * x ^ (k + 1) * y ^ (n' - k)) =
          sumRange n' (fun k => pascalChoose (n' + 1) (k + 1) * x ^ (k + 1) * y ^ (n' + 1 - (k + 1))) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro k _
      have hsub : n' + 1 - (k + 1) = n' - k := by omega
      rw [hsub]
      simp only [pascalChoose]
      grind
    have hrhs_top :
        pascalChoose (n' + 1) (n' + 1) * x ^ (n' + 1) * y ^ (n' + 1 - (n' + 1)) = x ^ (n' + 1) := by
      rw [pascalChoose_self, Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    have hrhs_bot :
        pascalChoose (n' + 1) 0 * x ^ 0 * y ^ (n' + 1 - 0) = y ^ (n' + 1) := by
      rw [pascalChoose_zero, Nat.pow_zero, Nat.sub_zero]
      grind
    rw [sumRange, sumRange_succ_front]
    rw [hrhs_top, hrhs_bot]
    rw [← hsum_mid]
    omega

private theorem pow_pos_of_pos {a : Nat} (ha : 0 < a) (k : Nat) : 0 < a ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih ha

private theorem pow_prime_mod (r a : Nat) (hr : IsPrime r) : a ^ r % r = a % r := by
  have hr2 : 2 <= r := hr.1
  induction a with
  | zero =>
    have : 0 ^ r = 0 := Nat.zero_pow (by omega)
    rw [this]
  | succ a' ih =>
    have hexp := add_pow_eq_sumRange a' 1 r
    have hfront :
        sumRange (r + 1) (fun k => pascalChoose r k * a' ^ k * 1 ^ (r - k)) =
          1 + sumRange r (fun k => pascalChoose r (k + 1) * a' ^ (k + 1)) := by
      rw [sumRange_succ_front]
      have h0 : pascalChoose r 0 * a' ^ 0 * 1 ^ (r - 0) = 1 := by
        rw [pascalChoose_zero, Nat.pow_zero, Nat.one_pow]
      rw [h0]
      congr 1
      apply sumRange_congr
      intro k _
      rw [Nat.one_pow, Nat.mul_one]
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
      apply sumRange_dvd
      intro k hk
      exact Nat.dvd_trans (prime_dvd_pascalChoose r (k + 1) hr (by omega) (by omega)) (Nat.dvd_mul_right _ _)
    rcases hdvd_mid with ⟨q, hq⟩
    rw [hexp, hfront, hsplit_top, hq]
    have hmod_sum : (1 + (r * q + a' ^ r)) % r = (a' ^ r + 1) % r := by
      have : 1 + (r * q + a' ^ r) = (a' ^ r + 1) + r * q := by omega
      rw [this, Nat.add_mul_mod_self_left]
    rw [hmod_sum]
    have hmod_step : (a' ^ r + 1) % r = (a' ^ r % r + 1 % r) % r := Nat.add_mod _ _ _
    have hmod_rhs : (a' + 1) % r = (a' % r + 1 % r) % r := Nat.add_mod _ _ _
    rw [hmod_step, ih, ← hmod_rhs]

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
  have hp_pos : 0 < a ^ (r - 1) := pow_pos_of_pos ha_pos (r - 1)
  have hdvd : r ∣ a * a ^ (r - 1) - a := by
    rw [← har]
    have hle : a <= a ^ r := by
      rw [har]
      exact Nat.le_mul_of_pos_right a hp_pos
    have hsub_mod : (a ^ r - a) % r = 0 := by
      have h1 : a ^ r = r * (a ^ r / r) + a ^ r % r := by
        have := Nat.mod_add_div (a ^ r) r
        omega
      have h2 : a = r * (a / r) + a % r := by
        have := Nat.mod_add_div a r
        omega
      have hdiv : a / r <= a ^ r / r := Nat.div_le_div_right hle
      have hsub : a ^ r - a = r * (a ^ r / r - a / r) := by
        have hmul_sub : r * (a ^ r / r) - r * (a / r) = r * (a ^ r / r - a / r) :=
          (Nat.mul_sub_left_distrib r _ _).symm
        omega
      rw [hsub, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hsub_mod
  have hfac : a * a ^ (r - 1) - a = a * (a ^ (r - 1) - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hfac] at hdvd
  rcases isPrime_dvd_mul hr hdvd with ha | hpow
  · exact False.elim (hndvd ha)
  · rcases hpow with ⟨q, hq⟩
    have hge : 1 <= a ^ (r - 1) := hp_pos
    have heq : a ^ (r - 1) = r * q + 1 := by omega
    rw [heq, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)

private theorem modPowLoop_eq (fuel b e m acc : Nat) (hm : 1 < m) (hacc : acc < m) (he : e < 2 ^ fuel) :
    modPowLoop fuel b e m acc = (acc * b ^ e) % m := by
  induction fuel generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by simp at he; exact he
    subst he0
    simp [modPowLoop]
    exact (Nat.mod_eq_of_lt hacc).symm
  | succ f ih =>
    unfold modPowLoop
    by_cases he0 : e = 0
    · simp [he0]
      exact (Nat.mod_eq_of_lt hacc).symm
    · have hne : (e == 0) = false := by
        cases h : (e == 0)
        · rfl
        · exfalso; exact he0 (Nat.eq_of_beq_eq_true h)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have he_half : e / 2 < 2 ^ f := by
        have h2 : 2 ^ (f + 1) = 2 ^ f * 2 := Nat.pow_succ 2 f
        omega
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      have hacc' : acc' < m := by
        dsimp [acc']
        split
        · exact Nat.mod_lt _ (by omega)
        · exact hacc
      have hih := ih ((b * b) % m) (e / 2) acc' hacc' he_half
      rw [hih]
      have hpow_split : b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
        have he_split : e = e % 2 + 2 * (e / 2) := (Nat.mod_add_div e 2).symm
        conv => lhs; rw [he_split, Nat.pow_add, Nat.pow_mul]
        have : b ^ 2 = b * b := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        rw [this]
      rw [hpow_split]
      have hbase : ((b * b) % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m := by
        clear hih hpow_split
        induction (e / 2) with
        | zero => simp
        | succ k ihk =>
          rw [Nat.pow_succ, Nat.pow_succ]
          rw [Nat.mul_mod, ihk, Nat.mod_mod, ← Nat.mul_mod]
      by_cases hodd : e % 2 = 1
      · have hcond : (e % 2 == 1) = true := by simp [hodd]
        have hacc_eq : acc' = (acc * b) % m := by simp [acc', hcond]
        rw [hacc_eq, hodd, Nat.pow_one]
        rw [Nat.mul_mod ((acc * b) % m), Nat.mod_mod, hbase, ← Nat.mul_mod]
        rw [Nat.mul_mod acc (b * (b * b) ^ (e / 2))]
        have hassoc : acc * b * (b * b) ^ (e / 2) = acc * (b * (b * b) ^ (e / 2)) := by
          rw [Nat.mul_assoc]
        rw [hassoc, ← Nat.mul_mod]
      · have heven : e % 2 = 0 := by omega
        have hcond : (e % 2 == 1) = false := by simp [heven]
        have hacc_eq : acc' = acc := by simp [acc', hcond]
        rw [hacc_eq, heven, Nat.pow_zero, Nat.one_mul]
        rw [Nat.mul_mod acc, hbase, ← Nat.mul_mod]

private theorem modPowWithFuel_eq (fuel b e m : Nat) (hm : 1 < m) (he : e < 2 ^ fuel) :
    modPowWithFuel fuel b e m = b ^ e % m := by
  unfold modPowWithFuel
  have hm_not : ¬ (m <= 1) := by omega
  simp only [hm_not, ↓reduceIte]
  rw [modPowLoop_eq fuel (b % m) e m 1 hm (by omega) he, Nat.one_mul]
  clear he
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    rw [Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

private def findOrderLoop (fuel a r d : Nat) : Nat :=
  match fuel with
  | 0 => d
  | fuel' + 1 =>
    if a ^ d % r == 1 then d
    else findOrderLoop fuel' a r (d + 1)

private theorem findOrderLoop_spec (fuel a r d : Nat) (_hr : 2 <= r)
    (hprev : ∀ k, 1 <= k -> k < d -> a ^ k % r ≠ 1)
    (hex : ∃ k, d <= k /\ k < d + fuel /\ a ^ k % r = 1) :
    let ord := findOrderLoop fuel a r d
    d <= ord /\ ord < d + fuel /\ a ^ ord % r = 1 /\ ∀ k, 1 <= k -> k < ord -> a ^ k % r ≠ 1 := by
  induction fuel generalizing d with
  | zero =>
    rcases hex with ⟨k, h1, h2, _⟩
    omega
  | succ f ih =>
    unfold findOrderLoop
    by_cases hhit : a ^ d % r = 1
    · have hb : (a ^ d % r == 1) = true := by simp [hhit]
      simp only [hb, ↓reduceIte]
      exact ⟨Nat.le_refl d, by omega, hhit, hprev⟩
    · have hb : (a ^ d % r == 1) = false := by
        cases h : (a ^ d % r == 1)
        · rfl
        · exfalso; exact hhit (Nat.eq_of_beq_eq_true h)
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hprev' : ∀ k, 1 <= k -> k < d + 1 -> a ^ k % r ≠ 1 := by
        intro k hk1 hkd
        by_cases hlt : k < d
        · exact hprev k hk1 hlt
        · have heq : k = d := by omega
          subst heq; exact hhit
      have hex' : ∃ k, d + 1 <= k /\ k < (d + 1) + f /\ a ^ k % r = 1 := by
        rcases hex with ⟨k, hk1, hk2, hk3⟩
        by_cases hkd : k = d
        · subst hkd; exact False.elim (hhit hk3)
        · exact ⟨k, by omega, by omega, hk3⟩
      have hres := ih (d + 1) hprev' hex'
      exact ⟨by omega, by omega, hres.2.2.1, hres.2.2.2⟩

private theorem pow_mod_mul_eq_one (a d q r : Nat) (hr : 1 < r) (hd : a ^ d % r = 1) :
    (a ^ d) ^ q % r = 1 := by
  induction q with
  | zero => simp; exact Nat.mod_eq_of_lt hr
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hd]
    simp; exact Nat.mod_eq_of_lt hr

private theorem order_dvd_of_pow_mod (a d m r : Nat) (hr : 1 < r) (hd1 : 1 <= d)
    (hpow : a ^ d % r = 1) (hmin : ∀ k, 1 <= k -> k < d -> a ^ k % r ≠ 1)
    (hm : a ^ m % r = 1) :
    d ∣ m := by
  have hsplit : m = m % d + d * (m / d) := (Nat.mod_add_div m d).symm
  have hmod_rem : a ^ (m % d) % r = 1 := by
    have heq : a ^ m % r = ((a ^ (m % d) % r) * ((a ^ d) ^ (m / d) % r)) % r := by
      conv => lhs; rw [hsplit, Nat.pow_add, Nat.pow_mul, Nat.mul_mod]
    rw [hm, pow_mod_mul_eq_one a d (m / d) r hr hpow, Nat.mul_one, Nat.mod_mod] at heq
    exact heq.symm
  have hlt : m % d < d := Nat.mod_lt m hd1
  by_cases h0 : m % d = 0
  · exact Nat.dvd_of_mod_eq_zero h0
  · exact False.elim (hmin (m % d) (by omega) hlt hmod_rem)

/-- Two-prime Pocklington primality test proved in pure Lean 4 `Init`. -/
theorem pocklington_two_primes (n fuel a q1 q2 : Nat)
    (hn : 2 <= n)
    (hfuel : n - 1 < 2 ^ fuel)
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hneq : q1 ≠ q2)
    (hF : n < (q1 * q2) * (q1 * q2))
    (hd1 : q1 ∣ n - 1) (hd2 : q2 ∣ n - 1)
    (hpow : modPowWithFuel fuel a (n - 1) n = 1)
    (hg1 : gcd (modPowWithFuel fuel a ((n - 1) / q1) n - 1) n = 1)
    (hg2 : gcd (modPowWithFuel fuel a ((n - 1) / q2) n - 1) n = 1) :
    IsPrime n := by
  by_cases hp : IsPrime n
  · exact hp
  · exfalso
    rcases exists_prime_factor_le_sqrt n hn hp with ⟨r, hrp, hrn, hrr⟩
    have hr2 : 2 <= r := hrp.1
    have hn_gt1 : 1 < n := by omega
    have hr_gt1 : 1 < r := by omega
    have hpow_eq : a ^ (n - 1) % n = 1 := by
      rw [← modPowWithFuel_eq fuel a (n - 1) n hn_gt1 hfuel]
      exact hpow
    have hpow_r : a ^ (n - 1) % r = 1 := by
      rcases hrn with ⟨t, ht⟩
      have heq : a ^ (n - 1) = r * ((a ^ (n - 1) / n) * t) + 1 := by
        have hdiv := Nat.mod_add_div (a ^ (n - 1)) n
        rw [hpow_eq, ht] at hdiv
        grind
      rw [heq, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hr_gt1
    have hndvd_a : ¬ (r ∣ a) := by
      intro hdva
      have h1 : a ^ (n - 1) = a * a ^ (n - 2) := by
        have hq1_2 : 2 <= q1 := hq1.1
        have hnm1_pos : 0 < n - 1 := by
          by_cases hn2 : n = 2
          · subst hn2; simp at hd1; omega
          · omega
        have hle_nm1 : q1 <= n - 1 := Nat.le_of_dvd hnm1_pos hd1
        have h2 : n - 1 = (n - 2) + 1 := by omega
        rw [h2, Nat.pow_succ, Nat.mul_comm]
      have hdr : r ∣ a ^ (n - 1) := by
        rw [h1]; exact Nat.dvd_trans hdva (Nat.dvd_mul_right _ _)
      have hm0 := Nat.mod_eq_zero_of_dvd hdr
      omega
    have hflt : a ^ (r - 1) % r = 1 := fermat_little_theorem hrp hndvd_a
    have hord_ex : ∃ k, 1 <= k /\ k < 1 + r /\ a ^ k % r = 1 :=
      ⟨r - 1, by omega, by omega, hflt⟩
    have hord_spec := findOrderLoop_spec r a r 1 hr2 (fun k hk1 hk2 => by omega) hord_ex
    let d := findOrderLoop r a r 1
    have hd_ge1 : 1 <= d := hord_spec.1
    have hd_lt : d < 1 + r := hord_spec.2.1
    have hd_pow : a ^ d % r = 1 := hord_spec.2.2.1
    have hd_min : ∀ k, 1 <= k -> k < d -> a ^ k % r ≠ 1 := hord_spec.2.2.2
    have hd_dvd_nm1 : d ∣ n - 1 := order_dvd_of_pow_mod a d (n - 1) r hr_gt1 hd_ge1 hd_pow hd_min hpow_r
    have hd_dvd_rm1 : d ∣ r - 1 := order_dvd_of_pow_mod a d (r - 1) r hr_gt1 hd_ge1 hd_pow hd_min hflt
    have hq_dvd_d : ∀ q, IsPrime q -> q ∣ n - 1 ->
        gcd (modPowWithFuel fuel a ((n - 1) / q) n - 1) n = 1 -> q ∣ d := by
      intro q hqp hqd hqg
      have hq2' : 2 <= q := hqp.1
      have he_lt : (n - 1) / q < 2 ^ fuel :=
        Nat.lt_of_le_of_lt (Nat.div_le_self (n - 1) q) hfuel
      have hv_eq : modPowWithFuel fuel a ((n - 1) / q) n = a ^ ((n - 1) / q) % n :=
        modPowWithFuel_eq fuel a ((n - 1) / q) n hn_gt1 he_lt
      let v := a ^ ((n - 1) / q) % n
      have hqg_v : gcd (v - 1) n = 1 := by
        dsimp [v]
        rw [← hv_eq]
        exact hqg
      have hv_pos : 1 <= v := by
        by_cases hv0 : v = 0
        · rw [hv0] at hqg_v
          simp [gcd] at hqg_v
          omega
        · omega
      have hndvd_q : ¬ (d ∣ (n - 1) / q) := by
        intro hd_div
        rcases hd_div with ⟨m, hm⟩
        have hpow_q_r : a ^ ((n - 1) / q) % r = 1 := by
          rw [hm, Nat.pow_mul]
          exact pow_mod_mul_eq_one a d m r hr_gt1 hd_pow
        have hr_dvd_v1 : r ∣ v - 1 := by
          have hv_mod_r : v % r = 1 := by
            rcases hrn with ⟨t, ht⟩
            have hdiv := Nat.mod_add_div (a ^ ((n - 1) / q)) n
            rw [ht] at hdiv
            have hsum : v + r * ((a ^ ((n - 1) / q) / n) * t) = a ^ ((n - 1) / q) := by
              dsimp [v]
              grind
            rw [← hsum, Nat.add_mul_mod_self_left] at hpow_q_r
            exact hpow_q_r
          have hv_split : v = r * (v / r) + 1 := by
            have hdiv := Nat.mod_add_div v r
            rw [hv_mod_r] at hdiv
            grind
          refine ⟨v / r, ?_⟩
          omega
        have hr_dvd_g : r ∣ gcd (v - 1) n := Nat.dvd_gcd hr_dvd_v1 hrn
        rw [hqg_v] at hr_dvd_g
        have := Nat.le_of_dvd (by omega) hr_dvd_g
        omega
      rcases hd_dvd_nm1 with ⟨u, hu⟩
      rcases hqd with ⟨w, hw⟩
      have hw_eq : (n - 1) / q = w := by
        rw [hw, Nat.mul_div_cancel_left w (by omega)]
      have hprod : d * u = q * w := by omega
      have hq_dvd_du : q ∣ d * u := ⟨w, hprod⟩
      rcases isPrime_dvd_mul hqp hq_dvd_du with hqdvd | hqu
      · exact hqdvd
      · exfalso
        rcases hqu with ⟨z, hz⟩
        have hdz : d * z = w := by
          have : q * (d * z) = q * w := by
            calc q * (d * z) = d * (q * z) := by grind
              _ = d * u := by rw [← hz]
              _ = q * w := hprod
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
        rw [hw_eq] at hndvd_q
        exact hndvd_q ⟨z, hdz.symm⟩
    have hq1_d : q1 ∣ d := hq_dvd_d q1 hq1 hd1 hg1
    have hq2_d : q2 ∣ d := hq_dvd_d q2 hq2 hd2 hg2
    have hcop_q : Nat.Coprime q1 q2 := by
      have hg : Nat.gcd q1 q2 ∣ q1 := Nat.gcd_dvd_left q1 q2
      rcases hq1.2 (Nat.gcd q1 q2) hg with h1 | hq1eq
      · exact h1
      · exfalso
        have hg2' : Nat.gcd q1 q2 ∣ q2 := Nat.gcd_dvd_right q1 q2
        rw [hq1eq] at hg2'
        rcases hq2.2 q1 hg2' with h1 | hq12
        · have := hq1.1; omega
        · exact hneq hq12
    have hq12_d : q1 * q2 ∣ d := by
      rcases hq1_d with ⟨s, hs⟩
      rw [hs] at hq2_d
      have hq2_s : q2 ∣ s := hcop_q.symm.dvd_of_dvd_mul_left hq2_d
      rcases hq2_s with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [hs, ht]
      grind
    have hq12_le_d : q1 * q2 <= d := Nat.le_of_dvd hd_ge1 hq12_d
    have hd_le_rm1 : d <= r - 1 := Nat.le_of_dvd (by omega) hd_dvd_rm1
    have hq12_lt_r : q1 * q2 < r := by omega
    have hsq_lt : (q1 * q2) * (q1 * q2) < r * r :=
      Nat.mul_lt_mul_of_lt_of_lt hq12_lt_r hq12_lt_r
    omega

/-! ### Multi-Level Pocklington Prime Certificates & Strict Witness Checks (k = 41, 67, 101) -/

private theorem leaf_primes_chk :
    isPrimeNat 2 = true /\ isPrimeNat 67 = true /\ isPrimeNat 101 = true /\
    isPrimeNat 163 = true /\ isPrimeNat 1223 = true /\ isPrimeNat 1627 = true /\
    isPrimeNat 2551 = true /\ isPrimeNat 2677 = true /\ isPrimeNat 8501 = true /\
    isPrimeNat 8539 = true := by
  decide

private theorem q44029_witness :
    let n := 44029
    2 <= n /\ n - 1 < 2 ^ 20 /\ 1223 ≠ 2 /\
    n < (1223 * 2) * (1223 * 2) /\
    1223 ∣ n - 1 /\ 2 ∣ n - 1 /\
    modPowWithFuel 20 2 (n - 1) n = 1 /\
    gcd (modPowWithFuel 20 2 ((n - 1) / 1223) n - 1) n = 1 /\
    gcd (modPowWithFuel 20 2 ((n - 1) / 2) n - 1) n = 1 := by
  decide

private theorem q195241_witness :
    let n := 195241
    2 <= n /\ n - 1 < 2 ^ 20 /\ 1627 ≠ 2 /\
    n < (1627 * 2) * (1627 * 2) /\
    1627 ∣ n - 1 /\ 2 ∣ n - 1 /\
    modPowWithFuel 20 11 (n - 1) n = 1 /\
    gcd (modPowWithFuel 20 11 ((n - 1) / 1627) n - 1) n = 1 /\
    gcd (modPowWithFuel 20 11 ((n - 1) / 2) n - 1) n = 1 := by
  decide

private theorem k101_q295_witness :
    let n := 295985357
    2 <= n /\ n - 1 < 2 ^ 32 /\ 195241 ≠ 2 /\
    n < (195241 * 2) * (195241 * 2) /\
    195241 ∣ n - 1 /\ 2 ∣ n - 1 /\
    modPowWithFuel 32 2 (n - 1) n = 1 /\
    gcd (modPowWithFuel 32 2 ((n - 1) / 195241) n - 1) n = 1 /\
    gcd (modPowWithFuel 32 2 ((n - 1) / 2) n - 1) n = 1 := by
  decide

private theorem k41_p1_witness :
    let n := 13367
    2 <= n /\ n - 1 < 2 ^ 20 /\ 163 ≠ 2 /\
    n < (163 * 2) * (163 * 2) /\
    163 ∣ n - 1 /\ 2 ∣ n - 1 /\
    modPowWithFuel 20 5 (n - 1) n = 1 /\
    gcd (modPowWithFuel 20 5 ((n - 1) / 163) n - 1) n = 1 /\
    gcd (modPowWithFuel 20 5 ((n - 1) / 2) n - 1) n = 1 := by
  decide

private theorem k41_p2_witness :
    let n := 164511353
    2 <= n /\ n - 1 < 2 ^ 32 /\ 8501 ≠ 2 /\
    n < (8501 * 2) * (8501 * 2) /\
    8501 ∣ n - 1 /\ 2 ∣ n - 1 /\
    modPowWithFuel 32 3 (n - 1) n = 1 /\
    gcd (modPowWithFuel 32 3 ((n - 1) / 8501) n - 1) n = 1 /\
    gcd (modPowWithFuel 32 3 ((n - 1) / 2) n - 1) n = 1 := by
  decide

private theorem k67_p1_witness :
    let n := 193707721
    2 <= n /\ n - 1 < 2 ^ 64 /\ 67 ≠ 2677 /\
    n < (67 * 2677) * (67 * 2677) /\
    67 ∣ n - 1 /\ 2677 ∣ n - 1 /\
    modPowWithFuel 64 3 (n - 1) n = 1 /\
    gcd (modPowWithFuel 64 3 ((n - 1) / 67) n - 1) n = 1 /\
    gcd (modPowWithFuel 64 3 ((n - 1) / 2677) n - 1) n = 1 := by
  decide

private theorem k67_p2_witness :
    let n := 761838257287
    2 <= n /\ n - 1 < 2 ^ 64 /\ 2551 ≠ 8539 /\
    n < (2551 * 8539) * (2551 * 8539) /\
    2551 ∣ n - 1 /\ 8539 ∣ n - 1 /\
    modPowWithFuel 64 3 (n - 1) n = 1 /\
    gcd (modPowWithFuel 64 3 ((n - 1) / 2551) n - 1) n = 1 /\
    gcd (modPowWithFuel 64 3 ((n - 1) / 8539) n - 1) n = 1 := by
  decide

private theorem k101_p1_witness :
    let n := 7432339208719
    2 <= n /\ n - 1 < 2 ^ 64 /\ 44029 ≠ 101 /\
    n < (44029 * 101) * (44029 * 101) /\
    44029 ∣ n - 1 /\ 101 ∣ n - 1 /\
    modPowWithFuel 64 3 (n - 1) n = 1 /\
    gcd (modPowWithFuel 64 3 ((n - 1) / 44029) n - 1) n = 1 /\
    gcd (modPowWithFuel 64 3 ((n - 1) / 101) n - 1) n = 1 := by
  decide

private theorem k101_p2_witness :
    let n := 341117531003194129
    2 <= n /\ n - 1 < 2 ^ 64 /\ 295985357 ≠ 2 /\
    n < (295985357 * 2) * (295985357 * 2) /\
    295985357 ∣ n - 1 /\ 2 ∣ n - 1 /\
    modPowWithFuel 64 11 (n - 1) n = 1 /\
    gcd (modPowWithFuel 64 11 ((n - 1) / 295985357) n - 1) n = 1 /\
    gcd (modPowWithFuel 64 11 ((n - 1) / 2) n - 1) n = 1 := by
  decide

theorem q44029_is_prime : IsPrime 44029 := by
  have hfac := leaf_primes_chk
  have hw := q44029_witness
  exact pocklington_two_primes 44029 20 2 1223 2
    hw.1 hw.2.1 (isPrimeNat_sound 1223 hfac.2.2.2.2.1) (isPrimeNat_sound 2 hfac.1)
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1
    hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2

theorem q195241_is_prime : IsPrime 195241 := by
  have hfac := leaf_primes_chk
  have hw := q195241_witness
  exact pocklington_two_primes 195241 20 11 1627 2
    hw.1 hw.2.1 (isPrimeNat_sound 1627 hfac.2.2.2.2.2.1) (isPrimeNat_sound 2 hfac.1)
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1
    hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2

theorem k101_q295_is_prime : IsPrime 295985357 := by
  have hfac := leaf_primes_chk
  have hw := k101_q295_witness
  exact pocklington_two_primes 295985357 32 2 195241 2
    hw.1 hw.2.1 q195241_is_prime (isPrimeNat_sound 2 hfac.1)
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1
    hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2

theorem k41_p1_is_prime : IsPrime 13367 := by
  have hfac := leaf_primes_chk
  have hw := k41_p1_witness
  exact pocklington_two_primes 13367 20 5 163 2
    hw.1 hw.2.1 (isPrimeNat_sound 163 hfac.2.2.2.1) (isPrimeNat_sound 2 hfac.1)
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1
    hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2

theorem k41_p2_is_prime : IsPrime 164511353 := by
  have hfac := leaf_primes_chk
  have hw := k41_p2_witness
  exact pocklington_two_primes 164511353 32 3 8501 2
    hw.1 hw.2.1 (isPrimeNat_sound 8501 hfac.2.2.2.2.2.2.2.2.1) (isPrimeNat_sound 2 hfac.1)
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1
    hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2

theorem k67_p1_is_prime : IsPrime 193707721 := by
  have hfac := leaf_primes_chk
  have hw := k67_p1_witness
  exact pocklington_two_primes 193707721 64 3 67 2677
    hw.1 hw.2.1 (isPrimeNat_sound 67 hfac.2.1) (isPrimeNat_sound 2677 hfac.2.2.2.2.2.2.2.1)
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1
    hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2

theorem k67_p2_is_prime : IsPrime 761838257287 := by
  have hfac := leaf_primes_chk
  have hw := k67_p2_witness
  exact pocklington_two_primes 761838257287 64 3 2551 8539
    hw.1 hw.2.1 (isPrimeNat_sound 2551 hfac.2.2.2.2.2.2.1) (isPrimeNat_sound 8539 hfac.2.2.2.2.2.2.2.2.2)
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1
    hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2

theorem k101_p1_is_prime : IsPrime 7432339208719 := by
  have hfac := leaf_primes_chk
  have hw := k101_p1_witness
  exact pocklington_two_primes 7432339208719 64 3 44029 101
    hw.1 hw.2.1 q44029_is_prime (isPrimeNat_sound 101 hfac.2.2.1)
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1
    hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2

theorem k101_p2_is_prime : IsPrime 341117531003194129 := by
  have hfac := leaf_primes_chk
  have hw := k101_p2_witness
  exact pocklington_two_primes 341117531003194129 64 11 295985357 2
    hw.1 hw.2.1 k101_q295_is_prime (isPrimeNat_sound 2 hfac.1)
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1
    hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2

theorem strict_2pow41_kernel_check :
    let n : Nat := 2 ^ 41
    let j : Nat := 285920731515
    let p1 : Nat := 13367
    let p2 : Nat := 164511353
    2 < j /\ 2 * j <= n /\ p1 * p2 = n - 1 /\
    kummerCarryCount n j p1 = 0 /\
    kummerCarryCount n j p2 = 0 /\
    kummerCarryCount n 2 2 = 40 /\
    kummerCarryCount n j 2 = 41 := by
  decide

theorem strict_2pow67_kernel_check :
    let n : Nat := 2 ^ 67
    let j : Nat := 23206563898901803639
    let p1 : Nat := 193707721
    let p2 : Nat := 761838257287
    2 < j /\ 2 * j <= n /\ p1 * p2 = n - 1 /\
    kummerCarryCount n j p1 = 0 /\
    kummerCarryCount n j p2 = 0 /\
    kummerCarryCount n 2 2 = 66 /\
    kummerCarryCount n j 2 = 67 := by
  decide

private def kummerStepN (steps a b p carry acc : Nat) : Nat × Nat × Nat × Nat :=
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
  | succ _ =>
    unfold kummerCarryLoop
    simp

private theorem kummerCarryLoop_add (s1 s2 a b p carry acc : Nat) :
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
    · have hfalse : (a == 0 && b == 0) = false := by
        cases hc : (a == 0 && b == 0)
        · rfl
        · exfalso; exact hdone hc
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      exact ih (a / p) (b / p) _ _

private theorem k101_arith_chk :
    let n : Nat := 2 ^ 101
    let j : Nat := 137177249633792241973877360183
    let p1 : Nat := 7432339208719
    let p2 : Nat := 341117531003194129
    2 < j /\ 2 * j <= n /\ p1 * p2 = n - 1 := by
  decide

private theorem k101_carry_p1_chk :
    kummerCarryCount (2 ^ 101) 137177249633792241973877360183 7432339208719 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide

private theorem k101_carry_p2_chk :
    kummerCarryCount (2 ^ 101) 137177249633792241973877360183 341117531003194129 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide

private theorem k101_2_2_s1 :
    kummerStepN 26 2 (2 ^ 101 - 2) 2 0 0 = (0, 37778931862957161709567, 1, 25) := by
  decide

private theorem k101_2_2_s2 :
    kummerStepN 26 0 37778931862957161709567 2 1 25 = (0, 562949953421311, 1, 51) := by
  decide

private theorem k101_2_2_s3 :
    kummerStepN 26 0 562949953421311 2 1 51 = (0, 8388607, 1, 77) := by
  decide

private theorem k101_2_2_s4 :
    kummerCarryLoop 25 0 8388607 2 1 77 = 100 := by
  decide

private theorem k101_carry_2_2_chk :
    kummerCarryCount (2 ^ 101) 2 2 = 100 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 2 > 2 ^ 101) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  rw [show 101 + 2 = 26 + (26 + (26 + 25)) by rfl]
  rw [kummerCarryLoop_add 26 (26 + (26 + 25)), k101_2_2_s1]
  rw [kummerCarryLoop_add 26 (26 + 25), k101_2_2_s2]
  rw [kummerCarryLoop_add 26 25, k101_2_2_s3]
  exact k101_2_2_s4

private theorem k101_j_2_s1 :
    kummerStepN 26 137177249633792241973877360183 (2 ^ 101 - 137177249633792241973877360183) 2 0 0 =
      (2044100308921817570535, 35734831554035344139032, 1, 26) := by
  decide

private theorem k101_j_2_s2 :
    kummerStepN 26 2044100308921817570535 35734831554035344139032 2 1 26 =
      (30459468199637, 532490485221674, 1, 52) := by
  decide

private theorem k101_j_2_s3 :
    kummerStepN 26 30459468199637 532490485221674 2 1 52 =
      (453881, 7934726, 1, 78) := by
  decide

private theorem k101_j_2_s4 :
    kummerCarryLoop 25 453881 7934726 2 1 78 = 101 := by
  decide

private theorem k101_carry_j_2_chk :
    kummerCarryCount (2 ^ 101) 137177249633792241973877360183 2 = 101 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 137177249633792241973877360183 > 2 ^ 101) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  rw [show 101 + 2 = 26 + (26 + (26 + 25)) by rfl]
  rw [kummerCarryLoop_add 26 (26 + (26 + 25)), k101_j_2_s1]
  rw [kummerCarryLoop_add 26 (26 + 25), k101_j_2_s2]
  rw [kummerCarryLoop_add 26 25, k101_j_2_s3]
  exact k101_j_2_s4

theorem strict_2pow101_kernel_check :
    let n : Nat := 2 ^ 101
    let j : Nat := 137177249633792241973877360183
    let p1 : Nat := 7432339208719
    let p2 : Nat := 341117531003194129
    2 < j /\ 2 * j <= n /\ p1 * p2 = n - 1 /\
    kummerCarryCount n j p1 = 0 /\
    kummerCarryCount n j p2 = 0 /\
    kummerCarryCount n 2 2 = 100 /\
    kummerCarryCount n j 2 = 101 :=
  ⟨k101_arith_chk.1, k101_arith_chk.2.1, k101_arith_chk.2.2,
   k101_carry_p1_chk, k101_carry_p2_chk, k101_carry_2_2_chk, k101_carry_j_2_chk⟩

end Erdos699R06
