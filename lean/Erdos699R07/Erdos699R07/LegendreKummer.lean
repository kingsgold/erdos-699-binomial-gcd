/-
  Erdos699R07/LegendreKummer.lean
  Pure Lean 4 (Init-only, zero Mathlib, zero grind) formalization of:
  - Base-p digit sum `digitSum`, carry counter `carryCount`, and exact carry identity
  - Legendre's factorial valuation `vpFact`, `legendre_identity`, `fact = p^vpFact * coFact`
  - Exact bridge `kummer_legendre_bridge`
  - Exact Kummer divisibility `kummer_exact_divisibility`
-/

import Erdos699R07.PrimeCore

namespace Erdos699R07

def digitSum (p n : Nat) : Nat :=
  if _h : 2 <= p /\ 0 < n then
    (n % p) + digitSum p (n / p)
  else 0
termination_by n
decreasing_by exact Nat.div_lt_self _h.2 (by have := _h.1; omega)

def carryCountAux (p a b c : Nat) : Nat :=
  if _h : 2 <= p /\ (0 < a \/ 0 < b) then
    let s := a % p + b % p + c
    let c' := if p <= s then 1 else 0
    c' + carryCountAux p (a / p) (b / p) c'
  else 0
termination_by a + b
decreasing_by
  rcases _h with ⟨hp, ha | hb⟩
  · have hlt : a / p < a := Nat.div_lt_self ha (by omega)
    have hle : b / p <= b := Nat.div_le_self b p
    omega
  · have hle : a / p <= a := Nat.div_le_self a p
    have hlt : b / p < b := Nat.div_lt_self hb (by omega)
    omega

def carryCount (p a b : Nat) : Nat := carryCountAux p a b 0

theorem digitSum_zero (p : Nat) : digitSum p 0 = 0 := by
  unfold digitSum; simp

theorem digitSum_step (p n : Nat) (hp : 2 <= p) :
    digitSum p n = n % p + digitSum p (n / p) := by
  by_cases hn : 0 < n
  · conv => lhs; unfold digitSum
    have hcond : 2 <= p /\ 0 < n := ⟨hp, hn⟩
    simp [hcond]
  · have hn0 : n = 0 := by omega
    subst hn0; rw [digitSum_zero, Nat.zero_mod, Nat.zero_div, digitSum_zero]

theorem digitSum_small (p c : Nat) (hc : c < p) : digitSum p c = c := by
  by_cases hp : 2 <= p
  · by_cases hc0 : 0 < c
    · rw [digitSum_step p c hp, Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc, digitSum_zero]; omega
    · have : c = 0 := by omega
      subst this; exact digitSum_zero p
  · match c with
    | 0 => exact digitSum_zero p
    | _ + 1 => omega

private theorem div_mod_unique_add {x p q r : Nat} (hp : 0 < p) (hr : r < p) (hx : x = p * q + r) :
    x / p = q /\ x % p = r := by
  subst hx
  constructor
  · rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem carryAux_digitSum_identity (p a b c : Nat) (hp : 2 <= p) (hc : c <= 1) :
    (p - 1) * carryCountAux p a b c + digitSum p (a + b + c) =
      digitSum p a + digitSum p b + c := by
  induction a, b, c using carryCountAux.induct p with
  | case1 a b c h s c' ih =>
    unfold carryCountAux
    simp only [h]
    dsimp [s, c'] at ih ⊢
    have hpa : a % p < p := Nat.mod_lt a (by omega)
    have hpb : b % p < p := Nat.mod_lt b (by omega)
    have ha_eq : a = p * (a / p) + a % p := by have := Nat.div_add_mod a p; omega
    have hb_eq : b = p * (b / p) + b % p := by have := Nat.div_add_mod b p; omega
    have hdsa := digitSum_step p a hp
    have hdsb := digitSum_step p b hp
    by_cases hs : p <= a % p + b % p + c
    · have hc'1 : (if p <= a % p + b % p + c then 1 else 0) = 1 := by simp [hs]
      rw [hc'1] at ih ⊢
      have hih := ih (by omega)
      have hrem : a % p + b % p + c - p < p := by omega
      have hsum_eq : a + b + c = p * (a / p + b / p + 1) + (a % p + b % p + c - p) := by
        calc a + b + c = (p * (a / p) + a % p) + (p * (b / p) + b % p) + c := by
              conv => lhs; rw [ha_eq, hb_eq]
          _ = p * (a / p + b / p + 1) + (a % p + b % p + c - p) := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      have hdm := div_mod_unique_add (by omega) hrem hsum_eq
      have hds_sum : digitSum p (a + b + c) =
          (a % p + b % p + c - p) + digitSum p (a / p + b / p + 1) := by
        rw [digitSum_step p (a + b + c) hp, hdm.1, hdm.2]
      rw [hdsa, hdsb, hds_sum, Nat.mul_add, Nat.mul_one]
      omega
    · have hc'0 : (if p <= a % p + b % p + c then 1 else 0) = 0 := by simp [hs]
      rw [hc'0] at ih ⊢
      have hih := ih (by omega)
      have hrem : a % p + b % p + c < p := by omega
      have hsum_eq : a + b + c = p * (a / p + b / p + 0) + (a % p + b % p + c) := by
        calc a + b + c = (p * (a / p) + a % p) + (p * (b / p) + b % p) + c := by
              conv => lhs; rw [ha_eq, hb_eq]
          _ = p * (a / p + b / p + 0) + (a % p + b % p + c) := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_zero]; omega
      have hdm := div_mod_unique_add (by omega) hrem hsum_eq
      have hds_sum : digitSum p (a + b + c) =
          (a % p + b % p + c) + digitSum p (a / p + b / p + 0) := by
        rw [digitSum_step p (a + b + c) hp, hdm.1, hdm.2]
      rw [Nat.zero_add]
      rw [hdsa, hdsb, hds_sum]
      omega
  | case2 a b c h =>
    unfold carryCountAux
    simp only [h]
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    simp [digitSum_zero, digitSum_small p c (by omega)]

theorem carry_digitSum_identity (p a b : Nat) (hp : 2 <= p) :
    (p - 1) * carryCount p a b + digitSum p (a + b) = digitSum p a + digitSum p b := by
  simpa [carryCount] using carryAux_digitSum_identity p a b 0 hp (by omega)

def vpFact (p n : Nat) : Nat :=
  if _h : 2 <= p /\ 0 < n then
    (n / p) + vpFact p (n / p)
  else 0
termination_by n
decreasing_by exact Nat.div_lt_self _h.2 (by have := _h.1; omega)

theorem legendre_identity (p n : Nat) (hp : 2 <= p) :
    (p - 1) * vpFact p n + digitSum p n = n := by
  induction n using vpFact.induct p with
  | case1 n h ih =>
    have hv : vpFact p n = n / p + vpFact p (n / p) := by
      conv => lhs; unfold vpFact
      split
      · rfl
      · contradiction
    rw [hv, Nat.mul_add, digitSum_step p n hp]
    have hdiv := Nat.div_add_mod n p
    have hp_eq : p = (p - 1) + 1 := by omega
    have hmul : (p - 1) * (n / p) + (n / p) = p * (n / p) := by
      calc (p - 1) * (n / p) + (n / p)
          = (p - 1) * (n / p) + 1 * (n / p) := by rw [Nat.one_mul]
        _ = ((p - 1) + 1) * (n / p) := (Nat.add_mul (p - 1) 1 (n / p)).symm
        _ = p * (n / p) := by rw [← hp_eq]
    omega
  | case2 n h =>
    have hn0 : n = 0 := by omega
    subst hn0
    unfold vpFact
    simp [digitSum_zero]

theorem kummer_legendre_bridge (p n j : Nat) (hp : 2 <= p) (hjn : j <= n) :
    vpFact p n = vpFact p j + vpFact p (n - j) + carryCount p j (n - j) := by
  have hn := legendre_identity p n hp
  have hj := legendre_identity p j hp
  have hnj := legendre_identity p (n - j) hp
  have hkc := carry_digitSum_identity p j (n - j) hp
  have hadd : j + (n - j) = n := by omega
  rw [hadd] at hkc
  have hmul :
      (p - 1) * vpFact p n =
        (p - 1) * (vpFact p j + vpFact p (n - j) + carryCount p j (n - j)) := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  exact Nat.mul_left_cancel (by omega : 0 < p - 1) hmul

private def nonMultProd (p : Nat) : Nat -> Nat
  | 0 => 1
  | n + 1 => if p ∣ (n + 1) then nonMultProd p n else (n + 1) * nonMultProd p n

private theorem nonMultProd_coprime (p n : Nat) (hp : IsPrime p) :
    Nat.Coprime p (nonMultProd p n) := by
  induction n with
  | zero => simp [nonMultProd]
  | succ k ih =>
    unfold nonMultProd
    by_cases hd : p ∣ (k + 1)
    · simp only [hd, ↓reduceIte]; exact ih
    · simp only [hd, ↓reduceIte]
      have hcop : Nat.Coprime p (k + 1) := by
        have hg : Nat.gcd p (k + 1) ∣ p := Nat.gcd_dvd_left p (k + 1)
        rcases hp.2 _ hg with h1 | hself
        · exact h1
        · exfalso
          have hgk : Nat.gcd p (k + 1) ∣ (k + 1) := Nat.gcd_dvd_right p (k + 1)
          rw [hself] at hgk; exact hd hgk
      exact hcop.mul_right ih

private theorem fact_split_nonMult (p n : Nat) (hp : 2 <= p) :
    fact n = (p ^ (n / p) * fact (n / p)) * nonMultProd p n := by
  induction n with
  | zero => simp [fact, nonMultProd]
  | succ k ih =>
    have hf : fact (k + 1) = (k + 1) * fact k := rfl
    conv => rhs; unfold nonMultProd
    by_cases hd : p ∣ (k + 1)
    · simp only [hd, ↓reduceIte]
      rcases hd with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        by_cases hq0 : q = 0
        · subst hq0; simp at hq
        · omega
      have hq_div : (k + 1) / p = q :=
        (div_mod_unique_add (by omega : 0 < p) (by omega : 0 < p) (by rw [hq, Nat.add_zero])).1
      have hk_eq : k = p * (q - 1) + (p - 1) := by
        have : p * q = p * (q - 1) + p := by
          have : q = (q - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.mul_add, Nat.mul_one]
        omega
      have hk_div : k / p = q - 1 :=
        (div_mod_unique_add (by omega : 0 < p) (by omega : p - 1 < p) hk_eq).1
      rw [hq_div]
      rw [hk_div] at ih
      have hq_succ : q = (q - 1) + 1 := by omega
      have hpow : p * p ^ (q - 1) = p ^ q := by
        conv => rhs; rw [hq_succ, Nat.pow_succ, Nat.mul_comm]
      have hfq : q * fact (q - 1) = fact q := by
        calc q * fact (q - 1) = ((q - 1) + 1) * fact (q - 1) := by rw [← hq_succ]
          _ = fact ((q - 1) + 1) := rfl
          _ = fact q := by rw [← hq_succ]
      calc fact (k + 1) = (k + 1) * fact k := hf
        _ = (p * q) * ((p ^ (q - 1) * fact (q - 1)) * nonMultProd p k) := by rw [hq, ih]
        _ = (p * p ^ (q - 1)) * (q * fact (q - 1)) * nonMultProd p k := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ = (p ^ q * fact q) * nonMultProd p k := by rw [hpow, hfq]
    · simp only [hd, ↓reduceIte]
      have hrem_pos : 0 < (k + 1) % p := by
        have hlt := Nat.mod_lt (k + 1) (by omega : 0 < p)
        by_cases hz : (k + 1) % p = 0
        · exact False.elim (hd (Nat.dvd_of_mod_eq_zero hz))
        · omega
      have hdiv_eq : k / p = (k + 1) / p := by
        have hdm := Nat.div_add_mod (k + 1) p
        have hk_eq : k = p * ((k + 1) / p) + ((k + 1) % p - 1) := by omega
        have hrem_lt : (k + 1) % p - 1 < p := by
          have := Nat.mod_lt (k + 1) (by omega : 0 < p); omega
        exact (div_mod_unique_add (by omega : 0 < p) hrem_lt hk_eq).1
      rw [hf, ih, hdiv_eq]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private def coFact (p n : Nat) : Nat :=
  if _h : 2 <= p /\ 0 < n then
    coFact p (n / p) * nonMultProd p n
  else 1
termination_by n
decreasing_by exact Nat.div_lt_self _h.2 (by have := _h.1; omega)

private theorem coFact_coprime (p n : Nat) (hp : IsPrime p) :
    Nat.Coprime p (coFact p n) := by
  have hp2 : 2 <= p := hp.1
  induction n using vpFact.induct p with
  | case1 n h ih =>
    have hc : coFact p n = coFact p (n / p) * nonMultProd p n := by
      conv => lhs; unfold coFact
      split
      · rfl
      · contradiction
    rw [hc]
    exact ih.mul_right (nonMultProd_coprime p n hp)
  | case2 n h =>
    have hn0 : n = 0 := by omega
    subst hn0
    unfold coFact
    simp

private theorem fact_eq_vpFact_mul_coFact (p n : Nat) (hp : 2 <= p) :
    fact n = p ^ vpFact p n * coFact p n := by
  induction n using vpFact.induct p with
  | case1 n h ih =>
    have hsplit := fact_split_nonMult p n hp
    have hv : vpFact p n = n / p + vpFact p (n / p) := by
      conv => lhs; unfold vpFact
      split
      · rfl
      · contradiction
    have hc : coFact p n = coFact p (n / p) * nonMultProd p n := by
      conv => lhs; unfold coFact
      split
      · rfl
      · contradiction
    rw [hv, hc, hsplit, ih, Nat.pow_add]
    simp only [Nat.mul_assoc]
  | case2 n h =>
    have hn0 : n = 0 := by omega
    subst hn0
    unfold vpFact coFact
    simp [fact]

theorem kummer_exact_divisibility (p n j : Nat) (hp : IsPrime p) (hjn : j <= n) :
    p ^ carryCount p j (n - j) ∣ pascalChoose n j /\
      ¬ (p ^ (carryCount p j (n - j) + 1) ∣ pascalChoose n j) := by
  have hp2 : 2 <= p := hp.1
  have hp_pos : 0 < p := by omega
  let K := carryCount p j (n - j)
  have hbridge := kummer_legendre_bridge p n j hp2 hjn
  have hfn := fact_eq_vpFact_mul_coFact p n hp2
  have hfj := fact_eq_vpFact_mul_coFact p j hp2
  have hfnj := fact_eq_vpFact_mul_coFact p (n - j) hp2
  have hmul := pascalChoose_mul_fact n j hjn
  rw [hfn, hfj, hfnj, hbridge] at hmul
  have hpow_split :
      p ^ (vpFact p j + vpFact p (n - j) + K) =
        p ^ (vpFact p j + vpFact p (n - j)) * p ^ K := Nat.pow_add _ _ _
  have hpow_bc :
      p ^ vpFact p j * coFact p j * (p ^ vpFact p (n - j) * coFact p (n - j)) =
        p ^ (vpFact p j + vpFact p (n - j)) * (coFact p j * coFact p (n - j)) := by
    rw [Nat.pow_add]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [hpow_split, hpow_bc] at hmul
  have hpos_bc : 0 < p ^ (vpFact p j + vpFact p (n - j)) := Nat.pow_pos hp_pos
  have hcore : pascalChoose n j * (coFact p j * coFact p (n - j)) = p ^ K * coFact p n := by
    apply Nat.mul_left_cancel hpos_bc
    calc p ^ (vpFact p j + vpFact p (n - j)) * (pascalChoose n j * (coFact p j * coFact p (n - j)))
        = pascalChoose n j * (p ^ (vpFact p j + vpFact p (n - j)) * (coFact p j * coFact p (n - j))) := by
          simp only [Nat.mul_left_comm]
      _ = p ^ (vpFact p j + vpFact p (n - j)) * p ^ K * coFact p n := hmul
      _ = p ^ (vpFact p j + vpFact p (n - j)) * (p ^ K * coFact p n) := Nat.mul_assoc _ _ _
  have hcop_j : Nat.Coprime p (coFact p j) := coFact_coprime p j hp
  have hcop_nj : Nat.Coprime p (coFact p (n - j)) := coFact_coprime p (n - j) hp
  have hcop_prod : Nat.Coprime p (coFact p j * coFact p (n - j)) := hcop_j.mul_right hcop_nj
  have hcop_pow : Nat.Coprime (p ^ K) (coFact p j * coFact p (n - j)) :=
    hcop_prod.pow_left K
  have hdvd : p ^ K ∣ pascalChoose n j := by
    have hd1 : p ^ K ∣ pascalChoose n j * (coFact p j * coFact p (n - j)) := by
      rw [hcore]; exact Nat.dvd_mul_right _ _
    exact hcop_pow.dvd_of_dvd_mul_right hd1
  refine ⟨hdvd, ?_⟩
  intro hplus
  have hplus_mul : p ^ (K + 1) ∣ pascalChoose n j * (coFact p j * coFact p (n - j)) :=
    Nat.dvd_trans hplus (Nat.dvd_mul_right _ _)
  rw [hcore, Nat.pow_succ] at hplus_mul
  have hpos_k : 0 < p ^ K := Nat.pow_pos hp_pos
  rcases hplus_mul with ⟨m, hm⟩
  have hpm : p * m = coFact p n := by
    apply Nat.mul_left_cancel hpos_k
    calc p ^ K * (p * m) = p ^ K * p * m := (Nat.mul_assoc _ _ _).symm
      _ = p ^ K * coFact p n := hm.symm
  have hpdvd_cN : p ∣ coFact p n := ⟨m, hpm.symm⟩
  have hcop_n : Nat.Coprime p (coFact p n) := coFact_coprime p n hp
  have hp_dvd_gcd : p ∣ Nat.gcd p (coFact p n) := Nat.dvd_gcd (Nat.dvd_refl p) hpdvd_cN
  rw [hcop_n] at hp_dvd_gcd
  have : p <= 1 := Nat.le_of_dvd (by omega) hp_dvd_gcd
  omega

end Erdos699R07
