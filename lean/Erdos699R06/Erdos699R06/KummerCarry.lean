/-
  Erdos699R06/KummerCarry.lean
  Pure Lean 4 (Init-only) formalization of base-p addition carries and Kummer digit localization:
  - Total base-p digit sum `digitSum` and carry counter `carryCountAux` / `carryCount`
  - Exact identity: `(p - 1) * carryCount p a b + digitSum p (a + b) = digitSum p a + digitSum p b`
  - Zero-carry prefix bound: `carryCount p a b = 0 -> a % p^k + b % p^k < p^k`
  - Zero-carry digit bound and Kummer binomial digit-localization corollary (`j <= n`)
-/

namespace Erdos699R06

def digitSum (p n : Nat) : Nat :=
  if _h : 2 <= p /\ 0 < n then
    (n % p) + digitSum p (n / p)
  else
    0
termination_by n
decreasing_by
  exact Nat.div_lt_self _h.2 (by have := _h.1; omega)

def carryCountAux (p a b c : Nat) : Nat :=
  if _h : 2 <= p /\ (0 < a \/ 0 < b) then
    let s := a % p + b % p + c
    let c' := if p <= s then 1 else 0
    c' + carryCountAux p (a / p) (b / p) c'
  else
    0
termination_by a + b
decreasing_by
  rcases _h with ⟨hp, hab⟩
  rcases hab with ha | hb
  · have hlt : a / p < a := Nat.div_lt_self ha (by omega)
    have hle : b / p <= b := Nat.div_le_self b p
    omega
  · have hle : a / p <= a := Nat.div_le_self a p
    have hlt : b / p < b := Nat.div_lt_self hb (by omega)
    omega

def carryCount (p a b : Nat) : Nat :=
  carryCountAux p a b 0

theorem digitSum_zero (p : Nat) : digitSum p 0 = 0 := by
  unfold digitSum
  simp

theorem digitSum_step (p n : Nat) (hp : 2 <= p) :
    digitSum p n = n % p + digitSum p (n / p) := by
  by_cases hn : 0 < n
  · conv => lhs; unfold digitSum
    have hcond : 2 <= p /\ 0 < n := ⟨hp, hn⟩
    simp [hcond]
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [digitSum_zero, Nat.zero_mod, Nat.zero_div, digitSum_zero]

theorem digitSum_small (p c : Nat) (hc : c < p) : digitSum p c = c := by
  by_cases hp : 2 <= p
  · by_cases hc0 : 0 < c
    · rw [digitSum_step p c hp, Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc, digitSum_zero]
      omega
    · have hc_zero : c = 0 := by omega
      subst hc_zero
      exact digitSum_zero p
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
    have ha_eq : a = p * (a / p) + a % p := by
      have := Nat.div_add_mod a p; omega
    have hb_eq : b = p * (b / p) + b % p := by
      have := Nat.div_add_mod b p; omega
    have hdsa : digitSum p a = a % p + digitSum p (a / p) := digitSum_step p a hp
    have hdsb : digitSum p b = b % p + digitSum p (b / p) := digitSum_step p b hp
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

private theorem mod_pow_succ_split (x p k : Nat) (hp : 0 < p) :
    x % p ^ (k + 1) = p * ((x / p) % p ^ k) + x % p := by
  have hpk_pos : 0 < p ^ k := Nat.pow_pos hp
  have hp1_eq : p ^ (k + 1) = p * p ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have h1 : x = p * (x / p) + x % p := by have := Nat.div_add_mod x p; omega
  have h2 : x / p = p ^ k * ((x / p) / p ^ k) + (x / p) % p ^ k := by
    have := Nat.div_add_mod (x / p) (p ^ k); omega
  have hx : x = p ^ (k + 1) * ((x / p) / p ^ k) + (p * ((x / p) % p ^ k) + x % p) := by
    calc x = p * (p ^ k * ((x / p) / p ^ k) + (x / p) % p ^ k) + x % p := by
          conv => lhs; rw [h1, h2]
      _ = (p * p ^ k) * ((x / p) / p ^ k) + (p * ((x / p) % p ^ k) + x % p) := by
          rw [Nat.mul_add, Nat.mul_assoc]; omega
      _ = p ^ (k + 1) * ((x / p) / p ^ k) + (p * ((x / p) % p ^ k) + x % p) := by
          rw [hp1_eq]
  have hmod1 : (x / p) % p ^ k <= p ^ k - 1 := by
    have := Nat.mod_lt (x / p) hpk_pos; omega
  have hmod2 : x % p < p := Nat.mod_lt x hp
  have hlt : p * ((x / p) % p ^ k) + x % p < p ^ (k + 1) := by
    have hmul : p * ((x / p) % p ^ k) <= p * (p ^ k - 1) := Nat.mul_le_mul_left p hmod1
    have hsub : p * (p ^ k - 1) + p = p ^ (k + 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have : p <= p * p ^ k := Nat.le_mul_of_pos_right p hpk_pos
      omega
    omega
  exact (div_mod_unique_add (by rw [hp1_eq]; exact Nat.mul_pos hp hpk_pos) hlt hx).2

private theorem no_carry_step (p a b : Nat) (hp : 2 <= p) (h0 : carryCount p a b = 0) :
    a % p + b % p < p /\ carryCount p (a / p) (b / p) = 0 := by
  by_cases hab : 0 < a \/ 0 < b
  · have hc : carryCount p a b =
        (if p <= a % p + b % p + 0 then 1 else 0) +
          carryCountAux p (a / p) (b / p) (if p <= a % p + b % p + 0 then 1 else 0) := by
      have hcond : 2 <= p /\ (0 < a \/ 0 < b) := ⟨hp, hab⟩
      conv => lhs; unfold carryCount carryCountAux; simp only [hcond]
      rfl
    rw [hc] at h0
    have hlt : a % p + b % p < p := by
      by_cases hs : p <= a % p + b % p
      · have hif : (if p <= a % p + b % p + 0 then 1 else 0) = 1 := by
          split <;> omega
        rw [hif] at h0
        omega
      · omega
    have hc' : (if p <= a % p + b % p + 0 then 1 else 0) = 0 := by
      split <;> omega
    rw [hc', Nat.zero_add] at h0
    exact ⟨hlt, h0⟩
  · have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    have hzero : carryCount p 0 0 = 0 := by
      unfold carryCount carryCountAux
      simp
    constructor
    · simp; omega
    · rw [Nat.zero_div]; exact hzero

theorem no_carry_mod_pow_le (p a b : Nat) (hp : 2 <= p) (h0 : carryCount p a b = 0) (k : Nat) :
    a % p ^ k + b % p ^ k < p ^ k := by
  induction k generalizing a b with
  | zero =>
    simp only [Nat.pow_zero, Nat.mod_one, Nat.add_zero]
    decide
  | succ k ih =>
    have hstep := no_carry_step p a b hp h0
    have hih := ih (a / p) (b / p) hstep.2
    have hka := mod_pow_succ_split a p k (by omega)
    have hkb := mod_pow_succ_split b p k (by omega)
    have hp1_eq : p ^ (k + 1) = p * p ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hsub : (a / p) % p ^ k + (b / p) % p ^ k <= p ^ k - 1 := by omega
    have hmul : p * ((a / p) % p ^ k + (b / p) % p ^ k) <= p * (p ^ k - 1) :=
      Nat.mul_le_mul_left p hsub
    have hpk_pos : 0 < p ^ k := Nat.pow_pos (by omega)
    have hpsub : p * (p ^ k - 1) + p = p ^ (k + 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, hp1_eq]
      have : p <= p * p ^ k := Nat.le_mul_of_pos_right p hpk_pos
      omega
    rw [hka, hkb]
    rw [Nat.mul_add] at hmul
    omega

theorem no_carry_digit_sum_lt (p a b : Nat) (hp : 2 <= p) (h0 : carryCount p a b = 0) (k : Nat) :
    (a / p ^ k) % p + (b / p ^ k) % p < p := by
  induction k generalizing a b with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one]
    exact (no_carry_step p a b hp h0).1
  | succ k ih =>
    have hstep := no_carry_step p a b hp h0
    have hda : a / p ^ (k + 1) = (a / p) / p ^ k := by
      rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
    have hdb : b / p ^ (k + 1) = (b / p) / p ^ k := by
      rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
    rw [hda, hdb]
    exact ih (a / p) (b / p) hstep.2

theorem no_carry_binom_digit_bound (p n j : Nat) (hp : 2 <= p) (hjn : j <= n)
    (h0 : carryCount p j (n - j) = 0) (k : Nat) :
    j % p ^ k <= n % p ^ k := by
  have hlt : j % p ^ k + (n - j) % p ^ k < p ^ k := no_carry_mod_pow_le p j (n - j) hp h0 k
  have hn_split : n = j + (n - j) := by omega
  have hmod : n % p ^ k = (j % p ^ k + (n - j) % p ^ k) % p ^ k := by
    conv => lhs; rw [hn_split, Nat.add_mod]
  rw [Nat.mod_eq_of_lt hlt] at hmod
  rw [hmod]
  exact Nat.le_add_right _ _

end Erdos699R06
