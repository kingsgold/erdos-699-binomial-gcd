/-
  Erdos699R06/I8Exclusions.lean
  Pure Lean 4 (Init-only) end-to-end formalization of Theorem 9B(a) for i = 8 (n != 2j and n != 3j):
  - `{2,3,5,7}`-smooth, `{3,5,7}`-smooth, and `{2,5,7}`-smooth predicates with prime-power decomposition
  - Exact polynomial division identities forcing M_1 = M_3 = M_5 = M_7 = 1 (for n = 2j)
    and M_1 = M_2 = M_4 = M_5 = 1 (for n = 3j) from Theorem 1(a) (`p | n - r -> p | prodRange j r`)
  - Complete pigeonhole + exponential-difference proofs of `thm9b_i8_no_2j` and `thm9b_i8_no_3j`
-/

import Erdos699R06.WheelBound

namespace Erdos699R06

def prodRange (j : Nat) : Nat -> Nat
  | 0 => j
  | r + 1 => prodRange j r * (j - (r + 1))

def IsSmooth2357 (n : Nat) : Prop :=
  0 < n /\ ∀ p : Nat, 11 <= p -> IsPrime p -> ¬ (p ∣ n)

def IsSmooth357 (n : Nat) : Prop :=
  0 < n /\ ¬ (2 ∣ n) /\ ∀ p : Nat, 11 <= p -> IsPrime p -> ¬ (p ∣ n)

def IsSmooth257 (n : Nat) : Prop :=
  0 < n /\ ¬ (3 ∣ n) /\ ∀ p : Nat, 11 <= p -> IsPrime p -> ¬ (p ∣ n)

/-! ### Prime Divisibility & Exponential Helpers -/

theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) :
    p ∣ a \/ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    rcases hp.2 (Nat.gcd p a) hg with h1 | hself
    · exact Nat.Coprime.dvd_of_dvd_mul_left h1 hd
    · exfalso
      have hga : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
      rw [hself] at hga
      exact ha hga

private theorem prime_dvd_pow {p q e : Nat} (hp : IsPrime p) (hd : p ∣ q ^ e) : p ∣ q := by
  induction e with
  | zero =>
    simp at hd
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at hd
    rcases isPrime_dvd_mul hp hd with hk | hq
    · exact ih hk
    · exact hq

private theorem nat_pow_pos {a : Nat} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih ha

private theorem nat_pow_strict_mono {a : Nat} (ha : 1 < a) {m n : Nat} (hmn : m < n) :
    a ^ m < a ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [Nat.pow_succ]
    have hpos : 0 < a ^ k := nat_pow_pos (by omega) k
    have hstep : a ^ k < a ^ k * a := by
      calc a ^ k = a ^ k * 1 := (Nat.mul_one _).symm
        _ < a ^ k * a := Nat.mul_lt_mul_of_pos_left ha hpos
    by_cases hmk : m = k
    · subst hmk; exact hstep
    · exact Nat.lt_trans (ih (by omega)) hstep

private theorem nat_pow_le_of_le {a : Nat} (ha : 1 < a) {m n : Nat} (hmn : m <= n) :
    a ^ m <= a ^ n := by
  by_cases heq : m = n
  · subst heq; exact Nat.le_refl _
  · exact Nat.le_of_lt (nat_pow_strict_mono ha (by omega))

private theorem nat_pow_lt_imp_lt {a : Nat} (ha : 1 < a) {m n : Nat} (h : a ^ m < a ^ n) :
    m < n := by
  by_cases hlt : m < n
  · exact hlt
  · have hge := nat_pow_le_of_le ha (show n <= m by omega)
    omega

theorem pow3_diff_6 (u v : Nat) (h : 3 ^ v - 3 ^ u = 6) : u = 1 /\ v = 2 := by
  have huv : u < v := nat_pow_lt_imp_lt (show 1 < 3 by omega) (by omega)
  match u with
  | 0 =>
    have hv : 3 ^ v = 7 := by simp at h; omega
    match v with
    | 0 | 1 => simp at hv
    | v' + 2 =>
      have hge := nat_pow_le_of_le (show 1 < 3 by omega) (show 2 <= v' + 2 by omega)
      have h9 : 3 ^ 2 = 9 := by decide
      omega
  | 1 =>
    have h31 : 3 ^ 1 = 3 := by decide
    have hv : 3 ^ v = 9 := by omega
    match v with
    | 0 | 1 => simp at hv
    | 2 => exact ⟨rfl, rfl⟩
    | v' + 3 =>
      have hge := nat_pow_le_of_le (show 1 < 3 by omega) (show 3 <= v' + 3 by omega)
      have h27 : 3 ^ 3 = 27 := by decide
      omega
  | u' + 2 =>
    have hu_eq : 3 ^ (u' + 2) = 9 * 3 ^ u' := by
      have : 3 ^ (u' + 2) = 3 ^ u' * 3 ^ 2 := Nat.pow_add 3 u' 2
      have h9 : 3 ^ 2 = 9 := by decide
      rw [this, h9, Nat.mul_comm]
    have hv_split : v = (v - 2) + 2 := by omega
    have hv_eq : 3 ^ v = 9 * 3 ^ (v - 2) := by
      conv => lhs; rw [hv_split]
      have : 3 ^ ((v - 2) + 2) = 3 ^ (v - 2) * 3 ^ 2 := Nat.pow_add 3 (v - 2) 2
      have h9 : 3 ^ 2 = 9 := by decide
      rw [this, h9, Nat.mul_comm]
    rw [hu_eq, hv_eq] at h
    omega

theorem pow3_diff_2_or_4 (u v : Nat) (h : 3 ^ v - 3 ^ u = 2 \/ 3 ^ v - 3 ^ u = 4) :
    3 ^ u = 1 := by
  have huv : u < v := by
    rcases h with h2 | h4 <;> exact nat_pow_lt_imp_lt (show 1 < 3 by omega) (by omega)
  match u with
  | 0 => rfl
  | u' + 1 =>
    exfalso
    have hu3 : 3 ∣ 3 ^ (u' + 1) := ⟨3 ^ u', by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have hv_split : v = (v - 1) + 1 := by omega
    have hv3 : 3 ∣ 3 ^ v := ⟨3 ^ (v - 1), by conv => lhs; rw [hv_split, Nat.pow_succ, Nat.mul_comm]⟩
    rcases hu3 with ⟨a, ha⟩
    rcases hv3 with ⟨b, hb⟩
    rcases h with h2 | h4 <;> omega

theorem pow2_diff_2_or_4 (u v : Nat) (h : 2 ^ v - 2 ^ u = 2 \/ 2 ^ v - 2 ^ u = 4) :
    2 ^ u <= 4 := by
  have huv : u < v := by
    rcases h with h2 | h4 <;> exact nat_pow_lt_imp_lt (show 1 < 2 by omega) (by omega)
  match u with
  | 0 => simp
  | 1 => decide
  | 2 => decide
  | u' + 3 =>
    exfalso
    have hu8 : 2 ^ (u' + 3) = 8 * 2 ^ u' := by
      have : 2 ^ (u' + 3) = 2 ^ u' * 2 ^ 3 := Nat.pow_add 2 u' 3
      have h8 : 2 ^ 3 = 8 := by decide
      rw [this, h8, Nat.mul_comm]
    have hv_split : v = (v - 3) + 3 := by omega
    have hv8 : 2 ^ v = 8 * 2 ^ (v - 3) := by
      conv => lhs; rw [hv_split]
      have : 2 ^ ((v - 3) + 3) = 2 ^ (v - 3) * 2 ^ 3 := Nat.pow_add 2 (v - 3) 3
      have h8 : 2 ^ 3 = 8 := by decide
      rw [this, h8, Nat.mul_comm]
    rw [hu8, hv8] at h
    rcases h with h2 | h4 <;> omega

/-! ### Prime-Power Decomposition for Smooth Numbers -/

private theorem prime_lt_11_cases (p : Nat) (hp : IsPrime p) (hlt : p < 11) :
    p = 2 \/ p = 3 \/ p = 5 \/ p = 7 := by
  have hcheck : isPrimeNat p = true := isPrimeNat_complete p hp
  match p with
  | 0 | 1 | 4 | 6 | 8 | 9 | 10 =>
    exfalso; revert hcheck; decide
  | 2 => exact Or.inl rfl
  | 3 => exact Or.inr (Or.inl rfl)
  | 5 => exact Or.inr (Or.inr (Or.inl rfl))
  | 7 => exact Or.inr (Or.inr (Or.inr rfl))

private theorem smooth2357_pow_aux :
    ∀ B n : Nat, n <= B -> IsSmooth2357 n ->
      ∃ a b c d : Nat, n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  intro B
  induction B with
  | zero => intro n hn hs; have := hs.1; omega
  | succ B' ih =>
    intro n hnB hs
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨0, 0, 0, 0, rfl⟩
    · have hn2 : 2 <= n := by have := hs.1; omega
      have hfac := (exists_prime_factor_aux n n (Nat.le_refl n) hn2).1
      rcases hfac with ⟨r, hrp, hrn⟩
      have hr_lt : r < 11 := by
        by_cases h11 : 11 <= r
        · exact False.elim (hs.2 r h11 hrp hrn)
        · omega
      rcases hrn with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        by_cases hq0 : q = 0
        · subst hq0; simp at hq; have := hs.1; omega
        · omega
      have hr_pos : 0 < r := by have := hrp.1; omega
      have hq_lt : q < n := by
        have hr2 : 2 <= r := hrp.1
        have h1 : 2 * q <= r * q := Nat.mul_le_mul_right q hr2
        omega
      have hq_sm : IsSmooth2357 q := by
        refine ⟨hq_pos, fun p hp11 hpp hpdvd => ?_⟩
        exact hs.2 p hp11 hpp (Nat.dvd_trans hpdvd ⟨r, by rw [hq, Nat.mul_comm]⟩)
      rcases ih q (by omega) hq_sm with ⟨a, b, c, d, hq_eq⟩
      rcases prime_lt_11_cases r hrp hr_lt with rfl | rfl | rfl | rfl
      · refine ⟨a + 1, b, c, d, ?_⟩
        rw [hq, hq_eq, Nat.pow_succ]; grind
      · refine ⟨a, b + 1, c, d, ?_⟩
        rw [hq, hq_eq, Nat.pow_succ]; grind
      · refine ⟨a, b, c + 1, d, ?_⟩
        rw [hq, hq_eq, Nat.pow_succ]; grind
      · refine ⟨a, b, c, d + 1, ?_⟩
        rw [hq, hq_eq, Nat.pow_succ]; grind

theorem smooth357_pow (n : Nat) (hs : IsSmooth357 n) :
    ∃ b c d : Nat, n = 3 ^ b * 5 ^ c * 7 ^ d := by
  have hs2 : IsSmooth2357 n := ⟨hs.1, hs.2.2⟩
  rcases smooth2357_pow_aux n n (Nat.le_refl n) hs2 with ⟨a, b, c, d, heq⟩
  have ha0 : a = 0 := by
    by_cases ha : a = 0
    · exact ha
    · exfalso
      apply hs.2.1
      have ha1 : a = (a - 1) + 1 := by omega
      refine ⟨2 ^ (a - 1) * 3 ^ b * 5 ^ c * 7 ^ d, ?_⟩
      rw [heq, ha1, Nat.pow_succ]; grind
  subst ha0
  exact ⟨b, c, d, by simpa using heq⟩

theorem smooth257_pow (n : Nat) (hs : IsSmooth257 n) :
    ∃ a c d : Nat, n = 2 ^ a * 5 ^ c * 7 ^ d := by
  have hs2 : IsSmooth2357 n := ⟨hs.1, hs.2.2⟩
  rcases smooth2357_pow_aux n n (Nat.le_refl n) hs2 with ⟨a, b, c, d, heq⟩
  have hb0 : b = 0 := by
    by_cases hb : b = 0
    · exact hb
    · exfalso
      apply hs.2.1
      have hb1 : b = (b - 1) + 1 := by omega
      refine ⟨2 ^ a * 3 ^ (b - 1) * 5 ^ c * 7 ^ d, ?_⟩
      rw [heq, hb1, Nat.pow_succ]; grind
  subst hb0
  exact ⟨a, c, d, by simpa using heq⟩

/-! ### Reduction from Theorem 1(a) to Smooth Components for n = 2j and n = 3j -/

private theorem no_ge11_prime_dvd_pow2357 (p a b c d : Nat)
    (hp11 : 11 <= p) (hp : IsPrime p) (hd : p ∣ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) : False := by
  have hcheck : ∀ q, (q = 2 \/ q = 3 \/ q = 5 \/ q = 7) -> p ∣ q -> False := by
    intro q hq hpq
    have hle : p <= q := Nat.le_of_dvd (by rcases hq with rfl | rfl | rfl | rfl <;> omega) hpq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  rcases isPrime_dvd_mul hp hd with h235 | h7
  · rcases isPrime_dvd_mul hp h235 with h23 | h5
    · rcases isPrime_dvd_mul hp h23 with h2 | h3
      · exact hcheck 2 (Or.inl rfl) (prime_dvd_pow hp h2)
      · exact hcheck 3 (Or.inr (Or.inl rfl)) (prime_dvd_pow hp h3)
    · exact hcheck 5 (Or.inr (Or.inr (Or.inl rfl))) (prime_dvd_pow hp h5)
  · exact hcheck 7 (Or.inr (Or.inr (Or.inr rfl))) (prime_dvd_pow hp h7)

private theorem no_ge11_prime_dvd_const {p k a b c d : Nat}
    (hp11 : 11 <= p) (hp : IsPrime p) (hk : k = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d)
    (hd : p ∣ k) : False := by
  rw [hk] at hd
  exact no_ge11_prime_dvd_pow2357 p a b c d hp11 hp hd

private theorem pow2_diff_le_4 (u v : Nat)
    (h1 : 1 <= 2 ^ v - 2 ^ u) (h4 : 2 ^ v - 2 ^ u <= 4) : 2 ^ u <= 4 := by
  have huv : u < v := nat_pow_lt_imp_lt (show 1 < 2 by omega) (by omega)
  match u with
  | 0 => simp
  | 1 => decide
  | 2 => decide
  | u' + 3 =>
    exfalso
    have hu8 : 2 ^ (u' + 3) = 8 * 2 ^ u' := by
      have : 2 ^ (u' + 3) = 2 ^ u' * 2 ^ 3 := Nat.pow_add 2 u' 3
      have h8 : 2 ^ 3 = 8 := by decide
      rw [this, h8, Nat.mul_comm]
    have hv_split : v = (v - 3) + 3 := by omega
    have hv8 : 2 ^ v = 8 * 2 ^ (v - 3) := by
      conv => lhs; rw [hv_split]
      have : 2 ^ ((v - 3) + 3) = 2 ^ (v - 3) * 2 ^ 3 := Nat.pow_add 2 (v - 3) 3
      have h8 : 2 ^ 3 = 8 := by decide
      rw [this, h8, Nat.mul_comm]
    rw [hu8, hv8] at h1 h4
    omega

private theorem int_dvd_mul_congr {p a b c d : Int}
    (hac : p ∣ a - c) (hbd : p ∣ b - d) : p ∣ a * b - c * d := by
  have heq : a * b - c * d = (a - c) * b + c * (b - d) := by
    rw [Int.sub_mul, Int.mul_sub]
    omega
  rw [heq]
  rcases hac with ⟨k, hk⟩
  rcases hbd with ⟨m, hm⟩
  refine ⟨k * b + c * m, ?_⟩
  rw [hk, hm]
  grind

private def cprod (c : Int) (r : Nat) : Nat -> Int
  | 0 => (r : Int)
  | k + 1 => cprod c r k * ((r : Int) - c * ((k + 1 : Nat) : Int))

private theorem c_pow_prodRange_congr {p j r : Nat} (c : Int)
    (hrj : r <= j) (k : Nat) (hkr : k <= r)
    (hc : (p : Int) ∣ c * (j : Int) - (r : Int)) :
    (p : Int) ∣ c ^ (k + 1) * (prodRange j k : Int) - cprod c r k := by
  induction k with
  | zero =>
    simpa [prodRange, cprod, Int.pow_succ] using hc
  | succ k ih =>
    have hkr' : k <= r := by omega
    have ihk := ih hkr'
    have hk1j : k + 1 <= j := by omega
    have hsub : ((j - (k + 1) : Nat) : Int) = (j : Int) - ((k + 1 : Nat) : Int) :=
      Int.ofNat_sub hk1j
    have hlin : (p : Int) ∣ c * ((j - (k + 1) : Nat) : Int) - ((r : Int) - c * ((k + 1 : Nat) : Int)) := by
      rw [hsub]
      have heq : c * ((j : Int) - ((k + 1 : Nat) : Int)) - ((r : Int) - c * ((k + 1 : Nat) : Int)) =
          c * (j : Int) - (r : Int) := by
        rw [Int.mul_sub]
        omega
      rw [heq]
      exact hc
    have hmul := int_dvd_mul_congr ihk hlin
    have hpr : (prodRange j (k + 1) : Int) = (prodRange j k : Int) * ((j - (k + 1) : Nat) : Int) := by
      simp only [prodRange, Int.natCast_mul]
    have hlhs : c ^ (k + 2) * (prodRange j (k + 1) : Int) =
        (c ^ (k + 1) * (prodRange j k : Int)) * (c * ((j - (k + 1) : Nat) : Int)) := by
      rw [hpr, Int.pow_succ]
      have hcomm : c ^ (k + 1) * c * ((prodRange j k : Int) * ((j - (k + 1) : Nat) : Int)) =
          (c ^ (k + 1) * (prodRange j k : Int)) * (c * ((j - (k + 1) : Nat) : Int)) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      exact hcomm
    simpa [cprod, hlhs] using hmul

private theorem dvd_cprod_abs_of_linear {p j r cval : Nat}
    (hrj : r <= j) (hrcj : r <= cval * j)
    (hm : p ∣ cval * j - r) (hprod : p ∣ prodRange j r) :
    p ∣ (cprod (cval : Int) r r).natAbs := by
  have hlin : (p : Int) ∣ (cval : Int) * (j : Int) - (r : Int) := by
    have hcast : ((cval * j - r : Nat) : Int) = (cval : Int) * (j : Int) - (r : Int) := by
      rw [Int.ofNat_sub hrcj, Int.natCast_mul]
    rw [← hcast]
    exact Int.ofNat_dvd.mpr hm
  have hcongr := c_pow_prodRange_congr (p := p) (j := j) (r := r) (cval : Int) hrj r (Nat.le_refl r) hlin
  have hdvdProd : (p : Int) ∣ (cval : Int) ^ (r + 1) * (prodRange j r : Int) := by
    rcases hprod with ⟨q, hq⟩
    refine ⟨(cval : Int) ^ (r + 1) * (q : Int), ?_⟩
    rw [hq, Int.natCast_mul]
    grind
  have hcprod : (p : Int) ∣ cprod (cval : Int) r r := by
    have hsub := Int.dvd_sub hdvdProd hcongr
    have heq : (cval : Int) ^ (r + 1) * (prodRange j r : Int) -
        ((cval : Int) ^ (r + 1) * (prodRange j r : Int) - cprod (cval : Int) r r) =
        cprod (cval : Int) r r := by omega
    rw [heq] at hsub
    exact hsub
  exact Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hcprod)

private theorem no_ge11_prime_2j (j : Nat) (hj : 9 <= j)
    (hT1 : ∀ p r : Nat, 11 <= p -> IsPrime p -> r <= 7 -> p ∣ 2 * j - r -> p ∣ prodRange j r) :
    ∀ r, (r = 1 \/ r = 3 \/ r = 5 \/ r = 7) -> IsSmooth357 (2 * j - r) := by
  intro r hr
  have hr7 : r <= 7 := by rcases hr with rfl | rfl | rfl | rfl <;> omega
  have hrj : r <= j := by omega
  have h2j : r <= 2 * j := by omega
  refine ⟨by omega, ?_, fun p hp11 hp hpd => ?_⟩
  · rcases hr with rfl | rfl | rfl | rfl <;> omega
  · have hprod := hT1 p r hp11 hp hr7 hpd
    have hdabs := dvd_cprod_abs_of_linear hrj h2j hpd hprod
    rcases hr with rfl | rfl | rfl | rfl
    · have hc : (cprod 2 1 1).natAbs = 2 ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 := by decide
      exact no_ge11_prime_dvd_const hp11 hp hc hdabs
    · have hc : (cprod 2 3 3).natAbs = 2 ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 := by decide
      exact no_ge11_prime_dvd_const hp11 hp hc hdabs
    · have hc : (cprod 2 5 5).natAbs = 2 ^ 0 * 3 ^ 2 * 5 ^ 2 * 7 ^ 0 := by decide
      exact no_ge11_prime_dvd_const hp11 hp hc hdabs
    · have hc : (cprod 2 7 7).natAbs = 2 ^ 0 * 3 ^ 2 * 5 ^ 2 * 7 ^ 2 := by decide
      exact no_ge11_prime_dvd_const hp11 hp hc hdabs

private theorem no_ge11_prime_3j (j : Nat) (hj : 9 <= j)
    (hT1 : ∀ p r : Nat, 11 <= p -> IsPrime p -> r <= 7 -> p ∣ 3 * j - r -> p ∣ prodRange j r) :
    ∀ r, (r = 1 \/ r = 2 \/ r = 4 \/ r = 5) -> IsSmooth257 (3 * j - r) := by
  intro r hr
  have hr7 : r <= 7 := by rcases hr with rfl | rfl | rfl | rfl <;> omega
  have hrj : r <= j := by omega
  have h3j : r <= 3 * j := by omega
  refine ⟨by omega, ?_, fun p hp11 hp hpd => ?_⟩
  · rcases hr with rfl | rfl | rfl | rfl <;> omega
  · have hprod := hT1 p r hp11 hp hr7 hpd
    have hdabs := dvd_cprod_abs_of_linear hrj h3j hpd hprod
    rcases hr with rfl | rfl | rfl | rfl
    · have hc : (cprod 3 1 1).natAbs = 2 ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 := by decide
      exact no_ge11_prime_dvd_const hp11 hp hc hdabs
    · have hc : (cprod 3 2 2).natAbs = 2 ^ 3 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 := by decide
      exact no_ge11_prime_dvd_const hp11 hp hc hdabs
    · have hc : (cprod 3 4 4).natAbs = 2 ^ 6 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 := by decide
      exact no_ge11_prime_dvd_const hp11 hp hc hdabs
    · have hc : (cprod 3 5 5).natAbs = 2 ^ 4 * 3 ^ 0 * 5 ^ 2 * 7 ^ 1 := by decide
      exact no_ge11_prime_dvd_const hp11 hp hc hdabs

private theorem smooth357_pow3_of_coprime57 (n : Nat) (hs : IsSmooth357 n)
    (h5 : n % 5 != 0) (h7 : n % 7 != 0) : ∃ b : Nat, n = 3 ^ b := by
  rcases smooth357_pow n hs with ⟨b, c, d, heq⟩
  have hc0 : c = 0 := by
    by_cases hc : c = 0
    · exact hc
    · exfalso
      have h5dvd : 5 ∣ n := by
        have hc1 : c = (c - 1) + 1 := by omega
        refine ⟨3 ^ b * 5 ^ (c - 1) * 7 ^ d, ?_⟩
        rw [heq, hc1, Nat.pow_succ]; grind
      rcases h5dvd with ⟨k, hk⟩
      have : n % 5 = 0 := by omega
      simp_all
  have hd0 : d = 0 := by
    by_cases hd : d = 0
    · exact hd
    · exfalso
      have h7dvd : 7 ∣ n := by
        have hd1 : d = (d - 1) + 1 := by omega
        refine ⟨3 ^ b * 5 ^ c * 7 ^ (d - 1), ?_⟩
        rw [heq, hd1, Nat.pow_succ]; grind
      rcases h7dvd with ⟨k, hk⟩
      have : n % 7 = 0 := by omega
      simp_all
  subst hc0; subst hd0
  exact ⟨b, by simpa using heq⟩

private theorem smooth257_pow2_of_coprime57 (n : Nat) (hs : IsSmooth257 n)
    (h5 : n % 5 != 0) (h7 : n % 7 != 0) : ∃ a : Nat, n = 2 ^ a := by
  rcases smooth257_pow n hs with ⟨a, c, d, heq⟩
  have hc0 : c = 0 := by
    by_cases hc : c = 0
    · exact hc
    · exfalso
      have h5dvd : 5 ∣ n := by
        have hc1 : c = (c - 1) + 1 := by omega
        refine ⟨2 ^ a * 5 ^ (c - 1) * 7 ^ d, ?_⟩
        rw [heq, hc1, Nat.pow_succ]; grind
      rcases h5dvd with ⟨k, hk⟩
      have : n % 5 = 0 := by omega
      simp_all
  have hd0 : d = 0 := by
    by_cases hd : d = 0
    · exact hd
    · exfalso
      have h7dvd : 7 ∣ n := by
        have hd1 : d = (d - 1) + 1 := by omega
        refine ⟨2 ^ a * 5 ^ c * 7 ^ (d - 1), ?_⟩
        rw [heq, hd1, Nat.pow_succ]; grind
      rcases h7dvd with ⟨k, hk⟩
      have : n % 7 = 0 := by omega
      simp_all
  subst hc0; subst hd0
  exact ⟨a, by simpa using heq⟩

private def bNat : Bool -> Nat
  | false => 0
  | true => 1

private theorem bool_pair_of_at_most_one (b1 b2 b3 b4 c1 c2 c3 c4 : Bool)
    (hb : bNat b1 + bNat b2 + bNat b3 + bNat b4 <= 1)
    (hc : bNat c1 + bNat c2 + bNat c3 + bNat c4 <= 1) :
    ((b1 || c1) = false /\ (b2 || c2) = false) \/
    ((b1 || c1) = false /\ (b3 || c3) = false) \/
    ((b1 || c1) = false /\ (b4 || c4) = false) \/
    ((b2 || c2) = false /\ (b3 || c3) = false) \/
    ((b2 || c2) = false /\ (b4 || c4) = false) \/
    ((b3 || c3) = false /\ (b4 || c4) = false) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;>
  revert hb hc <;> decide

private theorem bNat_sum_le_1_of_pairwise {p1 p2 p3 p4 : Bool}
    (h12 : ¬ (p1 = true /\ p2 = true))
    (h13 : ¬ (p1 = true /\ p3 = true))
    (h14 : ¬ (p1 = true /\ p4 = true))
    (h23 : ¬ (p2 = true /\ p3 = true))
    (h24 : ¬ (p2 = true /\ p4 = true))
    (h34 : ¬ (p3 = true /\ p4 = true)) :
    bNat p1 + bNat p2 + bNat p3 + bNat p4 <= 1 := by
  cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;>
  simp_all [bNat]

theorem i8_no_2j_smooth_core (j : Nat) (hj : 9 <= j)
    (hs1 : IsSmooth357 (2 * j - 1))
    (hs3 : IsSmooth357 (2 * j - 3))
    (hs5 : IsSmooth357 (2 * j - 5))
    (hs7 : IsSmooth357 (2 * j - 7)) : False := by
  let x1 := 2 * j - 7
  let x2 := 2 * j - 5
  let x3 := 2 * j - 3
  let x4 := 2 * j - 1
  have hb5 := bNat_sum_le_1_of_pairwise
    (p1 := (x1 % 5 == 0)) (p2 := (x2 % 5 == 0)) (p3 := (x3 % 5 == 0)) (p4 := (x4 % 5 == 0))
    (by simp [x1, x2]; omega) (by simp [x1, x3]; omega) (by simp [x1, x4]; omega)
    (by simp [x2, x3]; omega) (by simp [x2, x4]; omega) (by simp [x3, x4]; omega)
  have hb7 := bNat_sum_le_1_of_pairwise
    (p1 := (x1 % 7 == 0)) (p2 := (x2 % 7 == 0)) (p3 := (x3 % 7 == 0)) (p4 := (x4 % 7 == 0))
    (by simp [x1, x2]; omega) (by simp [x1, x3]; omega) (by simp [x1, x4]; omega)
    (by simp [x2, x3]; omega) (by simp [x2, x4]; omega) (by simp [x3, x4]; omega)
  have checkPair : ∀ u v : Nat, IsSmooth357 u -> IsSmooth357 v ->
      11 <= u -> u < v -> v - u = 2 \/ v - u = 4 \/ v - u = 6 ->
      (u % 5 == 0 || u % 7 == 0) = false ->
      (v % 5 == 0 || v % 7 == 0) = false -> False := by
    intro u v hsu hsv hu11 huv hdiff hu hv
    have hu5 : (u % 5 != 0) = true := by simp_all
    have hu7 : (u % 7 != 0) = true := by simp_all
    have hv5 : (v % 5 != 0) = true := by simp_all
    have hv7 : (v % 7 != 0) = true := by simp_all
    rcases smooth357_pow3_of_coprime57 u hsu hu5 hu7 with ⟨bu, rfl⟩
    rcases smooth357_pow3_of_coprime57 v hsv hv5 hv7 with ⟨bv, rfl⟩
    rcases hdiff with h2 | h4 | h6
    · have h1 := pow3_diff_2_or_4 bu bv (Or.inl h2)
      omega
    · have h1 := pow3_diff_2_or_4 bu bv (Or.inr h4)
      omega
    · have h1 := pow3_diff_6 bu bv h6
      rcases h1 with ⟨rfl, rfl⟩
      have : 3 ^ 1 = 3 := by decide
      omega
  rcases bool_pair_of_at_most_one _ _ _ _ _ _ _ _ hb5 hb7 with
    ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h1, h4⟩ | ⟨h2, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h4⟩
  · exact checkPair x1 x2 hs7 hs5 (by omega) (by omega) (Or.inl (by omega)) h1 h2
  · exact checkPair x1 x3 hs7 hs3 (by omega) (by omega) (Or.inr (Or.inl (by omega))) h1 h3
  · exact checkPair x1 x4 hs7 hs1 (by omega) (by omega) (Or.inr (Or.inr (by omega))) h1 h4
  · exact checkPair x2 x3 hs5 hs3 (by omega) (by omega) (Or.inl (by omega)) h2 h3
  · exact checkPair x2 x4 hs5 hs1 (by omega) (by omega) (Or.inr (Or.inl (by omega))) h2 h4
  · exact checkPair x3 x4 hs3 hs1 (by omega) (by omega) (Or.inl (by omega)) h3 h4

theorem thm9b_i8_no_2j (j : Nat) (hj : 9 <= j)
    (hT1 : ∀ p r : Nat, 11 <= p -> IsPrime p -> r <= 7 -> p ∣ 2 * j - r -> p ∣ prodRange j r) :
    False := by
  have h := no_ge11_prime_2j j hj hT1
  exact i8_no_2j_smooth_core j hj
    (h 1 (Or.inl rfl))
    (h 3 (Or.inr (Or.inl rfl)))
    (h 5 (Or.inr (Or.inr (Or.inl rfl))))
    (h 7 (Or.inr (Or.inr (Or.inr rfl))))

theorem i8_no_3j_smooth_core (j : Nat) (hj : 9 <= j)
    (hs1 : IsSmooth257 (3 * j - 1))
    (hs2 : IsSmooth257 (3 * j - 2))
    (hs4 : IsSmooth257 (3 * j - 4))
    (hs5 : IsSmooth257 (3 * j - 5)) : False := by
  let y1 := 3 * j - 5
  let y2 := 3 * j - 4
  let y3 := 3 * j - 2
  let y4 := 3 * j - 1
  have hb5 := bNat_sum_le_1_of_pairwise
    (p1 := (y1 % 5 == 0)) (p2 := (y2 % 5 == 0)) (p3 := (y3 % 5 == 0)) (p4 := (y4 % 5 == 0))
    (by simp [y1, y2]; omega) (by simp [y1, y3]; omega) (by simp [y1, y4]; omega)
    (by simp [y2, y3]; omega) (by simp [y2, y4]; omega) (by simp [y3, y4]; omega)
  have hb7 := bNat_sum_le_1_of_pairwise
    (p1 := (y1 % 7 == 0)) (p2 := (y2 % 7 == 0)) (p3 := (y3 % 7 == 0)) (p4 := (y4 % 7 == 0))
    (by simp [y1, y2]; omega) (by simp [y1, y3]; omega) (by simp [y1, y4]; omega)
    (by simp [y2, y3]; omega) (by simp [y2, y4]; omega) (by simp [y3, y4]; omega)
  have checkPair : ∀ u v : Nat, IsSmooth257 u -> IsSmooth257 v ->
      22 <= u -> u < v -> v - u <= 4 ->
      (u % 5 == 0 || u % 7 == 0) = false ->
      (v % 5 == 0 || v % 7 == 0) = false -> False := by
    intro u v hsu hsv hu22 huv hle hu hv
    have hu5 : (u % 5 != 0) = true := by simp_all
    have hu7 : (u % 7 != 0) = true := by simp_all
    have hv5 : (v % 5 != 0) = true := by simp_all
    have hv7 : (v % 7 != 0) = true := by simp_all
    rcases smooth257_pow2_of_coprime57 u hsu hu5 hu7 with ⟨au, rfl⟩
    rcases smooth257_pow2_of_coprime57 v hsv hv5 hv7 with ⟨av, rfl⟩
    have h4 := pow2_diff_le_4 au av (by omega) hle
    omega
  rcases bool_pair_of_at_most_one _ _ _ _ _ _ _ _ hb5 hb7 with
    ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h1, h4⟩ | ⟨h2, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h4⟩
  · exact checkPair y1 y2 hs5 hs4 (by omega) (by omega) (by omega) h1 h2
  · exact checkPair y1 y3 hs5 hs2 (by omega) (by omega) (by omega) h1 h3
  · exact checkPair y1 y4 hs5 hs1 (by omega) (by omega) (by omega) h1 h4
  · exact checkPair y2 y3 hs4 hs2 (by omega) (by omega) (by omega) h2 h3
  · exact checkPair y2 y4 hs4 hs1 (by omega) (by omega) (by omega) h2 h4
  · exact checkPair y3 y4 hs2 hs1 (by omega) (by omega) (by omega) h3 h4

theorem thm9b_i8_no_3j (j : Nat) (hj : 9 <= j)
    (hT1 : ∀ p r : Nat, 11 <= p -> IsPrime p -> r <= 7 -> p ∣ 3 * j - r -> p ∣ prodRange j r) :
    False := by
  have h := no_ge11_prime_3j j hj hT1
  exact i8_no_3j_smooth_core j hj
    (h 1 (Or.inl rfl))
    (h 2 (Or.inr (Or.inl rfl)))
    (h 4 (Or.inr (Or.inr (Or.inl rfl))))
    (h 5 (Or.inr (Or.inr (Or.inr rfl))))

end Erdos699R06
