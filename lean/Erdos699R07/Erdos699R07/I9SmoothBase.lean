/-
  Erdos699R07/I9SmoothBase.lean
  Pure Lean 4 (Init-only, zero Mathlib, zero grind) shared foundations for Theorem 10B:
  - `{3,5,7}`-smooth and `{2,5,7}`-smooth prime-power decompositions
  - Exact polynomial division congruences (`dvd_cprod_abs_of_linear`)
  - Small exponent-difference lemmas for powers of 2 and 3
-/

import Erdos699R07.PrimeCore

namespace Erdos699R07

private theorem prime_dvd_pow {p q e : Nat} (hp : IsPrime p) (hd : p ∣ q ^ e) : p ∣ q := by
  induction e with
  | zero => simp at hd; have := hp.1; omega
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
  · have := nat_pow_le_of_le ha (show n <= m by omega); omega

theorem pow_pred_mul {q e : Nat} (he : e ≠ 0) : q ^ e = q * q ^ (e - 1) := by
  have h : e = (e - 1) + 1 := by omega
  conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]

theorem pow3_diff_6 (u v : Nat) (h : 3 ^ v - 3 ^ u = 6) : u = 1 /\ v = 2 := by
  have huv : u < v := nat_pow_lt_imp_lt (show 1 < 3 by omega) (by omega)
  match u with
  | 0 =>
    have hv : 3 ^ v = 7 := by simp at h; omega
    match v with
    | 0 | 1 => simp at hv
    | v' + 2 =>
      have := nat_pow_le_of_le (show 1 < 3 by omega) (show 2 <= v' + 2 by omega)
      have h9 : 3 ^ 2 = 9 := by decide
      omega
  | 1 =>
    have h31 : 3 ^ 1 = 3 := by decide
    have hv : 3 ^ v = 9 := by omega
    match v with
    | 0 | 1 => simp at hv
    | 2 => exact ⟨rfl, rfl⟩
    | v' + 3 =>
      have := nat_pow_le_of_le (show 1 < 3 by omega) (show 3 <= v' + 3 by omega)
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
    rcases hu3 with ⟨a, ha⟩; rcases hv3 with ⟨b, hb⟩
    rcases h with h2 | h4 <;> omega

theorem pow2_diff_le_4 (u v : Nat)
    (h1 : 1 <= 2 ^ v - 2 ^ u) (h4 : 2 ^ v - 2 ^ u <= 4) : 2 ^ u <= 4 := by
  have huv : u < v := nat_pow_lt_imp_lt (show 1 < 2 by omega) (by omega)
  match u with
  | 0 => simp
  | 1 | 2 => decide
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

private theorem prime_lt_11_cases (p : Nat) (hp : IsPrime p) (hlt : p < 11) :
    p = 2 \/ p = 3 \/ p = 5 \/ p = 7 := by
  have hcheck : isPrimeNat p = true := isPrimeNat_complete p hp
  match p with
  | 0 | 1 | 4 | 6 | 8 | 9 | 10 => exfalso; revert hcheck; decide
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
      rcases (exists_prime_factor_aux n n (Nat.le_refl n) hn2).1 with ⟨r, hrp, hrn⟩
      have hr_lt : r < 11 := by
        by_cases h11 : 11 <= r
        · exact False.elim (hs.2 r h11 hrp hrn)
        · omega
      rcases hrn with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        by_cases hq0 : q = 0
        · subst hq0; simp at hq; have := hs.1; omega
        · omega
      have hq_lt : q < n := by
        have hr2 : 2 <= r := hrp.1
        have := Nat.mul_le_mul_right q hr2
        omega
      have hq_sm : IsSmooth2357 q := by
        refine ⟨hq_pos, fun p hp11 hpp hpdvd => ?_⟩
        exact hs.2 p hp11 hpp (Nat.dvd_trans hpdvd ⟨r, by rw [hq, Nat.mul_comm]⟩)
      rcases ih q (by omega) hq_sm with ⟨a, b, c, d, hq_eq⟩
      rcases prime_lt_11_cases r hrp hr_lt with rfl | rfl | rfl | rfl
      · refine ⟨a + 1, b, c, d, ?_⟩; rw [hq, hq_eq, Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm]
      · refine ⟨a, b + 1, c, d, ?_⟩; rw [hq, hq_eq, Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      · refine ⟨a, b, c + 1, d, ?_⟩; rw [hq, hq_eq, Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      · refine ⟨a, b, c, d + 1, ?_⟩; rw [hq, hq_eq, Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem smooth357_pow (n : Nat) (hs : IsSmooth357 n) :
    ∃ b c d : Nat, n = 3 ^ b * 5 ^ c * 7 ^ d := by
  have hs2 : IsSmooth2357 n := ⟨hs.1, hs.2.2⟩
  rcases smooth2357_pow_aux n n (Nat.le_refl n) hs2 with ⟨a, b, c, d, heq⟩
  have ha0 : a = 0 := by
    by_cases ha : a = 0
    · exact ha
    · exfalso; apply hs.2.1
      refine ⟨2 ^ (a - 1) * 3 ^ b * 5 ^ c * 7 ^ d, ?_⟩
      rw [heq, pow_pred_mul ha]; simp only [Nat.mul_assoc]
  subst ha0; exact ⟨b, c, d, by simpa using heq⟩

theorem smooth257_pow (n : Nat) (hs : IsSmooth257 n) :
    ∃ a c d : Nat, n = 2 ^ a * 5 ^ c * 7 ^ d := by
  have hs2 : IsSmooth2357 n := ⟨hs.1, hs.2.2⟩
  rcases smooth2357_pow_aux n n (Nat.le_refl n) hs2 with ⟨a, b, c, d, heq⟩
  have hb0 : b = 0 := by
    by_cases hb : b = 0
    · exact hb
    · exfalso; apply hs.2.1
      refine ⟨2 ^ a * 3 ^ (b - 1) * 5 ^ c * 7 ^ d, ?_⟩
      rw [heq, pow_pred_mul hb]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
  subst hb0; exact ⟨a, c, d, by simpa using heq⟩

theorem smooth357_pow_only3 (n : Nat) (hs : IsSmooth357 n)
    (h5 : n % 5 ≠ 0) (h7 : n % 7 ≠ 0) : ∃ b : Nat, n = 3 ^ b := by
  rcases smooth357_pow n hs with ⟨b, c, d, heq⟩
  have hc0 : c = 0 := by
    by_cases hc : c = 0
    · exact hc
    · exfalso; apply h5
      have ⟨k, hk⟩ : 5 ∣ n := ⟨3 ^ b * 5 ^ (c - 1) * 7 ^ d, by rw [heq, pow_pred_mul hc]; simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩
      omega
  have hd0 : d = 0 := by
    by_cases hd : d = 0
    · exact hd
    · exfalso; apply h7
      have ⟨k, hk⟩ : 7 ∣ n := ⟨3 ^ b * 5 ^ c * 7 ^ (d - 1), by rw [heq, pow_pred_mul hd]; simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩
      omega
  subst hc0; subst hd0; exact ⟨b, by simpa using heq⟩

theorem smooth357_pow_only5 (n : Nat) (hs : IsSmooth357 n)
    (h3 : n % 3 ≠ 0) (h7 : n % 7 ≠ 0) : ∃ c : Nat, n = 5 ^ c := by
  rcases smooth357_pow n hs with ⟨b, c, d, heq⟩
  have hb0 : b = 0 := by
    by_cases hb : b = 0
    · exact hb
    · exfalso; apply h3
      have ⟨k, hk⟩ : 3 ∣ n := ⟨3 ^ (b - 1) * 5 ^ c * 7 ^ d, by rw [heq, pow_pred_mul hb]; simp only [Nat.mul_assoc]⟩
      omega
  have hd0 : d = 0 := by
    by_cases hd : d = 0
    · exact hd
    · exfalso; apply h7
      have ⟨k, hk⟩ : 7 ∣ n := ⟨3 ^ b * 5 ^ c * 7 ^ (d - 1), by rw [heq, pow_pred_mul hd]; simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩
      omega
  subst hb0; subst hd0; exact ⟨c, by simpa using heq⟩

theorem smooth357_pow_only7 (n : Nat) (hs : IsSmooth357 n)
    (h3 : n % 3 ≠ 0) (h5 : n % 5 ≠ 0) : ∃ d : Nat, n = 7 ^ d := by
  rcases smooth357_pow n hs with ⟨b, c, d, heq⟩
  have hb0 : b = 0 := by
    by_cases hb : b = 0
    · exact hb
    · exfalso; apply h3
      have ⟨k, hk⟩ : 3 ∣ n := ⟨3 ^ (b - 1) * 5 ^ c * 7 ^ d, by rw [heq, pow_pred_mul hb]; simp only [Nat.mul_assoc]⟩
      omega
  have hc0 : c = 0 := by
    by_cases hc : c = 0
    · exact hc
    · exfalso; apply h5
      have ⟨k, hk⟩ : 5 ∣ n := ⟨3 ^ b * 5 ^ (c - 1) * 7 ^ d, by rw [heq, pow_pred_mul hc]; simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩
      omega
  subst hb0; subst hc0; exact ⟨d, by simpa using heq⟩

theorem smooth257_pow_only2 (n : Nat) (hs : IsSmooth257 n)
    (h5 : n % 5 ≠ 0) (h7 : n % 7 ≠ 0) : ∃ a : Nat, n = 2 ^ a := by
  rcases smooth257_pow n hs with ⟨a, c, d, heq⟩
  have hc0 : c = 0 := by
    by_cases hc : c = 0
    · exact hc
    · exfalso; apply h5
      have ⟨k, hk⟩ : 5 ∣ n := ⟨2 ^ a * 5 ^ (c - 1) * 7 ^ d, by rw [heq, pow_pred_mul hc]; simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩
      omega
  have hd0 : d = 0 := by
    by_cases hd : d = 0
    · exact hd
    · exfalso; apply h7
      have ⟨k, hk⟩ : 7 ∣ n := ⟨2 ^ a * 5 ^ c * 7 ^ (d - 1), by rw [heq, pow_pred_mul hd]; simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩
      omega
  subst hc0; subst hd0; exact ⟨a, by simpa using heq⟩

theorem no_ge11_prime_dvd_const {p k a b c d : Nat}
    (hp11 : 11 <= p) (hp : IsPrime p) (hk : k = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d)
    (hd : p ∣ k) : False := by
  rw [hk] at hd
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

private theorem int_dvd_mul_congr {p a b c d : Int}
    (hac : p ∣ a - c) (hbd : p ∣ b - d) : p ∣ a * b - c * d := by
  have heq : a * b - c * d = (a - c) * b + c * (b - d) := by rw [Int.sub_mul, Int.mul_sub]; omega
  rw [heq]; rcases hac with ⟨k, hk⟩; rcases hbd with ⟨m, hm⟩
  refine ⟨k * b + c * m, ?_⟩; rw [hk, hm]; simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm]

def cprod (c : Int) (r : Nat) : Nat -> Int
  | 0 => (r : Int)
  | k + 1 => cprod c r k * ((r : Int) - c * ((k + 1 : Nat) : Int))

private theorem c_pow_prodRange_congr {p j r : Nat} (c : Int)
    (hrj : r <= j) (k : Nat) (hkr : k <= r)
    (hc : (p : Int) ∣ c * (j : Int) - (r : Int)) :
    (p : Int) ∣ c ^ (k + 1) * (prodRange j k : Int) - cprod c r k := by
  induction k with
  | zero => simpa [prodRange, cprod, Int.pow_succ] using hc
  | succ k ih =>
    have ihk := ih (by omega)
    have hsub : ((j - (k + 1) : Nat) : Int) = (j : Int) - ((k + 1 : Nat) : Int) :=
      Int.ofNat_sub (by omega)
    have hlin : (p : Int) ∣ c * ((j - (k + 1) : Nat) : Int) - ((r : Int) - c * ((k + 1 : Nat) : Int)) := by
      rw [hsub]
      have heq : c * ((j : Int) - ((k + 1 : Nat) : Int)) - ((r : Int) - c * ((k + 1 : Nat) : Int)) =
          c * (j : Int) - (r : Int) := by rw [Int.mul_sub]; omega
      rw [heq]; exact hc
    have hmul := int_dvd_mul_congr ihk hlin
    have hpr : (prodRange j (k + 1) : Int) = (prodRange j k : Int) * ((j - (k + 1) : Nat) : Int) := by
      simp only [prodRange, Int.natCast_mul]
    have hlhs : c ^ (k + 2) * (prodRange j (k + 1) : Int) =
        (c ^ (k + 1) * (prodRange j k : Int)) * (c * ((j - (k + 1) : Nat) : Int)) := by
      rw [hpr, Int.pow_succ]
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    simpa [cprod, hlhs] using hmul

theorem dvd_cprod_abs_of_linear {p j r cval : Nat}
    (hrj : r <= j) (hrcj : r <= cval * j)
    (hm : p ∣ cval * j - r) (hprod : p ∣ prodRange j r) :
    p ∣ (cprod (cval : Int) r r).natAbs := by
  have hlin : (p : Int) ∣ (cval : Int) * (j : Int) - (r : Int) := by
    have hcast : ((cval * j - r : Nat) : Int) = (cval : Int) * (j : Int) - (r : Int) := by
      rw [Int.ofNat_sub hrcj, Int.natCast_mul]
    rw [← hcast]; exact Int.ofNat_dvd.mpr hm
  have hcongr := c_pow_prodRange_congr (p := p) (j := j) (r := r) (cval : Int) hrj r (Nat.le_refl r) hlin
  have hdvdProd : (p : Int) ∣ (cval : Int) ^ (r + 1) * (prodRange j r : Int) := by
    rcases hprod with ⟨q, hq⟩
    refine ⟨(cval : Int) ^ (r + 1) * (q : Int), ?_⟩
    rw [hq, Int.natCast_mul]; simp only [Int.mul_left_comm]
  have hcprod : (p : Int) ∣ cprod (cval : Int) r r := by
    have hsub := Int.dvd_sub hdvdProd hcongr
    have heq : (cval : Int) ^ (r + 1) * (prodRange j r : Int) -
        ((cval : Int) ^ (r + 1) * (prodRange j r : Int) - cprod (cval : Int) r r) =
        cprod (cval : Int) r r := by omega
    rw [heq] at hsub; exact hsub
  exact Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hcprod)

def bNat : Bool -> Nat | false => 0 | true => 1

private theorem bNat_or_ge_1 {b c : Bool} (h : ¬ (b || c) = false) : 1 <= bNat b + bNat c := by
  cases b <;> cases c <;> simp_all [bNat]

theorem bool_pair_of_at_most_one (b1 b2 b3 b4 c1 c2 c3 c4 : Bool)
    (hb : bNat b1 + bNat b2 + bNat b3 + bNat b4 <= 1)
    (hc : bNat c1 + bNat c2 + bNat c3 + bNat c4 <= 1) :
    ((b1 || c1) = false /\ (b2 || c2) = false) \/
    ((b1 || c1) = false /\ (b3 || c3) = false) \/
    ((b1 || c1) = false /\ (b4 || c4) = false) \/
    ((b2 || c2) = false /\ (b3 || c3) = false) \/
    ((b2 || c2) = false /\ (b4 || c4) = false) \/
    ((b3 || c3) = false /\ (b4 || c4) = false) := by
  by_cases h1 : (b1 || c1) = false
  · by_cases h2 : (b2 || c2) = false
    · exact Or.inl ⟨h1, h2⟩
    · by_cases h3 : (b3 || c3) = false
      · exact Or.inr (Or.inl ⟨h1, h3⟩)
      · by_cases h4 : (b4 || c4) = false
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h4⟩))
        · have := bNat_or_ge_1 h2; have := bNat_or_ge_1 h3; have := bNat_or_ge_1 h4; omega
  · by_cases h2 : (b2 || c2) = false
    · by_cases h3 : (b3 || c3) = false
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3⟩)))
      · by_cases h4 : (b4 || c4) = false
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h4⟩))))
        · have := bNat_or_ge_1 h1; have := bNat_or_ge_1 h3; have := bNat_or_ge_1 h4; omega
    · by_cases h3 : (b3 || c3) = false
      · by_cases h4 : (b4 || c4) = false
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, h4⟩))))
        · have := bNat_or_ge_1 h1; have := bNat_or_ge_1 h2; have := bNat_or_ge_1 h4; omega
      · have := bNat_or_ge_1 h1; have := bNat_or_ge_1 h2; have := bNat_or_ge_1 h3; omega

theorem bNat_sum_le_1_of_pairwise {p1 p2 p3 p4 : Bool}
    (h12 : ¬ (p1 = true /\ p2 = true)) (h13 : ¬ (p1 = true /\ p3 = true))
    (h14 : ¬ (p1 = true /\ p4 = true)) (h23 : ¬ (p2 = true /\ p3 = true))
    (h24 : ¬ (p2 = true /\ p4 = true)) (h34 : ¬ (p3 = true /\ p4 = true)) :
    bNat p1 + bNat p2 + bNat p3 + bNat p4 <= 1 := by
  cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> simp_all [bNat]

theorem not_both_mod_eq0 {a b d : Nat} (_hle : a <= b) (hne : (b - a) % d ≠ 0) :
    ¬ ((a % d == 0) = true /\ (b % d == 0) = true) := by
  intro ⟨ha, hb⟩
  have ha0 : a % d = 0 := beq_iff_eq.mp ha
  have hb0 : b % d = 0 := beq_iff_eq.mp hb
  have hdvd : d ∣ (b - a) := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hb0) (Nat.dvd_of_mod_eq_zero ha0)
  exact hne (Nat.mod_eq_zero_of_dvd hdvd)

end Erdos699R07
