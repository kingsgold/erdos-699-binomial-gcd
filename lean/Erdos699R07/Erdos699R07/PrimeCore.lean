/-
  Erdos699R07/PrimeCore.lean
  Pure Lean 4 (Init-only, zero Mathlib, zero grind) core library:
  - Primality definition `IsPrime`, prime-divides-product `isPrime_dvd_mul`
  - Smallest prime factor bound `exists_prime_factor_le_sqrt`
  - Computable `isPrimeNat` with soundness & completeness theorems
  - Smooth predicates `IsSmooth2357`, `IsSmooth357`, `IsSmooth257`, `prodRange`
  - `fact`, `pascalChoose`, and `pascalChoose_mul_fact`
-/

namespace Erdos699R07

def IsPrime (p : Nat) : Prop :=
  2 <= p /\ ∀ d : Nat, d ∣ p -> d = 1 \/ d = p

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

def isPrimeLoop (fuel n d : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeLoop fuel' n (d + 2)

def isPrimeNat (n : Nat) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else isPrimeLoop (n / 2 + 1) n 3

theorem exists_prime_factor_aux :
    ∀ B n : Nat, n <= B -> 2 <= n ->
      (∃ r, IsPrime r /\ r ∣ n) /\ (¬ IsPrime n -> ∃ r, IsPrime r /\ r ∣ n /\ r * r <= n) := by
  intro B
  induction B with
  | zero => intro n hn h2; omega
  | succ B' ih =>
    intro n hnB hn2
    by_cases hp : IsPrime n
    · constructor
      · exact ⟨n, hp, Nat.dvd_refl n⟩
      · intro hnp; exact False.elim (hnp hp)
    · have hex : ∃ d, d ∣ n /\ d ≠ 1 /\ d ≠ n := by
        unfold IsPrime at hp
        by_cases hd : ∃ d, d ∣ n /\ d ≠ 1 /\ d ≠ n
        · exact hd
        · exfalso
          apply hp
          refine ⟨hn2, fun d hdn => ?_⟩
          by_cases h1 : d = 1
          · exact Or.inl h1
          · by_cases h2 : d = n
            · exact Or.inr h2
            · exact False.elim (hd ⟨d, hdn, h1, h2⟩)
      rcases hex with ⟨d, ⟨k, hdk⟩, hd1, hdn⟩
      have hd_pos : 0 < d := by
        by_cases h0 : d = 0
        · subst h0; simp at hdk; omega
        · omega
      have hk_pos : 0 < k := by
        by_cases h0 : k = 0
        · subst h0; simp at hdk; omega
        · omega
      have hd_ge2 : 2 <= d := by omega
      have hk_ge2 : 2 <= k := by
        by_cases hk1 : k = 1
        · subst hk1; simp at hdk; exact False.elim (hdn hdk.symm)
        · omega
      have hd_lt : d < n := by
        have hle : d <= n := Nat.le_of_dvd (by omega) ⟨k, hdk⟩
        omega
      have hk_lt : k < n := by
        have hle : k <= n := Nat.le_of_dvd (by omega) ⟨d, by rw [Nat.mul_comm] at hdk; exact hdk⟩
        by_cases hkn : k = n
        · subst hkn
          have : 2 * k <= d * k := Nat.mul_le_mul_right k hd_ge2
          omega
        · omega
      have hmin : ∃ m, 2 <= m /\ m < n /\ m ∣ n /\ m * m <= n := by
        by_cases hdk_le : d <= k
        · refine ⟨d, hd_ge2, hd_lt, ⟨k, hdk⟩, ?_⟩
          have : d * d <= d * k := Nat.mul_le_mul_left d hdk_le
          omega
        · refine ⟨k, hk_ge2, hk_lt, ⟨d, by rw [Nat.mul_comm] at hdk; exact hdk⟩, ?_⟩
          have : k * k <= d * k := Nat.mul_le_mul_right k (by omega)
          omega
      rcases hmin with ⟨m, hm2, hmn, hmdvd, hmm⟩
      have ihm := (ih m (by omega) hm2).1
      rcases ihm with ⟨r, hrp, hrm⟩
      have hrn : r ∣ n := Nat.dvd_trans hrm hmdvd
      have hr_le : r <= m := Nat.le_of_dvd (by omega) hrm
      have hrr : r * r <= n := Nat.le_trans (Nat.mul_le_mul hr_le hr_le) hmm
      exact ⟨⟨r, hrp, hrn⟩, fun _ => ⟨r, hrp, hrn, hrr⟩⟩

theorem exists_prime_factor_le_sqrt (n : Nat) (hn : 2 <= n) (hnp : ¬ IsPrime n) :
    ∃ r, IsPrime r /\ r ∣ n /\ r * r <= n :=
  (exists_prime_factor_aux n n (Nat.le_refl n) hn).2 hnp

private theorem isPrimeLoop_sound (fuel n d : Nat) (hn2 : 2 <= n) (hn_odd : n % 2 = 1)
    (hd3 : 3 <= d) (hd_odd : d % 2 = 1)
    (hprev : ∀ k, 2 <= k -> k < d -> ¬ (k ∣ n))
    (hres : isPrimeLoop fuel n d = true) :
    IsPrime n := by
  induction fuel generalizing d with
  | zero => simp [isPrimeLoop] at hres
  | succ f ih =>
    unfold isPrimeLoop at hres
    split at hres
    · by_cases hp : IsPrime n
      · exact hp
      · exfalso
        rcases exists_prime_factor_le_sqrt n hn2 hp with ⟨r, hrp, hrn, hrr⟩
        have hr2 : 2 <= r := hrp.1
        have hrd : d <= r := by
          by_cases hlt : r < d
          · exact False.elim (hprev r hr2 hlt hrn)
          · omega
        have : d * d <= r * r := Nat.mul_le_mul hrd hrd
        omega
    · split at hres
      · simp at hres
      · rename_i hle hndvd
        have hnd : ¬ (d ∣ n) := by
          intro hdvd
          have : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [this] at hndvd
        have hprev' : ∀ k, 2 <= k -> k < d + 2 -> ¬ (k ∣ n) := by
          intro k hk2 hkd hkn
          by_cases hklt : k < d
          · exact hprev k hk2 hklt hkn
          · by_cases hkeq : k = d
            · subst hkeq; exact hnd hkn
            · have hkeq1 : k = d + 1 := by omega
              subst hkeq1
              have h2d : 2 ∣ d + 1 := ⟨(d + 1) / 2, by omega⟩
              have h2n : 2 ∣ n := Nat.dvd_trans h2d hkn
              omega
        exact ih (d + 2) (by omega) (by omega) hprev' hres

theorem isPrimeNat_sound (n : Nat) (h : isPrimeNat n = true) : IsPrime n := by
  unfold isPrimeNat at h
  split at h
  · simp at h
  · split at h
    · rename_i h2
      have heq : n = 2 := by simpa using h2
      subst heq
      refine ⟨by omega, fun d hd => ?_⟩
      have hdle : d <= 2 := Nat.le_of_dvd (by omega) hd
      match d with
      | 0 => simp at hd
      | 1 => left; rfl
      | 2 => right; rfl
      | _ + 3 => omega
    · split at h
      · simp at h
      · rename_i hn2 hne2 hneven
        have hn_odd : n % 2 = 1 := by simp at hneven; omega
        have hprev : ∀ k, 2 <= k -> k < 3 -> ¬ (k ∣ n) := by
          intro k hk2 hk3 hkn
          have hk2eq : k = 2 := by omega
          subst hk2eq
          omega
        exact isPrimeLoop_sound (n / 2 + 1) n 3 (by omega) hn_odd (by omega) (by omega) hprev h

private theorem isPrimeLoop_complete (fuel n d : Nat) (_hn3 : 3 <= n)
    (hd3 : 3 <= d) (hdle : d <= n) (hbound : n < d + 2 * fuel) (hp : IsPrime n) :
    isPrimeLoop fuel n d = true := by
  induction fuel generalizing d with
  | zero => omega
  | succ f ih =>
    unfold isPrimeLoop
    by_cases hgt : d * d > n
    · simp [hgt]
    · simp only [hgt, ↓reduceIte]
      have hdsq_le : d * d <= n := by omega
      have h3d : 3 * d <= d * d := Nat.mul_le_mul_right d hd3
      have hd2_le : d + 2 <= n := by omega
      by_cases hdvd : n % d = 0
      · exfalso
        have hd_dvd : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
        rcases hp.2 d hd_dvd with h1 | hn <;> omega
      · have hb : (n % d == 0) = false := by cases hc : (n % d == 0) <;> simp_all
        simp only [hb]
        exact ih (d + 2) (by omega) hd2_le (by omega)

theorem isPrimeNat_complete (n : Nat) (hp : IsPrime n) : isPrimeNat n = true := by
  have hn2 : 2 <= n := hp.1
  unfold isPrimeNat
  have h1 : ¬ (n < 2) := by omega
  simp only [h1, ↓reduceIte]
  by_cases hn_eq2 : n = 2
  · subst hn_eq2; simp
  · have hb2 : (n == 2) = false := by cases hc : (n == 2) <;> simp_all
    simp only [hb2]
    have hnd2 : ¬ (2 ∣ n) := by
      intro hd2
      rcases hp.2 2 hd2 with h | h <;> omega
    have hmod2 : n % 2 ≠ 0 := fun hz => hnd2 (Nat.dvd_of_mod_eq_zero hz)
    have hbm : (n % 2 == 0) = false := by cases hc : (n % 2 == 0) <;> simp_all
    simp only [hbm]
    exact isPrimeLoop_complete (n / 2 + 1) n 3 (by omega) (by omega) (by omega) (by omega) hp

def prodRange (j : Nat) : Nat -> Nat
  | 0 => j
  | r + 1 => prodRange j r * (j - (r + 1))

def IsSmooth2357 (n : Nat) : Prop :=
  0 < n /\ ∀ p : Nat, 11 <= p -> IsPrime p -> ¬ (p ∣ n)

def IsSmooth357 (n : Nat) : Prop :=
  0 < n /\ ¬ (2 ∣ n) /\ ∀ p : Nat, 11 <= p -> IsPrime p -> ¬ (p ∣ n)

def IsSmooth257 (n : Nat) : Prop :=
  0 < n /\ ¬ (3 ∣ n) /\ ∀ p : Nat, 11 <= p -> IsPrime p -> ¬ (p ∣ n)

def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

def pascalChoose : Nat -> Nat -> Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => pascalChoose n k + pascalChoose n (k + 1)

theorem pascalChoose_self (n : Nat) : pascalChoose n n = 1 := by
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
        | r' + 1 => simp only [pascalChoose]; rw [ihm r' (by omega), ihm (r' + 1) (by omega)]
    simp only [pascalChoose]
    rw [ih, hgt k (k + 1) (by omega)]

theorem pascalChoose_mul_fact :
    ∀ n k, k <= n -> pascalChoose n k * (fact k * fact (n - k)) = fact n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; decide
  | succ n' ih =>
    intro k hk
    match k with
    | 0 => simp only [pascalChoose, fact, Nat.sub_zero, Nat.one_mul]
    | k' + 1 =>
      by_cases heq : k' + 1 = n' + 1
      · rw [heq, pascalChoose_self]; simp [fact]
      · have ih1 := ih k' (by omega)
        have ih2 := ih (k' + 1) (by omega)
        have hsub : n' + 1 - (k' + 1) = n' - k' := by omega
        have hnk : n' - k' = (n' - (k' + 1)) + 1 := by omega
        have hf1 : fact (k' + 1) = (k' + 1) * fact k' := rfl
        have hf3 : fact (n' - k') = (n' - k') * fact (n' - (k' + 1)) := by rw [hnk]; rfl
        simp only [pascalChoose]; rw [hsub]
        have term1 : pascalChoose n' k' * (fact (k' + 1) * fact (n' - k')) = (k' + 1) * fact n' := by
          calc pascalChoose n' k' * (fact (k' + 1) * fact (n' - k'))
              = (k' + 1) * (pascalChoose n' k' * (fact k' * fact (n' - k'))) := by
                rw [hf1]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ = (k' + 1) * fact n' := by rw [ih1]
        have term2 : pascalChoose n' (k' + 1) * (fact (k' + 1) * fact (n' - k')) = (n' - k') * fact n' := by
          calc pascalChoose n' (k' + 1) * (fact (k' + 1) * fact (n' - k'))
              = (n' - k') * (pascalChoose n' (k' + 1) * (fact (k' + 1) * fact (n' - (k' + 1)))) := by
                rw [hf3]; simp only [Nat.mul_left_comm]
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

end Erdos699R07
