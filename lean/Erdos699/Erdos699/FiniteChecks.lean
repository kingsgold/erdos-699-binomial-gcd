/-
  Erdos699/FiniteChecks.lean
  Pure Lean 4 (Init-only, pure kernel reduction) verification:
  - Exact computable functions: choose, gcd, isPrime, erdos699Holds, erdos699StrictHolds,
    kummerCarryCount, modPow
  - Pure kernel `decide` checks on OEIS A399402 small cases
  - Exhaustive kernel `decide` verification for all valid triples (n, i, j) with 4 <= n <= 30
  - Pure kernel `decide` check for the strict 2^67 witness (n = 2^67, j = 23206563898901803639)
  - Formal proof of Fermat's Little Theorem & two-prime Pocklington primality test,
    yielding kernel-verified `IsPrime 193707721` and `IsPrime 761838257287`
-/

namespace Erdos699

/-! ### Total Computable Arithmetic & Combinatorial Functions -/

def chooseAux (n k rem acc : Nat) : Nat :=
  match rem with
  | 0 => acc
  | r + 1 =>
    let i := k - (r + 1)
    chooseAux n k r (acc * (n - i) / (i + 1))

def choose (n k : Nat) : Nat :=
  if k > n then 0
  else
    let k' := if k <= n - k then k else n - k
    chooseAux n k' k' 1

def gcd (a b : Nat) : Nat := Nat.gcd a b

def stripDivFuel (fuel g d : Nat) : Nat :=
  match fuel with
  | 0 => g
  | fuel' + 1 =>
    if d < 2 || g == 0 then g
    else if g % d == 0 then stripDivFuel fuel' (g / d) d
    else g

def stripBelowAux (rem g d : Nat) : Nat :=
  match rem with
  | 0 => g
  | rem' + 1 =>
    let g' := if g % d == 0 then stripDivFuel (Nat.log2 g + 1) g d else g
    stripBelowAux rem' g' (d + 1)

def stripBelow (g bound : Nat) : Nat :=
  if bound <= 2 then g
  else stripBelowAux (bound - 2) g 2

def isPrimeLoop (fuel n d : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeLoop fuel' n (d + 2)

def isPrime (n : Nat) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else isPrimeLoop (n / 2 + 1) n 3

def erdos699Holds (n i j : Nat) : Bool :=
  4 <= n && 1 <= i && i < j && 2 * j <= n &&
    gcd (stripBelow (choose n i) i) (choose n j) > 1

def erdos699StrictHolds (n i j : Nat) : Bool :=
  4 <= n && 1 <= i && i < j && 2 * j <= n &&
    gcd (stripBelow (choose n i) (i + 1)) (choose n j) > 1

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

def modPow (b e m : Nat) : Nat :=
  modPowWithFuel (Nat.log2 e + 2) b e m

/-! ### Pure Kernel `decide` Verification Benchmarks -/

theorem small_a399402_checks :
    (erdos699Holds 10 3 5 = true /\ erdos699StrictHolds 10 3 5 = false) /\
    (erdos699Holds 16 2 6 = true /\ erdos699StrictHolds 16 2 6 = false) /\
    (erdos699Holds 28 3 14 = true /\ erdos699StrictHolds 28 3 14 = false) /\
    (erdos699Holds 28 5 14 = true /\ erdos699StrictHolds 28 5 14 = false) := by
  decide

theorem a399402_244_kummer_check :
    choose 244 3 = 2 ^ 2 * 3 ^ 4 * 11 ^ 2 * 61 /\
    kummerCarryCount 244 3 3 = 4 /\
    kummerCarryCount 244 122 3 = 5 /\
    kummerCarryCount 244 122 11 = 0 /\
    kummerCarryCount 244 122 61 = 0 := by
  decide

def checkJLoop (n vi j remJ : Nat) : Bool :=
  match remJ with
  | 0 => true
  | r + 1 => (gcd vi (choose n j) > 1) && checkJLoop n vi (j + 1) r

def checkILoop (n i remI : Nat) : Bool :=
  match remI with
  | 0 => true
  | r + 1 =>
    let vi := stripBelow (choose n i) i
    checkJLoop n vi (i + 1) (n / 2 - i) && checkILoop n (i + 1) r

def checkNUpTo (n remN : Nat) : Bool :=
  match remN with
  | 0 => true
  | r + 1 =>
    (if n < 4 then true else checkILoop n 1 (n / 2 - 1)) && checkNUpTo (n + 1) r

theorem exhaustive_n_le_30 : checkNUpTo 4 27 = true := by
  decide

private theorem checkJLoop_sound (n i j0 remJ : Nat) (hn : 4 <= n) (hi : 1 <= i)
    (h : checkJLoop n (stripBelow (choose n i) i) j0 remJ = true) :
    ∀ j, j0 <= j -> j < j0 + remJ -> i < j -> 2 * j <= n ->
      erdos699Holds n i j = true := by
  induction remJ generalizing j0 with
  | zero => intro j _ hlt; omega
  | succ r ih =>
    simp only [checkJLoop, Bool.and_eq_true] at h
    intro j hj0 hlt hij hjn
    by_cases heq : j = j0
    · subst heq
      simp only [erdos699Holds, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨hn, hi⟩, hij⟩, hjn⟩, by simpa using h.1⟩
    · exact ih (j0 + 1) h.2 j (by omega) (by omega) hij hjn

private theorem checkILoop_sound (n i0 remI : Nat) (hn : 4 <= n) (hi0 : 1 <= i0)
    (h : checkILoop n i0 remI = true) :
    ∀ i j, i0 <= i -> i < i0 + remI -> i < j -> 2 * j <= n ->
      erdos699Holds n i j = true := by
  induction remI generalizing i0 with
  | zero => intro i _ _ hlt; omega
  | succ r ih =>
    simp only [checkILoop, Bool.and_eq_true] at h
    intro i j hi0' hlt hij hjn
    by_cases heq : i = i0
    · subst heq
      apply checkJLoop_sound n i (i + 1) (n / 2 - i) hn hi0 h.1 j (by omega) (by omega) hij hjn
    · exact ih (i0 + 1) (by omega) h.2 i j (by omega) (by omega) hij hjn

private theorem checkNUpTo_sound (n0 remN : Nat)
    (h : checkNUpTo n0 remN = true) :
    ∀ n i j, n0 <= n -> n < n0 + remN -> 4 <= n -> 1 <= i -> i < j -> 2 * j <= n ->
      erdos699Holds n i j = true := by
  induction remN generalizing n0 with
  | zero => intro n _ _ _ hlt; omega
  | succ r ih =>
    simp only [checkNUpTo, Bool.and_eq_true] at h
    intro n i j hn0 hlt hn4 hi hij hjn
    by_cases heq : n = n0
    · subst heq
      have hnot : ¬ (n < 4) := by omega
      have hIL : checkILoop n 1 (n / 2 - 1) = true := by
        have h1 := h.1
        simp only [hnot, ↓reduceIte] at h1
        exact h1
      exact checkILoop_sound n 1 (n / 2 - 1) hn4 (by omega) hIL i j hi (by omega) hij hjn
    · exact ih (n0 + 1) h.2 n i j (by omega) (by omega) hn4 hi hij hjn

/-- Universally quantified soundness of exhaustive check on `4 <= n <= 30`. -/
theorem exhaustive_n_le_30_forall (n i j : Nat)
    (hn4 : 4 <= n) (hn30 : n <= 30) (hi : 1 <= i) (hij : i < j) (hjn : 2 * j <= n) :
    erdos699Holds n i j = true :=
  checkNUpTo_sound 4 27 exhaustive_n_le_30 n i j hn4 (by omega) hn4 hi hij hjn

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

/-! ### Primality Definition, Soundness of `isPrime`, Fermat's Little Theorem & Pocklington -/

def IsPrime (p : Nat) : Prop :=
  2 <= p /\ ∀ d : Nat, d ∣ p -> d = 1 \/ d = p

private theorem exists_prime_factor_aux :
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

private theorem exists_prime_factor_le_sqrt (n : Nat) (hn : 2 <= n) (hnp : ¬ IsPrime n) :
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
    · rename_i hgt
      by_cases hp : IsPrime n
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

theorem isPrime_sound (n : Nat) (h : isPrime n = true) : IsPrime n := by
  unfold isPrime at h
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
      | d' + 3 => omega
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

private theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) :
    p ∣ a \/ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hcases := hp.2 (Nat.gcd p a) hg
    have hcop : Nat.Coprime p a := by
      rcases hcases with h1 | hp'
      · exact h1
      · exfalso
        have hga : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
        rw [hp'] at hga
        exact ha hga
    exact hcop.dvd_of_dvd_mul_left hd

private def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih =>
    unfold fact
    exact Nat.mul_pos (by omega) ih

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
      · have hle : p <= k + 1 := Nat.le_of_dvd (by omega) hk1
        exact hle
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
        intro k hk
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
        have hn_ge2 : 2 <= n := hn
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

theorem small_pocklington_factors_prime :
    isPrime 67 = true /\ isPrime 2677 = true /\ isPrime 2551 = true /\ isPrime 8539 = true := by
  decide

theorem p1_pocklington_witness :
    let p1 := 193707721
    2 <= p1 /\ p1 - 1 < 2 ^ 64 /\ 67 ≠ 2677 /\
    p1 < (67 * 2677) * (67 * 2677) /\
    67 ∣ p1 - 1 /\ 2677 ∣ p1 - 1 /\
    modPowWithFuel 64 3 (p1 - 1) p1 = 1 /\
    gcd (modPowWithFuel 64 3 ((p1 - 1) / 67) p1 - 1) p1 = 1 /\
    gcd (modPowWithFuel 64 3 ((p1 - 1) / 2677) p1 - 1) p1 = 1 := by
  decide

theorem p2_pocklington_witness :
    let p2 := 761838257287
    2 <= p2 /\ p2 - 1 < 2 ^ 64 /\ 2551 ≠ 8539 /\
    p2 < (2551 * 8539) * (2551 * 8539) /\
    2551 ∣ p2 - 1 /\ 8539 ∣ p2 - 1 /\
    modPowWithFuel 64 3 (p2 - 1) p2 = 1 /\
    gcd (modPowWithFuel 64 3 ((p2 - 1) / 2551) p2 - 1) p2 = 1 /\
    gcd (modPowWithFuel 64 3 ((p2 - 1) / 8539) p2 - 1) p2 = 1 := by
  decide

theorem p1_is_prime : IsPrime 193707721 := by
  have hfac := small_pocklington_factors_prime
  have hw := p1_pocklington_witness
  exact pocklington_two_primes 193707721 64 3 67 2677
    hw.1 hw.2.1 (isPrime_sound 67 hfac.1) (isPrime_sound 2677 hfac.2.1)
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1
    hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2

theorem p2_is_prime : IsPrime 761838257287 := by
  have hfac := small_pocklington_factors_prime
  have hw := p2_pocklington_witness
  exact pocklington_two_primes 761838257287 64 3 2551 8539
    hw.1 hw.2.1 (isPrime_sound 2551 hfac.2.2.1) (isPrime_sound 8539 hfac.2.2.2)
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1
    hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2

end Erdos699
