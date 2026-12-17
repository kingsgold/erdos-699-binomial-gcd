/-
  Erdos699R06/WheelBound.lean
  Pure Lean 4 (Init-only) formalization of Theorem 9C (Mod-210 Wheel Prime-Counting Bound):
  - `IsPrime` definition, computable `isPrimeNat`, and full soundness/completeness equivalence
  - Exact `piNat` and `coprime210Count` with 210-periodicity proof (`+ 48` per block)
  - `pi_wheel210_upper`: `forall m, 1 <= m -> piNat m <= 3 + 48 * ((m + 209) / 210)`
  - `pi_wheel210_tight`: `forall m, 210 <= m -> piNat m <= 48 * ((m + 209) / 210) - 2`
  - `thm9c_pi_le_quarter`: `forall i, 201 <= i -> piNat (i - 1) <= i / 4`
-/

namespace Erdos699R06

/-! ### Primality Definition & Trial Division Soundness/Completeness -/

def IsPrime (p : Nat) : Prop :=
  2 <= p /\ ∀ d : Nat, d ∣ p -> d = 1 \/ d = p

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
        have hd_ne1 : d ≠ 1 := by omega
        have hd_nen : d ≠ n := by omega
        rcases hp.2 d hd_dvd with h1 | hn
        · exact hd_ne1 h1
        · exact hd_nen hn
      · have hb : (n % d == 0) = false := by
          cases hc : (n % d == 0)
          · rfl
          · exfalso; exact hdvd (Nat.eq_of_beq_eq_true hc)
        simp only [hb]
        exact ih (d + 2) (by omega) hd2_le (by omega)

theorem isPrimeNat_complete (n : Nat) (hp : IsPrime n) : isPrimeNat n = true := by
  unfold isPrimeNat
  have hn2 : 2 <= n := hp.1
  have hlt2 : ¬ (n < 2) := by omega
  simp only [hlt2, ↓reduceIte]
  by_cases h2 : n = 2
  · subst h2; rfl
  · have hne2 : (n == 2) = false := by
      cases hc : (n == 2)
      · rfl
      · exfalso; exact h2 (Nat.eq_of_beq_eq_true hc)
    simp only [hne2]
    have hodd : n % 2 ≠ 0 := by
      intro heven
      have h2d : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
      rcases hp.2 2 h2d with h1 | hn
      · omega
      · exact h2 hn.symm
    have hneven : (n % 2 == 0) = false := by
      cases hc : (n % 2 == 0)
      · rfl
      · exfalso; exact hodd (Nat.eq_of_beq_eq_true hc)
    simp only [hneven]
    exact isPrimeLoop_complete (n / 2 + 1) n 3 (by omega) (by omega) (by omega) (by omega) hp

/-! ### Prime Counting `piNat` and Mod-210 Wheel Periodicity -/

def piNat : Nat -> Nat
  | 0 => 0
  | n + 1 => piNat n + if isPrimeNat (n + 1) then 1 else 0

def isCoprime210 (x : Nat) : Bool :=
  x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0

def ind210 (k : Nat) : Nat :=
  if isCoprime210 (k + 1) then 1 else 0

def coprime210Count : Nat -> Nat
  | 0 => 0
  | n + 1 => coprime210Count n + ind210 n

private def piNatSeg (start len acc : Nat) : Nat :=
  match len with
  | 0 => acc
  | r + 1 => piNatSeg (start + 1) r (acc + if isPrimeNat (start + 1) then 1 else 0)

private def coprime210Seg (start len acc : Nat) : Nat :=
  match len with
  | 0 => acc
  | r + 1 => coprime210Seg (start + 1) r (acc + ind210 start)

private theorem piNatSeg_eq (start len acc : Nat) (h : acc = piNat start) :
    piNatSeg start len acc = piNat (start + len) := by
  induction len generalizing start acc with
  | zero =>
    simp [piNatSeg, h]
  | succ r ih =>
    unfold piNatSeg
    have hnext : acc + (if isPrimeNat (start + 1) then 1 else 0) = piNat (start + 1) := by
      rw [h]; rfl
    have hadd : start + 1 + r = start + (r + 1) := by omega
    rw [ih (start + 1) _ hnext, hadd]

private theorem coprime210Seg_eq (start len acc : Nat) (h : acc = coprime210Count start) :
    coprime210Seg start len acc = coprime210Count (start + len) := by
  induction len generalizing start acc with
  | zero =>
    simp [coprime210Seg, h]
  | succ r ih =>
    unfold coprime210Seg
    have hnext : acc + ind210 start = coprime210Count (start + 1) := by
      rw [h]; rfl
    have hadd : start + 1 + r = start + (r + 1) := by omega
    rw [ih (start + 1) _ hnext, hadd]

private theorem piNat_mono {a b : Nat} (h : a <= b) : piNat a <= piNat b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl 0
  | succ b' ih =>
    by_cases heq : a = b' + 1
    · subst heq; exact Nat.le_refl _
    · have hle : a <= b' := by omega
      have hstep : piNat b' <= piNat (b' + 1) := by
        simp [piNat]
      exact Nat.le_trans (ih hle) hstep

private theorem coprime210Count_mono {a b : Nat} (h : a <= b) :
    coprime210Count a <= coprime210Count b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl 0
  | succ b' ih =>
    by_cases heq : a = b' + 1
    · subst heq; exact Nat.le_refl _
    · have hle : a <= b' := by omega
      have hstep : coprime210Count b' <= coprime210Count (b' + 1) := by
        simp [coprime210Count]
      exact Nat.le_trans (ih hle) hstep

private theorem ind210_shift (k : Nat) : ind210 (k + 210) = ind210 k := by
  unfold ind210 isCoprime210
  have h1 : (k + 210 + 1) % 2 = (k + 1) % 2 := by omega
  have h2 : (k + 210 + 1) % 3 = (k + 1) % 3 := by omega
  have h3 : (k + 210 + 1) % 5 = (k + 1) % 5 := by omega
  have h4 : (k + 210 + 1) % 7 = (k + 1) % 7 := by omega
  rw [h1, h2, h3, h4]

private theorem cop_30  : coprime210Seg 0   30 0  = 7  := by decide
private theorem cop_60  : coprime210Seg 30  30 7  = 14 := by decide
private theorem cop_90  : coprime210Seg 60  30 14 = 21 := by decide
private theorem cop_120 : coprime210Seg 90  30 21 = 27 := by decide
private theorem cop_150 : coprime210Seg 120 30 27 = 34 := by decide
private theorem cop_180 : coprime210Seg 150 30 34 = 41 := by decide
private theorem cop_210 : coprime210Seg 180 30 41 = 48 := by decide

private theorem pin_30  : piNatSeg 0   30 0  = 10 := by decide
private theorem pin_60  : piNatSeg 30  30 10 = 17 := by decide
private theorem pin_90  : piNatSeg 60  30 17 = 24 := by decide
private theorem pin_120 : piNatSeg 90  30 24 = 30 := by decide
private theorem pin_150 : piNatSeg 120 30 30 = 35 := by decide
private theorem pin_180 : piNatSeg 150 30 35 = 41 := by decide
private theorem pin_210 : piNatSeg 180 30 41 = 46 := by decide

private theorem coprime210Count_210 : coprime210Count 210 = 48 := by
  have h1 : coprime210Count 30  = 7  := by rw [← coprime210Seg_eq 0   30 0  rfl,     cop_30]
  have h2 : coprime210Count 60  = 14 := by rw [← coprime210Seg_eq 30  30 7  h1.symm, cop_60]
  have h3 : coprime210Count 90  = 21 := by rw [← coprime210Seg_eq 60  30 14 h2.symm, cop_90]
  have h4 : coprime210Count 120 = 27 := by rw [← coprime210Seg_eq 90  30 21 h3.symm, cop_120]
  have h5 : coprime210Count 150 = 34 := by rw [← coprime210Seg_eq 120 30 27 h4.symm, cop_150]
  have h6 : coprime210Count 180 = 41 := by rw [← coprime210Seg_eq 150 30 34 h5.symm, cop_180]
  rw [← coprime210Seg_eq 180 30 41 h6.symm, cop_210]

private theorem piNat_180 : piNat 180 = 41 := by
  have h1 : piNat 30  = 10 := by rw [← piNatSeg_eq 0   30 0  rfl,     pin_30]
  have h2 : piNat 60  = 17 := by rw [← piNatSeg_eq 30  30 10 h1.symm, pin_60]
  have h3 : piNat 90  = 24 := by rw [← piNatSeg_eq 60  30 17 h2.symm, pin_90]
  have h4 : piNat 120 = 30 := by rw [← piNatSeg_eq 90  30 24 h3.symm, pin_120]
  have h5 : piNat 150 = 35 := by rw [← piNatSeg_eq 120 30 30 h4.symm, pin_150]
  rw [← piNatSeg_eq 150 30 35 h5.symm, pin_180]

private theorem piNat_210 : piNat 210 = 46 := by
  rw [← piNatSeg_eq 180 30 41 piNat_180.symm, pin_210]

private theorem coprime210Count_add_210 (n : Nat) :
    coprime210Count (n + 210) = coprime210Count n + 48 := by
  induction n with
  | zero =>
    have h0 : coprime210Count 0 = 0 := rfl
    rw [Nat.zero_add, coprime210Count_210, h0]
  | succ k ih =>
    have hsucc : k + 1 + 210 = (k + 210) + 1 := by omega
    rw [hsucc]
    change coprime210Count (k + 210) + ind210 (k + 210) = coprime210Count k + ind210 k + 48
    rw [ih, ind210_shift]
    omega

private theorem coprime210Count_mul_210 (q : Nat) :
    coprime210Count (210 * q) = 48 * q := by
  induction q with
  | zero => simp [coprime210Count]
  | succ k ih =>
    have heq : 210 * (k + 1) = 210 * k + 210 := by omega
    rw [heq, coprime210Count_add_210, ih]
    omega

private theorem coprime210Count_upper (m : Nat) :
    coprime210Count m <= 48 * ((m + 209) / 210) := by
  let q := (m + 209) / 210
  have hm : m <= 210 * q := by omega
  have hmono := coprime210Count_mono hm
  rw [coprime210Count_mul_210] at hmono
  exact hmono

private theorem piNat_step_le_ind210 (k : Nat) (hk : 210 <= k) :
    (if isPrimeNat (k + 1) then 1 else 0) <= ind210 k := by
  by_cases hp : isPrimeNat (k + 1) = true
  · have hpr : IsPrime (k + 1) := isPrimeNat_sound (k + 1) hp
    have hnot_dvd : ∀ q, q <= 7 -> 2 <= q -> ¬ (q ∣ k + 1) := by
      intro q hq7 hq2 hqd
      rcases hpr.2 q hqd with h1 | hself
      · omega
      · omega
    have hcop : isCoprime210 (k + 1) = true := by
      unfold isCoprime210
      have h2 : (k + 1) % 2 = 1 := by
        have hnz : (k + 1) % 2 ≠ 0 := fun hz => hnot_dvd 2 (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hz)
        omega
      have h3 : (k + 1) % 3 ≠ 0 := fun hz => hnot_dvd 3 (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hz)
      have h5 : (k + 1) % 5 ≠ 0 := fun hz => hnot_dvd 5 (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hz)
      have h7 : (k + 1) % 7 ≠ 0 := fun hz => hnot_dvd 7 (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hz)
      simp [h2, h3, h5, h7]
    unfold ind210
    simp [hp, hcop]
  · simp [hp]

private theorem piNat_add2_le_coprime210_shift (t : Nat) :
    piNat (210 + t) + 2 <= coprime210Count (210 + t) := by
  induction t with
  | zero =>
    simp [piNat_210, coprime210Count_210]
  | succ k ih =>
    have hsucc : 210 + (k + 1) = (210 + k) + 1 := by omega
    rw [hsucc]
    simp only [piNat, coprime210Count]
    have hstep := piNat_step_le_ind210 (210 + k) (by omega)
    omega

theorem pi_wheel210_tight (m : Nat) (hm : 210 <= m) :
    piNat m <= 48 * ((m + 209) / 210) - 2 := by
  let t := m - 210
  have hmt : m = 210 + t := by omega
  have hpi := piNat_add2_le_coprime210_shift t
  rw [← hmt] at hpi
  have hup := coprime210Count_upper m
  omega

theorem pi_wheel210_upper (m : Nat) (hm : 1 <= m) :
    piNat m <= 3 + 48 * ((m + 209) / 210) := by
  by_cases h210 : 210 <= m
  · have ht := pi_wheel210_tight m h210
    omega
  · have hm_lt : m <= 210 := by omega
    have hmono : piNat m <= piNat 210 := piNat_mono hm_lt
    rw [piNat_210] at hmono
    have hdiv : 1 <= (m + 209) / 210 := by omega
    omega

/-! ### Theorem 9C(1): `pi(i - 1) <= floor(i / 4)` for ALL `i >= 201` -/

private def checkPiQuarterInner (n len accPi : Nat) : Bool × Nat :=
  match len with
  | 0 => (true, accPi)
  | r + 1 =>
    let ok := if 201 <= n + 1 then decide (accPi <= (n + 1) / 4) else true
    let acc' := accPi + if isPrimeNat (n + 1) then 1 else 0
    let res := checkPiQuarterInner (n + 1) r acc'
    (ok && res.1, res.2)

private theorem checkPiQuarterInner_sound (n0 len accPi : Nat) (hacc : accPi = piNat n0) :
    (checkPiQuarterInner n0 len accPi).2 = piNat (n0 + len) /\
      ((checkPiQuarterInner n0 len accPi).1 = true ->
        ∀ i, n0 < i -> i <= n0 + len -> 201 <= i -> piNat (i - 1) <= i / 4) := by
  induction len generalizing n0 accPi with
  | zero =>
    simp only [checkPiQuarterInner, Nat.add_zero]
    refine ⟨hacc, fun _ i hi1 hi2 => by omega⟩
  | succ r ih =>
    have hacc' : accPi + (if isPrimeNat (n0 + 1) then 1 else 0) = piNat (n0 + 1) := by
      rw [hacc]; rfl
    have hih := ih (n0 + 1) _ hacc'
    have hadd : n0 + 1 + r = n0 + (r + 1) := by omega
    unfold checkPiQuarterInner
    dsimp only
    rw [hadd] at hih
    refine ⟨hih.1, fun htrue i hi1 hi2 h201 => ?_⟩
    simp only [Bool.and_eq_true] at htrue
    by_cases heq : i = n0 + 1
    · subst heq
      have hok := htrue.1
      simp only [show 201 <= n0 + 1 from h201, ↓reduceIte, decide_eq_true_eq] at hok
      have him1 : n0 + 1 - 1 = n0 := by omega
      rw [him1, ← hacc]
      exact hok
    · exact hih.2 htrue.2 i (by omega) hi2 h201

private theorem piNat_block_step {n0 acc0 acc1 n1 : Nat}
    (hprev : acc0 = piNat n0 /\ ∀ i, 180 < i -> i <= n0 -> 201 <= i -> piNat (i - 1) <= i / 4)
    (hchk : checkPiQuarterInner n0 45 acc0 = (true, acc1))
    (hn1 : n0 + 45 = n1) :
    acc1 = piNat n1 /\ ∀ i, 180 < i -> i <= n1 -> 201 <= i -> piNat (i - 1) <= i / 4 := by
  have hs := checkPiQuarterInner_sound n0 45 acc0 hprev.1
  rw [hchk] at hs
  dsimp only at hs
  refine ⟨by rw [← hn1]; exact hs.1, fun i hi180 hin1 hi201 => ?_⟩
  by_cases hle : i <= n0
  · exact hprev.2 i hi180 hle hi201
  · rw [← hn1] at hin1
    exact hs.2 rfl i (by omega) hin1 hi201

private theorem piBlk_01 : checkPiQuarterInner 180  45 41  = (true, 48)  := by decide
private theorem piBlk_02 : checkPiQuarterInner 225  45 48  = (true, 57)  := by decide
private theorem piBlk_03 : checkPiQuarterInner 270  45 57  = (true, 65)  := by decide
private theorem piBlk_04 : checkPiQuarterInner 315  45 65  = (true, 72)  := by decide
private theorem piBlk_05 : checkPiQuarterInner 360  45 72  = (true, 79)  := by decide
private theorem piBlk_06 : checkPiQuarterInner 405  45 79  = (true, 87)  := by decide
private theorem piBlk_07 : checkPiQuarterInner 450  45 87  = (true, 94)  := by decide
private theorem piBlk_08 : checkPiQuarterInner 495  45 94  = (true, 99)  := by decide
private theorem piBlk_09 : checkPiQuarterInner 540  45 99  = (true, 106) := by decide
private theorem piBlk_10 : checkPiQuarterInner 585  45 106 = (true, 114) := by decide
private theorem piBlk_11 : checkPiQuarterInner 630  45 114 = (true, 122) := by decide
private theorem piBlk_12 : checkPiQuarterInner 675  45 122 = (true, 128) := by decide
private theorem piBlk_13 : checkPiQuarterInner 720  45 128 = (true, 135) := by decide
private theorem piBlk_14 : checkPiQuarterInner 765  45 135 = (true, 140) := by decide
private theorem piBlk_15 : checkPiQuarterInner 810  45 140 = (true, 147) := by decide
private theorem piBlk_16 : checkPiQuarterInner 855  45 147 = (true, 154) := by decide
private theorem piBlk_17 : checkPiQuarterInner 900  45 154 = (true, 160) := by decide
private theorem piBlk_18 : checkPiQuarterInner 945  45 160 = (true, 166) := by decide
private theorem piBlk_19 : checkPiQuarterInner 990  45 166 = (true, 174) := by decide
private theorem piBlk_20 : checkPiQuarterInner 1035 45 174 = (true, 180) := by decide
private theorem piBlk_21 : checkPiQuarterInner 1080 45 180 = (true, 188) := by decide
private theorem piBlk_22 : checkPiQuarterInner 1125 45 188 = (true, 192) := by decide
private theorem piBlk_23 : checkPiQuarterInner 1170 45 192 = (true, 198) := by decide
private theorem piBlk_24 : checkPiQuarterInner 1215 45 198 = (true, 205) := by decide
private theorem piBlk_25 : checkPiQuarterInner 1260 45 205 = (true, 213) := by decide
private theorem piBlk_26 : checkPiQuarterInner 1305 45 213 = (true, 217) := by decide
private theorem piBlk_27 : checkPiQuarterInner 1350 45 217 = (true, 221) := by decide
private theorem piBlk_28 : checkPiQuarterInner 1395 45 221 = (true, 228) := by decide
private theorem piBlk_29 : checkPiQuarterInner 1440 45 228 = (true, 235) := by decide
private theorem piBlk_30 : checkPiQuarterInner 1485 45 235 = (true, 241) := by decide
private theorem piBlk_31 : checkPiQuarterInner 1530 45 241 = (true, 248) := by decide
private theorem piBlk_32 : checkPiQuarterInner 1575 45 248 = (true, 256) := by decide
private theorem piBlk_33 : checkPiQuarterInner 1620 45 256 = (true, 261) := by decide
private theorem piBlk_34 : checkPiQuarterInner 1665 45 261 = (true, 267) := by decide
private theorem piBlk_35 : checkPiQuarterInner 1710 45 267 = (true, 273) := by decide
private theorem piBlk_36 : checkPiQuarterInner 1755 45 273 = (true, 278) := by decide
private theorem piBlk_37 : checkPiQuarterInner 1800 45 278 = (true, 282) := by decide
private theorem piBlk_38 : checkPiQuarterInner 1845 45 282 = (true, 290) := by decide
private theorem piBlk_39 : checkPiQuarterInner 1890 45 290 = (true, 295) := by decide
private theorem piBlk_40 : checkPiQuarterInner 1935 45 295 = (true, 299) := by decide
private theorem piBlk_41 : checkPiQuarterInner 1980 45 299 = (true, 306) := by decide
private theorem piBlk_42 : checkPiQuarterInner 2025 45 306 = (true, 312) := by decide
private theorem piBlk_43 : checkPiQuarterInner 2070 45 312 = (true, 319) := by decide
private theorem piBlk_44 : checkPiQuarterInner 2115 45 319 = (true, 325) := by decide

private theorem thm9c_pi_le_quarter_small (i : Nat) (hi1 : 201 <= i) (hi2 : i <= 2160) :
    piNat (i - 1) <= i / 4 := by
  have h00 : 41 = piNat 180 /\ ∀ k, 180 < k -> k <= 180 -> 201 <= k -> piNat (k - 1) <= k / 4 :=
    ⟨piNat_180.symm, fun _ h1 h2 => by omega⟩
  have h01 := piNat_block_step h00 piBlk_01 rfl
  have h02 := piNat_block_step h01 piBlk_02 rfl
  have h03 := piNat_block_step h02 piBlk_03 rfl
  have h04 := piNat_block_step h03 piBlk_04 rfl
  have h05 := piNat_block_step h04 piBlk_05 rfl
  have h06 := piNat_block_step h05 piBlk_06 rfl
  have h07 := piNat_block_step h06 piBlk_07 rfl
  have h08 := piNat_block_step h07 piBlk_08 rfl
  have h09 := piNat_block_step h08 piBlk_09 rfl
  have h10 := piNat_block_step h09 piBlk_10 rfl
  have h11 := piNat_block_step h10 piBlk_11 rfl
  have h12 := piNat_block_step h11 piBlk_12 rfl
  have h13 := piNat_block_step h12 piBlk_13 rfl
  have h14 := piNat_block_step h13 piBlk_14 rfl
  have h15 := piNat_block_step h14 piBlk_15 rfl
  have h16 := piNat_block_step h15 piBlk_16 rfl
  have h17 := piNat_block_step h16 piBlk_17 rfl
  have h18 := piNat_block_step h17 piBlk_18 rfl
  have h19 := piNat_block_step h18 piBlk_19 rfl
  have h20 := piNat_block_step h19 piBlk_20 rfl
  have h21 := piNat_block_step h20 piBlk_21 rfl
  have h22 := piNat_block_step h21 piBlk_22 rfl
  have h23 := piNat_block_step h22 piBlk_23 rfl
  have h24 := piNat_block_step h23 piBlk_24 rfl
  have h25 := piNat_block_step h24 piBlk_25 rfl
  have h26 := piNat_block_step h25 piBlk_26 rfl
  have h27 := piNat_block_step h26 piBlk_27 rfl
  have h28 := piNat_block_step h27 piBlk_28 rfl
  have h29 := piNat_block_step h28 piBlk_29 rfl
  have h30 := piNat_block_step h29 piBlk_30 rfl
  have h31 := piNat_block_step h30 piBlk_31 rfl
  have h32 := piNat_block_step h31 piBlk_32 rfl
  have h33 := piNat_block_step h32 piBlk_33 rfl
  have h34 := piNat_block_step h33 piBlk_34 rfl
  have h35 := piNat_block_step h34 piBlk_35 rfl
  have h36 := piNat_block_step h35 piBlk_36 rfl
  have h37 := piNat_block_step h36 piBlk_37 rfl
  have h38 := piNat_block_step h37 piBlk_38 rfl
  have h39 := piNat_block_step h38 piBlk_39 rfl
  have h40 := piNat_block_step h39 piBlk_40 rfl
  have h41 := piNat_block_step h40 piBlk_41 rfl
  have h42 := piNat_block_step h41 piBlk_42 rfl
  have h43 := piNat_block_step h42 piBlk_43 rfl
  have h44 := piNat_block_step h43 piBlk_44 rfl
  exact h44.2 i (by omega) hi2 hi1

theorem thm9c_pi_le_quarter (i : Nat) (hi : 201 <= i) :
    piNat (i - 1) <= i / 4 := by
  by_cases hbig : 2161 <= i
  · have htight := pi_wheel210_tight (i - 1) (by omega)
    have hq_eq : (i - 1 + 209) / 210 = (i + 208) / 210 := by
      have : i - 1 + 209 = i + 208 := by omega
      rw [this]
    rw [hq_eq] at htight
    let q := (i + 208) / 210
    have hmod_lt : (i + 208) % 210 < 210 := Nat.mod_lt _ (by omega)
    have hdiv_add := Nat.div_add_mod (i + 208) 210
    have hmul1 : 210 * q <= i + 208 := by omega
    have hmul2 : i + 208 < 210 * q + 210 := by omega
    omega
  · have hle : i <= 2160 := by omega
    exact thm9c_pi_le_quarter_small i hi hle

end Erdos699R06
