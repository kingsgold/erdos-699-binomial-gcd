/-
  Erdos699R07/PocklingtonCore.lean
  Pure Lean 4 (Init-only, zero Mathlib, zero grind) formalization of:
  - Verified modular exponentiation `modPowLoop_eq` / `modPowWithFuel_eq`
  - Multiplicative order helper `findOrderLoop_spec` and `order_dvd_of_pow_mod`
  - Full prime-power-factor list Pocklington theorem `pocklington_list` (plus `pocklington_two_primes`)
-/

import Erdos699R07.FermatCore

namespace Erdos699R07

private theorem modPowLoop_eq (fuel b e m acc : Nat) (hm : 1 < m) (hacc : acc < m) (he : e < 2 ^ fuel) :
    modPowLoop fuel b e m acc = (acc * b ^ e) % m := by
  induction fuel generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by simp at he; exact he
    subst he0; simp [modPowLoop]; exact (Nat.mod_eq_of_lt hacc).symm
  | succ f ih =>
    unfold modPowLoop
    by_cases he0 : e = 0
    · simp [he0]; exact (Nat.mod_eq_of_lt hacc).symm
    · have hb : (e == 0) = false := Bool.eq_false_iff.mpr (fun h => he0 (beq_iff_eq.mp h))
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have he_half : e / 2 < 2 ^ f := by have h2 : 2 ^ (f + 1) = 2 ^ f * 2 := Nat.pow_succ 2 f; omega
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      have hacc' : acc' < m := by
        dsimp [acc']
        split
        · exact Nat.mod_lt _ (by omega)
        · exact hacc
      rw [ih ((b * b) % m) (e / 2) acc' hacc' he_half]
      have hpow_split : b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
        have he_split : e = e % 2 + 2 * (e / 2) := (Nat.mod_add_div e 2).symm
        conv => lhs; rw [he_split, Nat.pow_add, Nat.pow_mul]
        have : b ^ 2 = b * b := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        rw [this]
      rw [hpow_split]
      have hbase : ((b * b) % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m := by
        induction (e / 2) with
        | zero => simp
        | succ k ihk => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihk, Nat.mod_mod, ← Nat.mul_mod]
      by_cases hodd : e % 2 = 1
      · have hacc_eq : acc' = (acc * b) % m := by simp [acc', hodd]
        rw [hacc_eq, hodd, Nat.pow_one, Nat.mul_mod ((acc * b) % m), Nat.mod_mod, hbase, ← Nat.mul_mod]
        rw [Nat.mul_mod acc (b * (b * b) ^ (e / 2)), Nat.mul_assoc, ← Nat.mul_mod]
      · have heven : e % 2 = 0 := by omega
        have hacc_eq : acc' = acc := by simp [acc', heven]
        rw [hacc_eq, heven, Nat.pow_zero, Nat.one_mul, Nat.mul_mod acc, hbase, ← Nat.mul_mod]

private theorem modPowWithFuel_eq (fuel b e m : Nat) (hm : 1 < m) (he : e < 2 ^ fuel) :
    modPowWithFuel fuel b e m = b ^ e % m := by
  unfold modPowWithFuel
  have hm_not : ¬ (m <= 1) := by omega
  simp only [hm_not, ↓reduceIte]
  rw [modPowLoop_eq fuel (b % m) e m 1 hm (by omega) he, Nat.one_mul]
  clear he
  induction e with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

private def findOrderLoop (fuel a r d : Nat) : Nat :=
  match fuel with
  | 0 => d
  | fuel' + 1 => if a ^ d % r == 1 then d else findOrderLoop fuel' a r (d + 1)

private theorem findOrderLoop_spec (fuel a r d : Nat) (_hr : 2 <= r)
    (hprev : ∀ k, 1 <= k -> k < d -> a ^ k % r ≠ 1)
    (hex : ∃ k, d <= k /\ k < d + fuel /\ a ^ k % r = 1) :
    let ord := findOrderLoop fuel a r d
    d <= ord /\ ord < d + fuel /\ a ^ ord % r = 1 /\ ∀ k, 1 <= k -> k < ord -> a ^ k % r ≠ 1 := by
  induction fuel generalizing d with
  | zero => rcases hex with ⟨k, h1, h2, _⟩; omega
  | succ f ih =>
    unfold findOrderLoop
    by_cases hhit : a ^ d % r = 1
    · have hb : (a ^ d % r == 1) = true := beq_iff_eq.mpr hhit
      simp only [hb, ↓reduceIte]
      exact ⟨Nat.le_refl d, by omega, hhit, hprev⟩
    · have hb : (a ^ d % r == 1) = false :=
        Bool.eq_false_iff.mpr (fun h => hhit (beq_iff_eq.mp h))
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hprev' : ∀ k, 1 <= k -> k < d + 1 -> a ^ k % r ≠ 1 := by
        intro k hk1 hkd
        by_cases hlt : k < d
        · exact hprev k hk1 hlt
        · have : k = d := by omega
          subst this; exact hhit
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
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hd]; simp; exact Nat.mod_eq_of_lt hr

private theorem order_dvd_of_pow_mod (a d m r : Nat) (hr : 1 < r) (hd1 : 1 <= d)
    (hpow : a ^ d % r = 1) (hmin : ∀ k, 1 <= k -> k < d -> a ^ k % r ≠ 1) (hm : a ^ m % r = 1) :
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

private theorem prime_pow_dvd_of_dvd_mul_not_prev {q : Nat} (hq : IsPrime q) :
    ∀ e d w : Nat, d ∣ q ^ e * w -> ¬ (d ∣ q ^ (e - 1) * w) -> q ^ e ∣ d := by
  intro e
  induction e with
  | zero => intro _ _ _ _; simp
  | succ e' ih =>
    intro d w hd hnd
    have hnd' : ¬ (d ∣ q ^ e' * w) := by simpa using hnd
    by_cases hqd : q ∣ d
    · rcases hqd with ⟨d', hd_eq⟩
      subst hd_eq
      by_cases he0 : e' = 0
      · subst he0; exact ⟨d', by simp⟩
      · have hmul_q : q ^ (e' + 1) * w = q * (q ^ e' * w) := by
          calc q ^ (e' + 1) * w = (q ^ e' * q) * w := by rw [Nat.pow_succ]
            _ = (q * q ^ e') * w := by rw [Nat.mul_comm (q ^ e') q]
            _ = q * (q ^ e' * w) := Nat.mul_assoc q (q ^ e') w
        have hd' : d' ∣ q ^ e' * w := by
          rcases hd with ⟨u, hu⟩
          refine ⟨u, ?_⟩
          apply Nat.mul_left_cancel (by have := hq.1; omega : 0 < q)
          calc q * (q ^ e' * w) = q ^ (e' + 1) * w := hmul_q.symm
            _ = (q * d') * u := hu
            _ = q * (d' * u) := Nat.mul_assoc q d' u
        have hnd_d' : ¬ (d' ∣ q ^ (e' - 1) * w) := by
          intro ⟨u, hu⟩
          have he1 : e' = (e' - 1) + 1 := by omega
          have hmul_qe : q ^ e' * w = q * (q ^ (e' - 1) * w) := by
            calc q ^ e' * w = q ^ ((e' - 1) + 1) * w := by rw [← he1]
              _ = (q ^ (e' - 1) * q) * w := by rw [Nat.pow_succ]
              _ = (q * q ^ (e' - 1)) * w := by rw [Nat.mul_comm (q ^ (e' - 1)) q]
              _ = q * (q ^ (e' - 1) * w) := Nat.mul_assoc q (q ^ (e' - 1)) w
          apply hnd'
          refine ⟨u, ?_⟩
          rw [hmul_qe, hu, Nat.mul_assoc]
        rcases ih d' w hd' hnd_d' with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        rw [ht, Nat.pow_succ]
        calc q * (q ^ e' * t) = (q * q ^ e') * t := (Nat.mul_assoc q (q ^ e') t).symm
          _ = (q ^ e' * q) * t := by rw [Nat.mul_comm q (q ^ e')]
    · exfalso
      have hcop : Nat.Coprime d q := by
        have hg := Nat.gcd_dvd_right d q
        rcases hq.2 _ hg with h1 | hqeq
        · exact h1
        · exfalso; have hgd := Nat.gcd_dvd_left d q; rw [hqeq] at hgd; exact hqd hgd
      have hd1 : d ∣ q * (q ^ e' * w) := by
        rcases hd with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        calc q * (q ^ e' * w) = (q * q ^ e') * w := (Nat.mul_assoc q (q ^ e') w).symm
          _ = (q ^ e' * q) * w := by rw [Nat.mul_comm q (q ^ e')]
          _ = q ^ (e' + 1) * w := by rw [Nat.pow_succ]
          _ = d * u := hu
      exact hnd' (hcop.dvd_of_dvd_mul_left hd1)

def prodFacs : List (Nat × Nat) -> Nat
  | [] => 1
  | (q, e) :: rest => q ^ e * prodFacs rest

private theorem pairwise_coprime_prodFacs {q : Nat} (hq : IsPrime q)
    (l : List (Nat × Nat))
    (hl : ∀ pair ∈ l, IsPrime pair.1 /\ q ≠ pair.1) :
    Nat.Coprime q (prodFacs l) := by
  induction l with
  | nil => simp [prodFacs]
  | cons hd tl ih =>
    unfold prodFacs
    have hhd := hl hd (by simp)
    have htl := ih (fun x hx => hl x (by simp [hx]))
    have hcop_q : Nat.Coprime q hd.1 := by
      have hg := Nat.gcd_dvd_left q hd.1
      rcases hq.2 _ hg with h1 | hself
      · exact h1
      · exfalso; have hg2 := Nat.gcd_dvd_right q hd.1; rw [hself] at hg2
        rcases hhd.1.2 q hg2 with h1 | heq
        · have := hq.1; omega
        · exact hhd.2 heq
    exact (hcop_q.pow_right hd.2).mul_right htl

/-- Multi-factor Pocklington primality test for `F = prodFacs factors` with `F^2 > n`. -/
theorem pocklington_list (n fuel a : Nat) (factors : List (Nat × Nat))
    (hn : 2 <= n)
    (hfuel : n - 1 < 2 ^ fuel)
    (hF : n < prodFacs factors * prodFacs factors)
    (hpow : modPowWithFuel fuel a (n - 1) n = 1)
    (hfacs : ∀ pair ∈ factors,
      IsPrime pair.1 /\ 1 <= pair.2 /\ pair.1 ^ pair.2 ∣ n - 1 /\
        gcd (modPowWithFuel fuel a ((n - 1) / pair.1) n - 1) n = 1)
    (hnodup : (factors.map Prod.fst).Nodup) :
    IsPrime n := by
  by_cases hp : IsPrime n
  · exact hp
  · exfalso
    rcases exists_prime_factor_le_sqrt n hn hp with ⟨r, hrp, hrn, hrr⟩
    have hr2 : 2 <= r := hrp.1
    have hn_gt1 : 1 < n := by omega
    have hr_gt1 : 1 < r := by omega
    have hpow_eq : a ^ (n - 1) % n = 1 := by
      rw [← modPowWithFuel_eq fuel a (n - 1) n hn_gt1 hfuel]; exact hpow
    have hpow_r : a ^ (n - 1) % r = 1 := by
      rcases hrn with ⟨t, ht⟩
      let q0 := a ^ (n - 1) / n
      have hdiv : 1 + n * q0 = a ^ (n - 1) := by
        have h := Nat.mod_add_div (a ^ (n - 1)) n
        rw [hpow_eq] at h; exact h
      have hnq : n * q0 = r * (q0 * t) := by
        rw [ht]
        calc (r * t) * q0 = r * (t * q0) := Nat.mul_assoc r t q0
          _ = r * (q0 * t) := by rw [Nat.mul_comm t q0]
      have heq : a ^ (n - 1) = r * (q0 * t) + 1 := by omega
      rw [heq, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr_gt1
    have hnm1_pos : 0 < n - 1 := by
      by_cases h0 : n - 1 = 0
      · have hle : n <= 1 := by omega
        omega
      · omega
    have hndvd_a : ¬ (r ∣ a) := by
      intro hdva
      have h1 : a ^ (n - 1) = a * a ^ (n - 2) := by
        have h2 : n - 1 = (n - 2) + 1 := by omega
        rw [h2, Nat.pow_succ, Nat.mul_comm]
      have hdr : r ∣ a ^ (n - 1) := by rw [h1]; exact Nat.dvd_trans hdva (Nat.dvd_mul_right _ _)
      have := Nat.mod_eq_zero_of_dvd hdr; omega
    have hflt := fermat_little_theorem hrp hndvd_a
    have hord_ex : ∃ k, 1 <= k /\ k < 1 + r /\ a ^ k % r = 1 := ⟨r - 1, by omega, by omega, hflt⟩
    have hord_spec := findOrderLoop_spec r a r 1 hr2 (fun k hk1 hk2 => by omega) hord_ex
    let d := findOrderLoop r a r 1
    have hd_ge1 : 1 <= d := hord_spec.1
    have hd_pow : a ^ d % r = 1 := hord_spec.2.2.1
    have hd_min : ∀ k, 1 <= k -> k < d -> a ^ k % r ≠ 1 := hord_spec.2.2.2
    have hd_dvd_nm1 : d ∣ n - 1 := order_dvd_of_pow_mod a d (n - 1) r hr_gt1 hd_ge1 hd_pow hd_min hpow_r
    have hd_dvd_rm1 : d ∣ r - 1 := order_dvd_of_pow_mod a d (r - 1) r hr_gt1 hd_ge1 hd_pow hd_min hflt
    have hpe_dvd_d : ∀ l : List (Nat × Nat),
        (∀ pair ∈ l,
          IsPrime pair.1 /\ 1 <= pair.2 /\ pair.1 ^ pair.2 ∣ n - 1 /\
            gcd (modPowWithFuel fuel a ((n - 1) / pair.1) n - 1) n = 1) ->
        (l.map Prod.fst).Nodup ->
        prodFacs l ∣ d := by
      intro l
      induction l with
      | nil => intro _ _; simp [prodFacs]
      | cons pair tl ih =>
        intro hl hndup
        rcases pair with ⟨q, e⟩
        have hspec := hl (q, e) (by simp)
        rcases hspec with ⟨hqp, he1, hqe_dvd, hqg⟩
        have hndup' : ¬ (q ∈ tl.map Prod.fst) /\ (tl.map Prod.fst).Nodup := by
          simpa [List.nodup_cons] using hndup
        have htl_dvd := ih (fun x hx => hl x (by simp [hx])) hndup'.2
        have hq2 : 2 <= q := hqp.1
        have he_lt : (n - 1) / q < 2 ^ fuel := Nat.lt_of_le_of_lt (Nat.div_le_self (n - 1) q) hfuel
        have hv_eq := modPowWithFuel_eq fuel a ((n - 1) / q) n hn_gt1 he_lt
        let v := a ^ ((n - 1) / q) % n
        have hqg_v : gcd (v - 1) n = 1 := by dsimp [v]; rw [← hv_eq]; exact hqg
        have hv_pos : 1 <= v := by
          by_cases hv0 : v = 0
          · rw [hv0] at hqg_v; simp [gcd] at hqg_v; omega
          · omega
        have hndvd_q : ¬ (d ∣ (n - 1) / q) := by
          intro ⟨m, hm⟩
          have hpow_q_r : a ^ ((n - 1) / q) % r = 1 := by
            rw [hm, Nat.pow_mul]; exact pow_mod_mul_eq_one a d m r hr_gt1 hd_pow
          have hr_dvd_v1 : r ∣ v - 1 := by
            have hv_mod_r : v % r = 1 := by
              rcases hrn with ⟨t, ht⟩
              let q1 := a ^ ((n - 1) / q) / n
              have hdiv : v + n * q1 = a ^ ((n - 1) / q) := by
                dsimp [v, q1]; exact Nat.mod_add_div (a ^ ((n - 1) / q)) n
              have hnq : n * q1 = r * (q1 * t) := by
                rw [ht]
                calc (r * t) * q1 = r * (t * q1) := Nat.mul_assoc r t q1
                  _ = r * (q1 * t) := by rw [Nat.mul_comm t q1]
              have hsum : v + r * (q1 * t) = a ^ ((n - 1) / q) := by omega
              rw [← hsum, Nat.add_mul_mod_self_left] at hpow_q_r; exact hpow_q_r
            have hv_split : v = r * (v / r) + 1 := by
              have hdiv := Nat.mod_add_div v r; rw [hv_mod_r] at hdiv; omega
            refine ⟨v / r, ?_⟩; omega
          have hr_dvd_g := Nat.dvd_gcd hr_dvd_v1 hrn
          change r ∣ gcd (v - 1) n at hr_dvd_g
          rw [hqg_v] at hr_dvd_g; have := Nat.le_of_dvd (by omega) hr_dvd_g; omega
        rcases hqe_dvd with ⟨w, hw⟩
        have hdiv_w : (n - 1) / q = q ^ (e - 1) * w := by
          have he_split : e = (e - 1) + 1 := by omega
          have hnw : n - 1 = q * (q ^ (e - 1) * w) := by
            calc n - 1 = q ^ e * w := hw
              _ = q ^ ((e - 1) + 1) * w := by rw [← he_split]
              _ = (q ^ (e - 1) * q) * w := by rw [Nat.pow_succ]
              _ = q * (q ^ (e - 1) * w) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
          rw [hnw, Nat.mul_div_cancel_left _ (by omega)]
        rw [hdiv_w] at hndvd_q
        have hd_mul : d ∣ q ^ e * w := by rw [← hw]; exact hd_dvd_nm1
        have hqe_d := prime_pow_dvd_of_dvd_mul_not_prev hqp e d w hd_mul hndvd_q
        have hcop_q_tl : Nat.Coprime q (prodFacs tl) := by
          apply pairwise_coprime_prodFacs hqp tl
          intro x hx
          have hxp := (hl x (by simp [hx])).1
          have hx_ne : q ≠ x.1 := by
            intro hqx; apply hndup'.1
            rw [hqx]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
          exact ⟨hxp, hx_ne⟩
        have hcop_pow : Nat.Coprime (q ^ e) (prodFacs tl) := hcop_q_tl.pow_left e
        rcases hqe_d with ⟨s, hs⟩
        rw [hs] at htl_dvd
        have htl_s := hcop_pow.symm.dvd_of_dvd_mul_left htl_dvd
        rcases htl_s with ⟨t, ht⟩
        exact ⟨t, by unfold prodFacs; rw [hs, ht]; simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩
    have hF_le_d : prodFacs factors <= d := Nat.le_of_dvd hd_ge1 (hpe_dvd_d factors hfacs hnodup)
    have hd_le_rm1 : d <= r - 1 := Nat.le_of_dvd (by omega) hd_dvd_rm1
    have hF_lt_r : prodFacs factors < r := by omega
    have hsq_lt : prodFacs factors * prodFacs factors < r * r :=
      Nat.mul_lt_mul_of_lt_of_lt hF_lt_r hF_lt_r
    omega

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
  have hprod : prodFacs [(q1, 1), (q2, 1)] = q1 * q2 := by simp [prodFacs]
  rw [← hprod] at hF
  apply pocklington_list n fuel a [(q1, 1), (q2, 1)] hn hfuel hF hpow
  · intro pair hp
    simp at hp
    rcases hp with rfl | rfl
    · exact ⟨hq1, by omega, by simpa using hd1, hg1⟩
    · exact ⟨hq2, by omega, by simpa using hd2, hg2⟩
  · simp [hneq]

end Erdos699R07
