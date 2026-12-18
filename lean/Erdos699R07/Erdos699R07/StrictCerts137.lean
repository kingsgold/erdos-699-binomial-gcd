/-
  Erdos699R07/StrictCerts137.lean
  Pure Lean 4 (Init-only) Pocklington + Kummer strict witness certificates for 2^137
-/

import Erdos699R07.PocklingtonCore

namespace Erdos699R07

private theorem prime_2_cert : IsPrime 2 := isPrimeNat_sound 2 (by decide)
private theorem prime_3_cert : IsPrime 3 := isPrimeNat_sound 3 (by decide)
private theorem prime_7_cert : IsPrime 7 := isPrimeNat_sound 7 (by decide)
private theorem prime_11_cert : IsPrime 11 := isPrimeNat_sound 11 (by decide)
private theorem prime_13_cert : IsPrime 13 := isPrimeNat_sound 13 (by decide)
private theorem prime_23_cert : IsPrime 23 := isPrimeNat_sound 23 (by decide)
private theorem prime_37_cert : IsPrime 37 := isPrimeNat_sound 37 (by decide)
private theorem prime_53_cert : IsPrime 53 := isPrimeNat_sound 53 (by decide)
private theorem prime_137_cert : IsPrime 137 := isPrimeNat_sound 137 (by decide)
private theorem prime_1571_cert : IsPrime 1571 := isPrimeNat_sound 1571 (by decide)
private theorem prime_8779_cert : IsPrime 8779 := isPrimeNat_sound 8779 (by decide)

private theorem prime_59497_cert : IsPrime 59497 := by
  apply pocklington_list 59497 17 15 [(2, 3), (3, 1), (37, 1)]
  · decide
  · decide
  · decide
  · decide
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_3_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_37_cert, by decide, by decide, by decide⟩
  · decide

private theorem prime_32032215596496435569_pow_chk_s1 :
    modPowStepN 25 (3 % 32032215596496435569) (32032215596496435569 - 1) 32032215596496435569 1 = (20830909379910052123, 954634415998, 30677886438949318207) := by
  decide
private theorem prime_32032215596496435569_pow_chk_s2 :
    modPowStepN 25 20830909379910052123 954634415998 32032215596496435569 30677886438949318207 = (12603346775126532409, 28450, 9576672796462236310) := by
  decide
private theorem prime_32032215596496435569_pow_chk_s3 :
    modPowLoop 16 12603346775126532409 28450 32032215596496435569 9576672796462236310 = 1 := by
  decide
private theorem prime_32032215596496435569_pow_chk : modPowWithFuel 66 3 (32032215596496435569 - 1) 32032215596496435569 = 1 := by
  unfold modPowWithFuel
  have hm_not : ¬ (32032215596496435569 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 66 = 25 + (25 + (16)) by rfl]
  rw [modPowLoop_add 25 (25 + (16)), prime_32032215596496435569_pow_chk_s1]
  rw [modPowLoop_add 25 (16), prime_32032215596496435569_pow_chk_s2]
  exact prime_32032215596496435569_pow_chk_s3
private theorem prime_32032215596496435569_g1_mp_s1 :
    modPowStepN 25 (3 % 32032215596496435569) ((32032215596496435569 - 1) / 2) 32032215596496435569 1 = (20830909379910052123, 477317207999, 17265245415332304249) := by
  decide
private theorem prime_32032215596496435569_g1_mp_s2 :
    modPowStepN 25 20830909379910052123 477317207999 32032215596496435569 17265245415332304249 = (12603346775126532409, 14225, 30289443725339330588) := by
  decide
private theorem prime_32032215596496435569_g1_mp_s3 :
    modPowLoop 16 12603346775126532409 14225 32032215596496435569 30289443725339330588 = 32032215596496435568 := by
  decide
private theorem prime_32032215596496435569_g1_mp : modPowWithFuel 66 3 ((32032215596496435569 - 1) / 2) 32032215596496435569 = 32032215596496435568 := by
  unfold modPowWithFuel
  have hm_not : ¬ (32032215596496435569 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 66 = 25 + (25 + (16)) by rfl]
  rw [modPowLoop_add 25 (25 + (16)), prime_32032215596496435569_g1_mp_s1]
  rw [modPowLoop_add 25 (16), prime_32032215596496435569_g1_mp_s2]
  exact prime_32032215596496435569_g1_mp_s3
private theorem prime_32032215596496435569_g1_chk : gcd (modPowWithFuel 66 3 ((32032215596496435569 - 1) / 2) 32032215596496435569 - 1) 32032215596496435569 = 1 := by
  rw [prime_32032215596496435569_g1_mp]
  decide
private theorem prime_32032215596496435569_g2_mp_s1 :
    modPowStepN 25 (3 % 32032215596496435569) ((32032215596496435569 - 1) / 137) 32032215596496435569 1 = (20830909379910052123, 6968134423, 31796488996837798985) := by
  decide
private theorem prime_32032215596496435569_g2_mp_s2 :
    modPowStepN 25 20830909379910052123 6968134423 32032215596496435569 31796488996837798985 = (12603346775126532409, 207, 16942609217032977326) := by
  decide
private theorem prime_32032215596496435569_g2_mp_s3 :
    modPowLoop 16 12603346775126532409 207 32032215596496435569 16942609217032977326 = 19445090203690670652 := by
  decide
private theorem prime_32032215596496435569_g2_mp : modPowWithFuel 66 3 ((32032215596496435569 - 1) / 137) 32032215596496435569 = 19445090203690670652 := by
  unfold modPowWithFuel
  have hm_not : ¬ (32032215596496435569 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 66 = 25 + (25 + (16)) by rfl]
  rw [modPowLoop_add 25 (25 + (16)), prime_32032215596496435569_g2_mp_s1]
  rw [modPowLoop_add 25 (16), prime_32032215596496435569_g2_mp_s2]
  exact prime_32032215596496435569_g2_mp_s3
private theorem prime_32032215596496435569_g2_chk : gcd (modPowWithFuel 66 3 ((32032215596496435569 - 1) / 137) 32032215596496435569 - 1) 32032215596496435569 = 1 := by
  rw [prime_32032215596496435569_g2_mp]
  decide
private theorem prime_32032215596496435569_g3_mp_s1 :
    modPowStepN 25 (3 % 32032215596496435569) ((32032215596496435569 - 1) / 8779) 32032215596496435569 1 = (20830909379910052123, 108740678, 14224421410114537871) := by
  decide
private theorem prime_32032215596496435569_g3_mp_s2 :
    modPowStepN 25 20830909379910052123 108740678 32032215596496435569 14224421410114537871 = (12603346775126532409, 3, 8101110425952408043) := by
  decide
private theorem prime_32032215596496435569_g3_mp_s3 :
    modPowLoop 16 12603346775126532409 3 32032215596496435569 8101110425952408043 = 19055948494367874233 := by
  decide
private theorem prime_32032215596496435569_g3_mp : modPowWithFuel 66 3 ((32032215596496435569 - 1) / 8779) 32032215596496435569 = 19055948494367874233 := by
  unfold modPowWithFuel
  have hm_not : ¬ (32032215596496435569 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 66 = 25 + (25 + (16)) by rfl]
  rw [modPowLoop_add 25 (25 + (16)), prime_32032215596496435569_g3_mp_s1]
  rw [modPowLoop_add 25 (16), prime_32032215596496435569_g3_mp_s2]
  exact prime_32032215596496435569_g3_mp_s3
private theorem prime_32032215596496435569_g3_chk : gcd (modPowWithFuel 66 3 ((32032215596496435569 - 1) / 8779) 32032215596496435569 - 1) 32032215596496435569 = 1 := by
  rw [prime_32032215596496435569_g3_mp]
  decide
private theorem prime_32032215596496435569_g4_mp_s1 :
    modPowStepN 25 (3 % 32032215596496435569) ((32032215596496435569 - 1) / 59497) 32032215596496435569 1 = (20830909379910052123, 16045084, 16728759927140518932) := by
  decide
private theorem prime_32032215596496435569_g4_mp_s2 :
    modPowStepN 25 20830909379910052123 16045084 32032215596496435569 16728759927140518932 = (29260716779971650620, 0, 9951308471991218880) := by
  decide
private theorem prime_32032215596496435569_g4_mp_s3 :
    modPowLoop 16 29260716779971650620 0 32032215596496435569 9951308471991218880 = 9951308471991218880 := by
  decide
private theorem prime_32032215596496435569_g4_mp : modPowWithFuel 66 3 ((32032215596496435569 - 1) / 59497) 32032215596496435569 = 9951308471991218880 := by
  unfold modPowWithFuel
  have hm_not : ¬ (32032215596496435569 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 66 = 25 + (25 + (16)) by rfl]
  rw [modPowLoop_add 25 (25 + (16)), prime_32032215596496435569_g4_mp_s1]
  rw [modPowLoop_add 25 (16), prime_32032215596496435569_g4_mp_s2]
  exact prime_32032215596496435569_g4_mp_s3
private theorem prime_32032215596496435569_g4_chk : gcd (modPowWithFuel 66 3 ((32032215596496435569 - 1) / 59497) 32032215596496435569 - 1) 32032215596496435569 = 1 := by
  rw [prime_32032215596496435569_g4_mp]
  decide
private theorem prime_32032215596496435569_cert : IsPrime 32032215596496435569 := by
  apply pocklington_list 32032215596496435569 66 3 [(2, 4), (137, 1), (8779, 1), (59497, 1)]
  · decide
  · decide
  · decide
  · exact prime_32032215596496435569_pow_chk
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, prime_32032215596496435569_g1_chk⟩
    · dsimp only; exact ⟨prime_137_cert, by decide, by decide, prime_32032215596496435569_g2_chk⟩
    · dsimp only; exact ⟨prime_8779_cert, by decide, by decide, prime_32032215596496435569_g3_chk⟩
    · dsimp only; exact ⟨prime_59497_cert, by decide, by decide, prime_32032215596496435569_g4_chk⟩
  · decide

private theorem prime_483869_cert : IsPrime 483869 := by
  apply pocklington_list 483869 20 2 [(2, 2), (7, 1), (11, 1), (1571, 1)]
  · decide
  · decide
  · decide
  · decide
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_7_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_11_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_1571_cert, by decide, by decide, by decide⟩
  · decide

private theorem prime_195677_cert : IsPrime 195677 := by
  apply pocklington_list 195677 19 2 [(2, 2), (13, 1), (53, 1)]
  · decide
  · decide
  · decide
  · decide
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_13_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_53_cert, by decide, by decide, by decide⟩
  · decide

private theorem prime_397073_cert : IsPrime 397073 := by
  apply pocklington_list 397073 20 3 [(2, 4), (13, 1), (23, 1)]
  · decide
  · decide
  · decide
  · decide
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_13_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_23_cert, by decide, by decide, by decide⟩
  · decide

private theorem prime_104827273_cert : IsPrime 104827273 := by
  apply pocklington_list 104827273 28 5 [(2, 3), (3, 1), (11, 1), (397073, 1)]
  · decide
  · decide
  · decide
  · decide
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_3_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_11_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_397073_cert, by decide, by decide, by decide⟩
  · decide

private theorem prime_41024572597643_pow_chk_s1 :
    modPowStepN 25 (2 % 41024572597643) (41024572597643 - 1) 41024572597643 1 = (9065420089118, 1222627, 37681243540106) := by
  decide
private theorem prime_41024572597643_pow_chk_s2 :
    modPowLoop 22 9065420089118 1222627 41024572597643 37681243540106 = 1 := by
  decide
private theorem prime_41024572597643_pow_chk : modPowWithFuel 47 2 (41024572597643 - 1) 41024572597643 = 1 := by
  unfold modPowWithFuel
  have hm_not : ¬ (41024572597643 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 47 = 25 + (22) by rfl]
  rw [modPowLoop_add 25 (22), prime_41024572597643_pow_chk_s1]
  exact prime_41024572597643_pow_chk_s2
private theorem prime_41024572597643_g1_mp_s1 :
    modPowStepN 25 (2 % 41024572597643) ((41024572597643 - 1) / 2) 41024572597643 1 = (9065420089118, 611313, 5721845086724) := by
  decide
private theorem prime_41024572597643_g1_mp_s2 :
    modPowLoop 22 9065420089118 611313 41024572597643 5721845086724 = 41024572597642 := by
  decide
private theorem prime_41024572597643_g1_mp : modPowWithFuel 47 2 ((41024572597643 - 1) / 2) 41024572597643 = 41024572597642 := by
  unfold modPowWithFuel
  have hm_not : ¬ (41024572597643 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 47 = 25 + (22) by rfl]
  rw [modPowLoop_add 25 (22), prime_41024572597643_g1_mp_s1]
  exact prime_41024572597643_g1_mp_s2
private theorem prime_41024572597643_g1_chk : gcd (modPowWithFuel 47 2 ((41024572597643 - 1) / 2) 41024572597643 - 1) 41024572597643 = 1 := by
  rw [prime_41024572597643_g1_mp]
  decide
private theorem prime_41024572597643_g2_mp_s1 :
    modPowStepN 25 (2 % 41024572597643) ((41024572597643 - 1) / 195677) 41024572597643 1 = (9065420089118, 6, 39589252324864) := by
  decide
private theorem prime_41024572597643_g2_mp_s2 :
    modPowLoop 22 9065420089118 6 41024572597643 39589252324864 = 23896559098779 := by
  decide
private theorem prime_41024572597643_g2_mp : modPowWithFuel 47 2 ((41024572597643 - 1) / 195677) 41024572597643 = 23896559098779 := by
  unfold modPowWithFuel
  have hm_not : ¬ (41024572597643 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 47 = 25 + (22) by rfl]
  rw [modPowLoop_add 25 (22), prime_41024572597643_g2_mp_s1]
  exact prime_41024572597643_g2_mp_s2
private theorem prime_41024572597643_g2_chk : gcd (modPowWithFuel 47 2 ((41024572597643 - 1) / 195677) 41024572597643 - 1) 41024572597643 = 1 := by
  rw [prime_41024572597643_g2_mp]
  decide
private theorem prime_41024572597643_g3_mp_s1 :
    modPowStepN 25 (2 % 41024572597643) ((41024572597643 - 1) / 104827273) 41024572597643 1 = (33719673815259, 0, 4055564192408) := by
  decide
private theorem prime_41024572597643_g3_mp_s2 :
    modPowLoop 22 33719673815259 0 41024572597643 4055564192408 = 4055564192408 := by
  decide
private theorem prime_41024572597643_g3_mp : modPowWithFuel 47 2 ((41024572597643 - 1) / 104827273) 41024572597643 = 4055564192408 := by
  unfold modPowWithFuel
  have hm_not : ¬ (41024572597643 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 47 = 25 + (22) by rfl]
  rw [modPowLoop_add 25 (22), prime_41024572597643_g3_mp_s1]
  exact prime_41024572597643_g3_mp_s2
private theorem prime_41024572597643_g3_chk : gcd (modPowWithFuel 47 2 ((41024572597643 - 1) / 104827273) 41024572597643 - 1) 41024572597643 = 1 := by
  rw [prime_41024572597643_g3_mp]
  decide
private theorem prime_41024572597643_cert : IsPrime 41024572597643 := by
  apply pocklington_list 41024572597643 47 2 [(2, 1), (195677, 1), (104827273, 1)]
  · decide
  · decide
  · decide
  · exact prime_41024572597643_pow_chk
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, prime_41024572597643_g1_chk⟩
    · dsimp only; exact ⟨prime_195677_cert, by decide, by decide, prime_41024572597643_g2_chk⟩
    · dsimp only; exact ⟨prime_104827273_cert, by decide, by decide, prime_41024572597643_g3_chk⟩
  · decide

private theorem prime_5439042183600204290159_pow_chk_s1 :
    modPowStepN 25 (11 % 5439042183600204290159) (5439042183600204290159 - 1) 5439042183600204290159 1 = (2918269874356377174601, 162096088635927, 4141506942955703268614) := by
  decide
private theorem prime_5439042183600204290159_pow_chk_s2 :
    modPowStepN 25 2918269874356377174601 162096088635927 5439042183600204290159 4141506942955703268614 = (1494013529545021142884, 4830839, 3156976948240641871385) := by
  decide
private theorem prime_5439042183600204290159_pow_chk_s3 :
    modPowLoop 24 1494013529545021142884 4830839 5439042183600204290159 3156976948240641871385 = 1 := by
  decide
private theorem prime_5439042183600204290159_pow_chk : modPowWithFuel 74 11 (5439042183600204290159 - 1) 5439042183600204290159 = 1 := by
  unfold modPowWithFuel
  have hm_not : ¬ (5439042183600204290159 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 74 = 25 + (25 + (24)) by rfl]
  rw [modPowLoop_add 25 (25 + (24)), prime_5439042183600204290159_pow_chk_s1]
  rw [modPowLoop_add 25 (24), prime_5439042183600204290159_pow_chk_s2]
  exact prime_5439042183600204290159_pow_chk_s3
private theorem prime_5439042183600204290159_g1_mp_s1 :
    modPowStepN 25 (11 % 5439042183600204290159) ((5439042183600204290159 - 1) / 2) 5439042183600204290159 1 = (2918269874356377174601, 81048044317963, 3100759506859700724898) := by
  decide
private theorem prime_5439042183600204290159_g1_mp_s2 :
    modPowStepN 25 2918269874356377174601 81048044317963 5439042183600204290159 3100759506859700724898 = (1494013529545021142884, 2415419, 4045272495325188669118) := by
  decide
private theorem prime_5439042183600204290159_g1_mp_s3 :
    modPowLoop 24 1494013529545021142884 2415419 5439042183600204290159 4045272495325188669118 = 5439042183600204290158 := by
  decide
private theorem prime_5439042183600204290159_g1_mp : modPowWithFuel 74 11 ((5439042183600204290159 - 1) / 2) 5439042183600204290159 = 5439042183600204290158 := by
  unfold modPowWithFuel
  have hm_not : ¬ (5439042183600204290159 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 74 = 25 + (25 + (24)) by rfl]
  rw [modPowLoop_add 25 (25 + (24)), prime_5439042183600204290159_g1_mp_s1]
  rw [modPowLoop_add 25 (24), prime_5439042183600204290159_g1_mp_s2]
  exact prime_5439042183600204290159_g1_mp_s3
private theorem prime_5439042183600204290159_g1_chk : gcd (modPowWithFuel 74 11 ((5439042183600204290159 - 1) / 2) 5439042183600204290159 - 1) 5439042183600204290159 = 1 := by
  rw [prime_5439042183600204290159_g1_mp]
  decide
private theorem prime_5439042183600204290159_g2_mp_s1 :
    modPowStepN 25 (11 % 5439042183600204290159) ((5439042183600204290159 - 1) / 137) 5439042183600204290159 1 = (2918269874356377174601, 1183183128729, 14677487009443227658) := by
  decide
private theorem prime_5439042183600204290159_g2_mp_s2 :
    modPowStepN 25 2918269874356377174601 1183183128729 5439042183600204290159 14677487009443227658 = (1494013529545021142884, 35261, 2630647032765380824260) := by
  decide
private theorem prime_5439042183600204290159_g2_mp_s3 :
    modPowLoop 24 1494013529545021142884 35261 5439042183600204290159 2630647032765380824260 = 137438953472 := by
  decide
private theorem prime_5439042183600204290159_g2_mp : modPowWithFuel 74 11 ((5439042183600204290159 - 1) / 137) 5439042183600204290159 = 137438953472 := by
  unfold modPowWithFuel
  have hm_not : ¬ (5439042183600204290159 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 74 = 25 + (25 + (24)) by rfl]
  rw [modPowLoop_add 25 (25 + (24)), prime_5439042183600204290159_g2_mp_s1]
  rw [modPowLoop_add 25 (24), prime_5439042183600204290159_g2_mp_s2]
  exact prime_5439042183600204290159_g2_mp_s3
private theorem prime_5439042183600204290159_g2_chk : gcd (modPowWithFuel 74 11 ((5439042183600204290159 - 1) / 137) 5439042183600204290159 - 1) 5439042183600204290159 = 1 := by
  rw [prime_5439042183600204290159_g2_mp]
  decide
private theorem prime_5439042183600204290159_g3_mp_s1 :
    modPowStepN 25 (11 % 5439042183600204290159) ((5439042183600204290159 - 1) / 483869) 5439042183600204290159 1 = (2918269874356377174601, 334999945, 1641929684075269833749) := by
  decide
private theorem prime_5439042183600204290159_g3_mp_s2 :
    modPowStepN 25 2918269874356377174601 334999945 5439042183600204290159 1641929684075269833749 = (1494013529545021142884, 9, 227772827630346078307) := by
  decide
private theorem prime_5439042183600204290159_g3_mp_s3 :
    modPowLoop 24 1494013529545021142884 9 5439042183600204290159 227772827630346078307 = 2645498478345813407320 := by
  decide
private theorem prime_5439042183600204290159_g3_mp : modPowWithFuel 74 11 ((5439042183600204290159 - 1) / 483869) 5439042183600204290159 = 2645498478345813407320 := by
  unfold modPowWithFuel
  have hm_not : ¬ (5439042183600204290159 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 74 = 25 + (25 + (24)) by rfl]
  rw [modPowLoop_add 25 (25 + (24)), prime_5439042183600204290159_g3_mp_s1]
  rw [modPowLoop_add 25 (24), prime_5439042183600204290159_g3_mp_s2]
  exact prime_5439042183600204290159_g3_mp_s3
private theorem prime_5439042183600204290159_g3_chk : gcd (modPowWithFuel 74 11 ((5439042183600204290159 - 1) / 483869) 5439042183600204290159 - 1) 5439042183600204290159 = 1 := by
  rw [prime_5439042183600204290159_g3_mp]
  decide
private theorem prime_5439042183600204290159_g4_mp_s1 :
    modPowStepN 25 (11 % 5439042183600204290159) ((5439042183600204290159 - 1) / 41024572597643) 5439042183600204290159 1 = (2918269874356377174601, 3, 1834958375362229067573) := by
  decide
private theorem prime_5439042183600204290159_g4_mp_s2 :
    modPowStepN 25 2918269874356377174601 3 5439042183600204290159 1834958375362229067573 = (3281354122553226037598, 0, 4950430080544721340806) := by
  decide
private theorem prime_5439042183600204290159_g4_mp_s3 :
    modPowLoop 24 3281354122553226037598 0 5439042183600204290159 4950430080544721340806 = 4950430080544721340806 := by
  decide
private theorem prime_5439042183600204290159_g4_mp : modPowWithFuel 74 11 ((5439042183600204290159 - 1) / 41024572597643) 5439042183600204290159 = 4950430080544721340806 := by
  unfold modPowWithFuel
  have hm_not : ¬ (5439042183600204290159 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 74 = 25 + (25 + (24)) by rfl]
  rw [modPowLoop_add 25 (25 + (24)), prime_5439042183600204290159_g4_mp_s1]
  rw [modPowLoop_add 25 (24), prime_5439042183600204290159_g4_mp_s2]
  exact prime_5439042183600204290159_g4_mp_s3
private theorem prime_5439042183600204290159_g4_chk : gcd (modPowWithFuel 74 11 ((5439042183600204290159 - 1) / 41024572597643) 5439042183600204290159 - 1) 5439042183600204290159 = 1 := by
  rw [prime_5439042183600204290159_g4_mp]
  decide
private theorem prime_5439042183600204290159_cert : IsPrime 5439042183600204290159 := by
  apply pocklington_list 5439042183600204290159 74 11 [(2, 1), (137, 1), (483869, 1), (41024572597643, 1)]
  · decide
  · decide
  · decide
  · exact prime_5439042183600204290159_pow_chk
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, prime_5439042183600204290159_g1_chk⟩
    · dsimp only; exact ⟨prime_137_cert, by decide, by decide, prime_5439042183600204290159_g2_chk⟩
    · dsimp only; exact ⟨prime_483869_cert, by decide, by decide, prime_5439042183600204290159_g3_chk⟩
    · dsimp only; exact ⟨prime_41024572597643_cert, by decide, by decide, prime_5439042183600204290159_g4_chk⟩
  · decide

theorem pow2_k137_p1_is_prime : IsPrime 32032215596496435569 := prime_32032215596496435569_cert
theorem pow2_k137_p2_is_prime : IsPrime 5439042183600204290159 := prime_5439042183600204290159_cert
private theorem k137_carry_2_2_chk_s1 :
    kummerStepN 25 2 (2 ^ 137 - 2) 2 0 0 = (0, 5192296858534827628530496329220095, 1, 24) := by
  decide
private theorem k137_carry_2_2_chk_s2 :
    kummerStepN 25 0 5192296858534827628530496329220095 2 1 24 = (0, 154742504910672534362390527, 1, 49) := by
  decide
private theorem k137_carry_2_2_chk_s3 :
    kummerStepN 25 0 154742504910672534362390527 2 1 49 = (0, 4611686018427387903, 1, 74) := by
  decide
private theorem k137_carry_2_2_chk_s4 :
    kummerStepN 25 0 4611686018427387903 2 1 74 = (0, 137438953471, 1, 99) := by
  decide
private theorem k137_carry_2_2_chk_s5 :
    kummerStepN 25 0 137438953471 2 1 99 = (0, 4095, 1, 124) := by
  decide
private theorem k137_carry_2_2_chk_s6 :
    kummerCarryLoop 14 0 4095 2 1 124 = 136 := by
  decide
private theorem k137_carry_2_2_chk : kummerCarryCount (2 ^ 137) 2 2 = 136 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 2 > 2 ^ 137) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  rw [show 137 + 2 = 25 + (25 + (25 + (25 + (25 + (14))))) by rfl]
  rw [kummerCarryLoop_add 25 (25 + (25 + (25 + (25 + (14))))), k137_carry_2_2_chk_s1]
  rw [kummerCarryLoop_add 25 (25 + (25 + (25 + (14)))), k137_carry_2_2_chk_s2]
  rw [kummerCarryLoop_add 25 (25 + (25 + (14))), k137_carry_2_2_chk_s3]
  rw [kummerCarryLoop_add 25 (25 + (14)), k137_carry_2_2_chk_s4]
  rw [kummerCarryLoop_add 25 (14), k137_carry_2_2_chk_s5]
  exact k137_carry_2_2_chk_s6
private theorem k137_carry_j_2_chk_s1 :
    kummerStepN 25 16141961986503368055107762054812561012816 (2 ^ 137 - 16141961986503368055107762054812561012816) 2 0 0 = (481067955091696025583379329884426, 4711228903443131602947116999335669, 1, 21) := by
  decide
private theorem k137_carry_j_2_chk_s2 :
    kummerStepN 25 481067955091696025583379329884426 4711228903443131602947116999335669 2 1 21 = (14336942288032055663567165, 140405562622640478698823362, 1, 46) := by
  decide
private theorem k137_carry_j_2_chk_s3 :
    kummerStepN 25 14336942288032055663567165 140405562622640478698823362 2 1 46 = (427274176121713389, 4184411842305674514, 1, 71) := by
  decide
private theorem k137_carry_j_2_chk_s4 :
    kummerStepN 25 427274176121713389 4184411842305674514 2 1 71 = (12733762744, 124705190727, 1, 96) := by
  decide
private theorem k137_carry_j_2_chk_s5 :
    kummerStepN 25 12733762744 124705190727 2 1 96 = (379, 3716, 1, 121) := by
  decide
private theorem k137_carry_j_2_chk_s6 :
    kummerCarryLoop 14 379 3716 2 1 121 = 133 := by
  decide
private theorem k137_carry_j_2_chk : kummerCarryCount (2 ^ 137) 16141961986503368055107762054812561012816 2 = 133 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 16141961986503368055107762054812561012816 > 2 ^ 137) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  rw [show 137 + 2 = 25 + (25 + (25 + (25 + (25 + (14))))) by rfl]
  rw [kummerCarryLoop_add 25 (25 + (25 + (25 + (25 + (14))))), k137_carry_j_2_chk_s1]
  rw [kummerCarryLoop_add 25 (25 + (25 + (25 + (14)))), k137_carry_j_2_chk_s2]
  rw [kummerCarryLoop_add 25 (25 + (25 + (14))), k137_carry_j_2_chk_s3]
  rw [kummerCarryLoop_add 25 (25 + (14)), k137_carry_j_2_chk_s4]
  rw [kummerCarryLoop_add 25 (14), k137_carry_j_2_chk_s5]
  exact k137_carry_j_2_chk_s6
private theorem k137_carry_p1_chk : kummerCarryCount (2 ^ 137) 16141961986503368055107762054812561012816 32032215596496435569 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide
private theorem k137_carry_p2_chk : kummerCarryCount (2 ^ 137) 16141961986503368055107762054812561012816 5439042183600204290159 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide
theorem strict_2pow137_kernel_check :
    kummerCarryCount (2 ^ 137) 2 2 = 136 /\
    kummerCarryCount (2 ^ 137) 16141961986503368055107762054812561012816 2 = 133 /\
    (kummerCarryCount (2 ^ 137) 16141961986503368055107762054812561012816 32032215596496435569 = 0 /\ IsPrime 32032215596496435569 /\ 32032215596496435569 ∣ (2 ^ 137 - 1)) /\
    (kummerCarryCount (2 ^ 137) 16141961986503368055107762054812561012816 5439042183600204290159 = 0 /\ IsPrime 5439042183600204290159 /\ 5439042183600204290159 ∣ (2 ^ 137 - 1)) := by
  refine ⟨k137_carry_2_2_chk, k137_carry_j_2_chk, ?_⟩
  refine ⟨⟨k137_carry_p1_chk, pow2_k137_p1_is_prime, by decide⟩, ?_⟩
  exact ⟨k137_carry_p2_chk, pow2_k137_p2_is_prime, by decide⟩

end Erdos699R07
