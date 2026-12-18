/-
  Erdos699R07/StrictCerts149.lean
  Pure Lean 4 (Init-only) Pocklington + Kummer strict witness certificates for 2^149
-/

import Erdos699R07.PocklingtonCore

namespace Erdos699R07

private theorem prime_2_cert : IsPrime 2 := isPrimeNat_sound 2 (by decide)
private theorem prime_3_cert : IsPrime 3 := isPrimeNat_sound 3 (by decide)
private theorem prime_5_cert : IsPrime 5 := isPrimeNat_sound 5 (by decide)
private theorem prime_7_cert : IsPrime 7 := isPrimeNat_sound 7 (by decide)
private theorem prime_11_cert : IsPrime 11 := isPrimeNat_sound 11 (by decide)
private theorem prime_13_cert : IsPrime 13 := isPrimeNat_sound 13 (by decide)
private theorem prime_17_cert : IsPrime 17 := isPrimeNat_sound 17 (by decide)
private theorem prime_19_cert : IsPrime 19 := isPrimeNat_sound 19 (by decide)
private theorem prime_71_cert : IsPrime 71 := isPrimeNat_sound 71 (by decide)
private theorem prime_83_cert : IsPrime 83 := isPrimeNat_sound 83 (by decide)
private theorem prime_149_cert : IsPrime 149 := isPrimeNat_sound 149 (by decide)
private theorem prime_181_cert : IsPrime 181 := isPrimeNat_sound 181 (by decide)
private theorem prime_193_cert : IsPrime 193 := isPrimeNat_sound 193 (by decide)
private theorem prime_307_cert : IsPrime 307 := isPrimeNat_sound 307 (by decide)
private theorem prime_3581_cert : IsPrime 3581 := isPrimeNat_sound 3581 (by decide)
private theorem prime_7673_cert : IsPrime 7673 := isPrimeNat_sound 7673 (by decide)

private theorem prime_344263_cert : IsPrime 344263 := by
  apply pocklington_list 344263 20 6 [(2, 1), (3, 1), (181, 1)]
  · decide
  · decide
  · decide
  · decide
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_3_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_181_cert, by decide, by decide, by decide⟩
  · decide

private theorem prime_7175817973_cert : IsPrime 7175817973 := by
  apply pocklington_list 7175817973 34 2 [(2, 2), (3, 3), (193, 1), (344263, 1)]
  · decide
  · decide
  · decide
  · decide
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_3_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_193_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_344263_cert, by decide, by decide, by decide⟩
  · decide

private theorem prime_37888318897441_pow_chk_s1 :
    modPowStepN 25 (14 % 37888318897441) (37888318897441 - 1) 37888318897441 1 = (34012129169906, 1129159, 4786374480711) := by
  decide
private theorem prime_37888318897441_pow_chk_s2 :
    modPowLoop 22 34012129169906 1129159 37888318897441 4786374480711 = 1 := by
  decide
private theorem prime_37888318897441_pow_chk : modPowWithFuel 47 14 (37888318897441 - 1) 37888318897441 = 1 := by
  unfold modPowWithFuel
  have hm_not : ¬ (37888318897441 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 47 = 25 + (22) by rfl]
  rw [modPowLoop_add 25 (22), prime_37888318897441_pow_chk_s1]
  exact prime_37888318897441_pow_chk_s2
private theorem prime_37888318897441_g1_mp_s1 :
    modPowStepN 25 (14 % 37888318897441) ((37888318897441 - 1) / 2) 37888318897441 1 = (34012129169906, 564579, 32808663093928) := by
  decide
private theorem prime_37888318897441_g1_mp_s2 :
    modPowLoop 22 34012129169906 564579 37888318897441 32808663093928 = 37888318897440 := by
  decide
private theorem prime_37888318897441_g1_mp : modPowWithFuel 47 14 ((37888318897441 - 1) / 2) 37888318897441 = 37888318897440 := by
  unfold modPowWithFuel
  have hm_not : ¬ (37888318897441 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 47 = 25 + (22) by rfl]
  rw [modPowLoop_add 25 (22), prime_37888318897441_g1_mp_s1]
  exact prime_37888318897441_g1_mp_s2
private theorem prime_37888318897441_g1_chk : gcd (modPowWithFuel 47 14 ((37888318897441 - 1) / 2) 37888318897441 - 1) 37888318897441 = 1 := by
  rw [prime_37888318897441_g1_mp]
  decide
private theorem prime_37888318897441_g2_mp_s1 :
    modPowStepN 25 (14 % 37888318897441) ((37888318897441 - 1) / 3) 37888318897441 1 = (34012129169906, 376386, 16851565543285) := by
  decide
private theorem prime_37888318897441_g2_mp_s2 :
    modPowLoop 22 34012129169906 376386 37888318897441 16851565543285 = 31388033794708 := by
  decide
private theorem prime_37888318897441_g2_mp : modPowWithFuel 47 14 ((37888318897441 - 1) / 3) 37888318897441 = 31388033794708 := by
  unfold modPowWithFuel
  have hm_not : ¬ (37888318897441 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 47 = 25 + (22) by rfl]
  rw [modPowLoop_add 25 (22), prime_37888318897441_g2_mp_s1]
  exact prime_37888318897441_g2_mp_s2
private theorem prime_37888318897441_g2_chk : gcd (modPowWithFuel 47 14 ((37888318897441 - 1) / 3) 37888318897441 - 1) 37888318897441 = 1 := by
  rw [prime_37888318897441_g2_mp]
  decide
private theorem prime_37888318897441_g3_mp_s1 :
    modPowStepN 25 (14 % 37888318897441) ((37888318897441 - 1) / 5) 37888318897441 1 = (34012129169906, 225831, 16480312889474) := by
  decide
private theorem prime_37888318897441_g3_mp_s2 :
    modPowLoop 22 34012129169906 225831 37888318897441 16480312889474 = 27463186410530 := by
  decide
private theorem prime_37888318897441_g3_mp : modPowWithFuel 47 14 ((37888318897441 - 1) / 5) 37888318897441 = 27463186410530 := by
  unfold modPowWithFuel
  have hm_not : ¬ (37888318897441 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 47 = 25 + (22) by rfl]
  rw [modPowLoop_add 25 (22), prime_37888318897441_g3_mp_s1]
  exact prime_37888318897441_g3_mp_s2
private theorem prime_37888318897441_g3_chk : gcd (modPowWithFuel 47 14 ((37888318897441 - 1) / 5) 37888318897441 - 1) 37888318897441 = 1 := by
  rw [prime_37888318897441_g3_mp]
  decide
private theorem prime_37888318897441_g4_mp_s1 :
    modPowStepN 25 (14 % 37888318897441) ((37888318897441 - 1) / 11) 37888318897441 1 = (34012129169906, 102650, 34672462674934) := by
  decide
private theorem prime_37888318897441_g4_mp_s2 :
    modPowLoop 22 34012129169906 102650 37888318897441 34672462674934 = 14482554517136 := by
  decide
private theorem prime_37888318897441_g4_mp : modPowWithFuel 47 14 ((37888318897441 - 1) / 11) 37888318897441 = 14482554517136 := by
  unfold modPowWithFuel
  have hm_not : ¬ (37888318897441 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 47 = 25 + (22) by rfl]
  rw [modPowLoop_add 25 (22), prime_37888318897441_g4_mp_s1]
  exact prime_37888318897441_g4_mp_s2
private theorem prime_37888318897441_g4_chk : gcd (modPowWithFuel 47 14 ((37888318897441 - 1) / 11) 37888318897441 - 1) 37888318897441 = 1 := by
  rw [prime_37888318897441_g4_mp]
  decide
private theorem prime_37888318897441_g5_mp_s1 :
    modPowStepN 25 (14 % 37888318897441) ((37888318897441 - 1) / 7175817973) 37888318897441 1 = (27166973388016, 0, 32143069359575) := by
  decide
private theorem prime_37888318897441_g5_mp_s2 :
    modPowLoop 22 27166973388016 0 37888318897441 32143069359575 = 32143069359575 := by
  decide
private theorem prime_37888318897441_g5_mp : modPowWithFuel 47 14 ((37888318897441 - 1) / 7175817973) 37888318897441 = 32143069359575 := by
  unfold modPowWithFuel
  have hm_not : ¬ (37888318897441 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 47 = 25 + (22) by rfl]
  rw [modPowLoop_add 25 (22), prime_37888318897441_g5_mp_s1]
  exact prime_37888318897441_g5_mp_s2
private theorem prime_37888318897441_g5_chk : gcd (modPowWithFuel 47 14 ((37888318897441 - 1) / 7175817973) 37888318897441 - 1) 37888318897441 = 1 := by
  rw [prime_37888318897441_g5_mp]
  decide
private theorem prime_37888318897441_cert : IsPrime 37888318897441 := by
  apply pocklington_list 37888318897441 47 14 [(2, 5), (3, 1), (5, 1), (11, 1), (7175817973, 1)]
  · decide
  · decide
  · decide
  · exact prime_37888318897441_pow_chk
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, prime_37888318897441_g1_chk⟩
    · dsimp only; exact ⟨prime_3_cert, by decide, by decide, prime_37888318897441_g2_chk⟩
    · dsimp only; exact ⟨prime_5_cert, by decide, by decide, prime_37888318897441_g3_chk⟩
    · dsimp only; exact ⟨prime_11_cert, by decide, by decide, prime_37888318897441_g4_chk⟩
    · dsimp only; exact ⟨prime_7175817973_cert, by decide, by decide, prime_37888318897441_g5_chk⟩
  · decide

private theorem prime_86656268566282183151_pow_chk_s1 :
    modPowStepN 25 (11 % 86656268566282183151) (86656268566282183151 - 1) 86656268566282183151 1 = (17906336089319362595, 2582558052727, 62313585934929155656) := by
  decide
private theorem prime_86656268566282183151_pow_chk_s2 :
    modPowStepN 25 17906336089319362595 2582558052727 86656268566282183151 62313585934929155656 = (17774096789717105360, 76966, 63837319650206023663) := by
  decide
private theorem prime_86656268566282183151_pow_chk_s3 :
    modPowLoop 18 17774096789717105360 76966 86656268566282183151 63837319650206023663 = 1 := by
  decide
private theorem prime_86656268566282183151_pow_chk : modPowWithFuel 68 11 (86656268566282183151 - 1) 86656268566282183151 = 1 := by
  unfold modPowWithFuel
  have hm_not : ¬ (86656268566282183151 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 68 = 25 + (25 + (18)) by rfl]
  rw [modPowLoop_add 25 (25 + (18)), prime_86656268566282183151_pow_chk_s1]
  rw [modPowLoop_add 25 (18), prime_86656268566282183151_pow_chk_s2]
  exact prime_86656268566282183151_pow_chk_s3
private theorem prime_86656268566282183151_g1_mp_s1 :
    modPowStepN 25 (11 % 86656268566282183151) ((86656268566282183151 - 1) / 2) 86656268566282183151 1 = (17906336089319362595, 1291279026363, 50116186606728148561) := by
  decide
private theorem prime_86656268566282183151_g1_mp_s2 :
    modPowStepN 25 17906336089319362595 1291279026363 86656268566282183151 50116186606728148561 = (17774096789717105360, 38483, 18102711427329437435) := by
  decide
private theorem prime_86656268566282183151_g1_mp_s3 :
    modPowLoop 18 17774096789717105360 38483 86656268566282183151 18102711427329437435 = 86656268566282183150 := by
  decide
private theorem prime_86656268566282183151_g1_mp : modPowWithFuel 68 11 ((86656268566282183151 - 1) / 2) 86656268566282183151 = 86656268566282183150 := by
  unfold modPowWithFuel
  have hm_not : ¬ (86656268566282183151 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 68 = 25 + (25 + (18)) by rfl]
  rw [modPowLoop_add 25 (25 + (18)), prime_86656268566282183151_g1_mp_s1]
  rw [modPowLoop_add 25 (18), prime_86656268566282183151_g1_mp_s2]
  exact prime_86656268566282183151_g1_mp_s3
private theorem prime_86656268566282183151_g1_chk : gcd (modPowWithFuel 68 11 ((86656268566282183151 - 1) / 2) 86656268566282183151 - 1) 86656268566282183151 = 1 := by
  rw [prime_86656268566282183151_g1_mp]
  decide
private theorem prime_86656268566282183151_g2_mp_s1 :
    modPowStepN 25 (11 % 86656268566282183151) ((86656268566282183151 - 1) / 5) 86656268566282183151 1 = (17906336089319362595, 516511610545, 13823901184305449875) := by
  decide
private theorem prime_86656268566282183151_g2_mp_s2 :
    modPowStepN 25 17906336089319362595 516511610545 86656268566282183151 13823901184305449875 = (17774096789717105360, 15393, 5483614220676825038) := by
  decide
private theorem prime_86656268566282183151_g2_mp_s3 :
    modPowLoop 18 17774096789717105360 15393 86656268566282183151 5483614220676825038 = 40477303293739409110 := by
  decide
private theorem prime_86656268566282183151_g2_mp : modPowWithFuel 68 11 ((86656268566282183151 - 1) / 5) 86656268566282183151 = 40477303293739409110 := by
  unfold modPowWithFuel
  have hm_not : ¬ (86656268566282183151 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 68 = 25 + (25 + (18)) by rfl]
  rw [modPowLoop_add 25 (25 + (18)), prime_86656268566282183151_g2_mp_s1]
  rw [modPowLoop_add 25 (18), prime_86656268566282183151_g2_mp_s2]
  exact prime_86656268566282183151_g2_mp_s3
private theorem prime_86656268566282183151_g2_chk : gcd (modPowWithFuel 68 11 ((86656268566282183151 - 1) / 5) 86656268566282183151 - 1) 86656268566282183151 = 1 := by
  rw [prime_86656268566282183151_g2_mp]
  decide
private theorem prime_86656268566282183151_g3_mp_s1 :
    modPowStepN 25 (11 % 86656268566282183151) ((86656268566282183151 - 1) / 149) 86656268566282183151 1 = (17906336089319362595, 17332604380, 77198531018128732079) := by
  decide
private theorem prime_86656268566282183151_g3_mp_s2 :
    modPowStepN 25 17906336089319362595 17332604380 86656268566282183151 77198531018128732079 = (17774096789717105360, 516, 21060139809213926644) := by
  decide
private theorem prime_86656268566282183151_g3_mp_s3 :
    modPowLoop 18 17774096789717105360 516 86656268566282183151 21060139809213926644 = 1024 := by
  decide
private theorem prime_86656268566282183151_g3_mp : modPowWithFuel 68 11 ((86656268566282183151 - 1) / 149) 86656268566282183151 = 1024 := by
  unfold modPowWithFuel
  have hm_not : ¬ (86656268566282183151 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 68 = 25 + (25 + (18)) by rfl]
  rw [modPowLoop_add 25 (25 + (18)), prime_86656268566282183151_g3_mp_s1]
  rw [modPowLoop_add 25 (18), prime_86656268566282183151_g3_mp_s2]
  exact prime_86656268566282183151_g3_mp_s3
private theorem prime_86656268566282183151_g3_chk : gcd (modPowWithFuel 68 11 ((86656268566282183151 - 1) / 149) 86656268566282183151 - 1) 86656268566282183151 = 1 := by
  rw [prime_86656268566282183151_g3_mp]
  decide
private theorem prime_86656268566282183151_g4_mp_s1 :
    modPowStepN 25 (11 % 86656268566282183151) ((86656268566282183151 - 1) / 307) 86656268566282183151 1 = (17906336089319362595, 8412241214, 54707849788176397109) := by
  decide
private theorem prime_86656268566282183151_g4_mp_s2 :
    modPowStepN 25 17906336089319362595 8412241214 86656268566282183151 54707849788176397109 = (17774096789717105360, 250, 28371267362406800287) := by
  decide
private theorem prime_86656268566282183151_g4_mp_s3 :
    modPowLoop 18 17774096789717105360 250 86656268566282183151 28371267362406800287 = 9418815289878390401 := by
  decide
private theorem prime_86656268566282183151_g4_mp : modPowWithFuel 68 11 ((86656268566282183151 - 1) / 307) 86656268566282183151 = 9418815289878390401 := by
  unfold modPowWithFuel
  have hm_not : ¬ (86656268566282183151 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 68 = 25 + (25 + (18)) by rfl]
  rw [modPowLoop_add 25 (25 + (18)), prime_86656268566282183151_g4_mp_s1]
  rw [modPowLoop_add 25 (18), prime_86656268566282183151_g4_mp_s2]
  exact prime_86656268566282183151_g4_mp_s3
private theorem prime_86656268566282183151_g4_chk : gcd (modPowWithFuel 68 11 ((86656268566282183151 - 1) / 307) 86656268566282183151 - 1) 86656268566282183151 = 1 := by
  rw [prime_86656268566282183151_g4_mp]
  decide
private theorem prime_86656268566282183151_g5_mp_s1 :
    modPowStepN 25 (11 % 86656268566282183151) ((86656268566282183151 - 1) / 37888318897441) 86656268566282183151 1 = (54891220065150498102, 0, 19323810567415788038) := by
  decide
private theorem prime_86656268566282183151_g5_mp_s2 :
    modPowStepN 25 54891220065150498102 0 86656268566282183151 19323810567415788038 = (54891220065150498102, 0, 19323810567415788038) := by
  decide
private theorem prime_86656268566282183151_g5_mp_s3 :
    modPowLoop 18 54891220065150498102 0 86656268566282183151 19323810567415788038 = 19323810567415788038 := by
  decide
private theorem prime_86656268566282183151_g5_mp : modPowWithFuel 68 11 ((86656268566282183151 - 1) / 37888318897441) 86656268566282183151 = 19323810567415788038 := by
  unfold modPowWithFuel
  have hm_not : ¬ (86656268566282183151 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 68 = 25 + (25 + (18)) by rfl]
  rw [modPowLoop_add 25 (25 + (18)), prime_86656268566282183151_g5_mp_s1]
  rw [modPowLoop_add 25 (18), prime_86656268566282183151_g5_mp_s2]
  exact prime_86656268566282183151_g5_mp_s3
private theorem prime_86656268566282183151_g5_chk : gcd (modPowWithFuel 68 11 ((86656268566282183151 - 1) / 37888318897441) 86656268566282183151 - 1) 86656268566282183151 = 1 := by
  rw [prime_86656268566282183151_g5_mp]
  decide
private theorem prime_86656268566282183151_cert : IsPrime 86656268566282183151 := by
  apply pocklington_list 86656268566282183151 68 11 [(2, 1), (5, 2), (149, 1), (307, 1), (37888318897441, 1)]
  · decide
  · decide
  · decide
  · exact prime_86656268566282183151_pow_chk
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, prime_86656268566282183151_g1_chk⟩
    · dsimp only; exact ⟨prime_5_cert, by decide, by decide, prime_86656268566282183151_g2_chk⟩
    · dsimp only; exact ⟨prime_149_cert, by decide, by decide, prime_86656268566282183151_g3_chk⟩
    · dsimp only; exact ⟨prime_307_cert, by decide, by decide, prime_86656268566282183151_g4_chk⟩
    · dsimp only; exact ⟨prime_37888318897441_cert, by decide, by decide, prime_86656268566282183151_g5_chk⟩
  · decide

private theorem prime_21487_cert : IsPrime 21487 := by
  apply pocklington_list 21487 16 3 [(2, 1), (3, 1), (3581, 1)]
  · decide
  · decide
  · decide
  · decide
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_3_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_3581_cert, by decide, by decide, by decide⟩
  · decide

private theorem prime_174775259_cert : IsPrime 174775259 := by
  apply pocklington_list 174775259 29 2 [(2, 1), (7, 2), (83, 1), (21487, 1)]
  · decide
  · decide
  · decide
  · decide
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_7_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_83_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_21487_cert, by decide, by decide, by decide⟩
  · decide

private theorem prime_3145954663_cert : IsPrime 3145954663 := by
  apply pocklington_list 3145954663 33 3 [(2, 1), (3, 2), (174775259, 1)]
  · decide
  · decide
  · decide
  · decide
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_3_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_174775259_cert, by decide, by decide, by decide⟩
  · decide

private theorem prime_572381836983566689_pow_chk_s1 :
    modPowStepN 25 (11 % 572381836983566689) (572381836983566689 - 1) 572381836983566689 1 = (288648714637046780, 17058308034, 6356875812587978) := by
  decide
private theorem prime_572381836983566689_pow_chk_s2 :
    modPowStepN 25 288648714637046780 17058308034 572381836983566689 6356875812587978 = (497772621092516557, 508, 241405839181221712) := by
  decide
private theorem prime_572381836983566689_pow_chk_s3 :
    modPowLoop 10 497772621092516557 508 572381836983566689 241405839181221712 = 1 := by
  decide
private theorem prime_572381836983566689_pow_chk : modPowWithFuel 60 11 (572381836983566689 - 1) 572381836983566689 = 1 := by
  unfold modPowWithFuel
  have hm_not : ¬ (572381836983566689 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 60 = 25 + (25 + (10)) by rfl]
  rw [modPowLoop_add 25 (25 + (10)), prime_572381836983566689_pow_chk_s1]
  rw [modPowLoop_add 25 (10), prime_572381836983566689_pow_chk_s2]
  exact prime_572381836983566689_pow_chk_s3
private theorem prime_572381836983566689_g1_mp_s1 :
    modPowStepN 25 (11 % 572381836983566689) ((572381836983566689 - 1) / 2) 572381836983566689 1 = (288648714637046780, 8529154017, 428607320987957697) := by
  decide
private theorem prime_572381836983566689_g1_mp_s2 :
    modPowStepN 25 288648714637046780 8529154017 572381836983566689 428607320987957697 = (497772621092516557, 254, 120561651793912538) := by
  decide
private theorem prime_572381836983566689_g1_mp_s3 :
    modPowLoop 10 497772621092516557 254 572381836983566689 120561651793912538 = 572381836983566688 := by
  decide
private theorem prime_572381836983566689_g1_mp : modPowWithFuel 60 11 ((572381836983566689 - 1) / 2) 572381836983566689 = 572381836983566688 := by
  unfold modPowWithFuel
  have hm_not : ¬ (572381836983566689 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 60 = 25 + (25 + (10)) by rfl]
  rw [modPowLoop_add 25 (25 + (10)), prime_572381836983566689_g1_mp_s1]
  rw [modPowLoop_add 25 (10), prime_572381836983566689_g1_mp_s2]
  exact prime_572381836983566689_g1_mp_s3
private theorem prime_572381836983566689_g1_chk : gcd (modPowWithFuel 60 11 ((572381836983566689 - 1) / 2) 572381836983566689 - 1) 572381836983566689 = 1 := by
  rw [prime_572381836983566689_g1_mp]
  decide
private theorem prime_572381836983566689_g2_mp_s1 :
    modPowStepN 25 (11 % 572381836983566689) ((572381836983566689 - 1) / 3) 572381836983566689 1 = (288648714637046780, 5686102678, 191141100807215603) := by
  decide
private theorem prime_572381836983566689_g2_mp_s2 :
    modPowStepN 25 288648714637046780 5686102678 572381836983566689 191141100807215603 = (497772621092516557, 169, 182241935440509883) := by
  decide
private theorem prime_572381836983566689_g2_mp_s3 :
    modPowLoop 10 497772621092516557 169 572381836983566689 182241935440509883 = 455390858852638880 := by
  decide
private theorem prime_572381836983566689_g2_mp : modPowWithFuel 60 11 ((572381836983566689 - 1) / 3) 572381836983566689 = 455390858852638880 := by
  unfold modPowWithFuel
  have hm_not : ¬ (572381836983566689 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 60 = 25 + (25 + (10)) by rfl]
  rw [modPowLoop_add 25 (25 + (10)), prime_572381836983566689_g2_mp_s1]
  rw [modPowLoop_add 25 (10), prime_572381836983566689_g2_mp_s2]
  exact prime_572381836983566689_g2_mp_s3
private theorem prime_572381836983566689_g2_chk : gcd (modPowWithFuel 60 11 ((572381836983566689 - 1) / 3) 572381836983566689 - 1) 572381836983566689 = 1 := by
  rw [prime_572381836983566689_g2_mp]
  decide
private theorem prime_572381836983566689_g3_mp_s1 :
    modPowStepN 25 (11 % 572381836983566689) ((572381836983566689 - 1) / 13) 572381836983566689 1 = (288648714637046780, 1312177541, 255698475525249913) := by
  decide
private theorem prime_572381836983566689_g3_mp_s2 :
    modPowStepN 25 288648714637046780 1312177541 572381836983566689 255698475525249913 = (497772621092516557, 39, 279179053346519159) := by
  decide
private theorem prime_572381836983566689_g3_mp_s3 :
    modPowLoop 10 497772621092516557 39 572381836983566689 279179053346519159 = 133778365164533582 := by
  decide
private theorem prime_572381836983566689_g3_mp : modPowWithFuel 60 11 ((572381836983566689 - 1) / 13) 572381836983566689 = 133778365164533582 := by
  unfold modPowWithFuel
  have hm_not : ¬ (572381836983566689 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 60 = 25 + (25 + (10)) by rfl]
  rw [modPowLoop_add 25 (25 + (10)), prime_572381836983566689_g3_mp_s1]
  rw [modPowLoop_add 25 (10), prime_572381836983566689_g3_mp_s2]
  exact prime_572381836983566689_g3_mp_s3
private theorem prime_572381836983566689_g3_chk : gcd (modPowWithFuel 60 11 ((572381836983566689 - 1) / 13) 572381836983566689 - 1) 572381836983566689 = 1 := by
  rw [prime_572381836983566689_g3_mp]
  decide
private theorem prime_572381836983566689_g4_mp_s1 :
    modPowStepN 25 (11 % 572381836983566689) ((572381836983566689 - 1) / 19) 572381836983566689 1 = (288648714637046780, 897805686, 128276733296271542) := by
  decide
private theorem prime_572381836983566689_g4_mp_s2 :
    modPowStepN 25 288648714637046780 897805686 572381836983566689 128276733296271542 = (497772621092516557, 26, 465400529895700815) := by
  decide
private theorem prime_572381836983566689_g4_mp_s3 :
    modPowLoop 10 497772621092516557 26 572381836983566689 465400529895700815 = 234658178334894313 := by
  decide
private theorem prime_572381836983566689_g4_mp : modPowWithFuel 60 11 ((572381836983566689 - 1) / 19) 572381836983566689 = 234658178334894313 := by
  unfold modPowWithFuel
  have hm_not : ¬ (572381836983566689 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 60 = 25 + (25 + (10)) by rfl]
  rw [modPowLoop_add 25 (25 + (10)), prime_572381836983566689_g4_mp_s1]
  rw [modPowLoop_add 25 (10), prime_572381836983566689_g4_mp_s2]
  exact prime_572381836983566689_g4_mp_s3
private theorem prime_572381836983566689_g4_chk : gcd (modPowWithFuel 60 11 ((572381836983566689 - 1) / 19) 572381836983566689 - 1) 572381836983566689 = 1 := by
  rw [prime_572381836983566689_g4_mp]
  decide
private theorem prime_572381836983566689_g5_mp_s1 :
    modPowStepN 25 (11 % 572381836983566689) ((572381836983566689 - 1) / 7673) 572381836983566689 1 = (288648714637046780, 2223160, 212802332069010047) := by
  decide
private theorem prime_572381836983566689_g5_mp_s2 :
    modPowStepN 25 288648714637046780 2223160 572381836983566689 212802332069010047 = (449382290360534916, 0, 372539887639998225) := by
  decide
private theorem prime_572381836983566689_g5_mp_s3 :
    modPowLoop 10 449382290360534916 0 572381836983566689 372539887639998225 = 372539887639998225 := by
  decide
private theorem prime_572381836983566689_g5_mp : modPowWithFuel 60 11 ((572381836983566689 - 1) / 7673) 572381836983566689 = 372539887639998225 := by
  unfold modPowWithFuel
  have hm_not : ¬ (572381836983566689 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 60 = 25 + (25 + (10)) by rfl]
  rw [modPowLoop_add 25 (25 + (10)), prime_572381836983566689_g5_mp_s1]
  rw [modPowLoop_add 25 (10), prime_572381836983566689_g5_mp_s2]
  exact prime_572381836983566689_g5_mp_s3
private theorem prime_572381836983566689_g5_chk : gcd (modPowWithFuel 60 11 ((572381836983566689 - 1) / 7673) 572381836983566689 - 1) 572381836983566689 = 1 := by
  rw [prime_572381836983566689_g5_mp]
  decide
private theorem prime_572381836983566689_g6_mp_s1 :
    modPowStepN 25 (11 % 572381836983566689) ((572381836983566689 - 1) / 3145954663) 572381836983566689 1 = (288648714637046780, 5, 17928049778425094) := by
  decide
private theorem prime_572381836983566689_g6_mp_s2 :
    modPowStepN 25 288648714637046780 5 572381836983566689 17928049778425094 = (138209697384715317, 0, 426507189000823239) := by
  decide
private theorem prime_572381836983566689_g6_mp_s3 :
    modPowLoop 10 138209697384715317 0 572381836983566689 426507189000823239 = 426507189000823239 := by
  decide
private theorem prime_572381836983566689_g6_mp : modPowWithFuel 60 11 ((572381836983566689 - 1) / 3145954663) 572381836983566689 = 426507189000823239 := by
  unfold modPowWithFuel
  have hm_not : ¬ (572381836983566689 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 60 = 25 + (25 + (10)) by rfl]
  rw [modPowLoop_add 25 (25 + (10)), prime_572381836983566689_g6_mp_s1]
  rw [modPowLoop_add 25 (10), prime_572381836983566689_g6_mp_s2]
  exact prime_572381836983566689_g6_mp_s3
private theorem prime_572381836983566689_g6_chk : gcd (modPowWithFuel 60 11 ((572381836983566689 - 1) / 3145954663) 572381836983566689 - 1) 572381836983566689 = 1 := by
  rw [prime_572381836983566689_g6_mp]
  decide
private theorem prime_572381836983566689_cert : IsPrime 572381836983566689 := by
  apply pocklington_list 572381836983566689 60 11 [(2, 5), (3, 1), (13, 1), (19, 1), (7673, 1), (3145954663, 1)]
  · decide
  · decide
  · decide
  · exact prime_572381836983566689_pow_chk
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, prime_572381836983566689_g1_chk⟩
    · dsimp only; exact ⟨prime_3_cert, by decide, by decide, prime_572381836983566689_g2_chk⟩
    · dsimp only; exact ⟨prime_13_cert, by decide, by decide, prime_572381836983566689_g3_chk⟩
    · dsimp only; exact ⟨prime_19_cert, by decide, by decide, prime_572381836983566689_g4_chk⟩
    · dsimp only; exact ⟨prime_7673_cert, by decide, by decide, prime_572381836983566689_g5_chk⟩
    · dsimp only; exact ⟨prime_3145954663_cert, by decide, by decide, prime_572381836983566689_g6_chk⟩
  · decide

private theorem prime_8235109336690846723986161_pow_chk_s1 :
    modPowStepN 25 (15 % 8235109336690846723986161) (8235109336690846723986161 - 1) 8235109336690846723986161 1 = (3761993042835530325008273, 245425383349980316, 1567518026752132689431024) := by
  decide
private theorem prime_8235109336690846723986161_pow_chk_s2 :
    modPowStepN 25 3761993042835530325008273 245425383349980316 8235109336690846723986161 1567518026752132689431024 = (7138465144025528589001813, 7314246396, 6855574526160320010734950) := by
  decide
private theorem prime_8235109336690846723986161_pow_chk_s3 :
    modPowStepN 25 7138465144025528589001813 7314246396 8235109336690846723986161 6855574526160320010734950 = (6858612165222279451323871, 217, 7788864976493415507219343) := by
  decide
private theorem prime_8235109336690846723986161_pow_chk_s4 :
    modPowLoop 9 6858612165222279451323871 217 8235109336690846723986161 7788864976493415507219343 = 1 := by
  decide
private theorem prime_8235109336690846723986161_pow_chk : modPowWithFuel 84 15 (8235109336690846723986161 - 1) 8235109336690846723986161 = 1 := by
  unfold modPowWithFuel
  have hm_not : ¬ (8235109336690846723986161 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 84 = 25 + (25 + (25 + (9))) by rfl]
  rw [modPowLoop_add 25 (25 + (25 + (9))), prime_8235109336690846723986161_pow_chk_s1]
  rw [modPowLoop_add 25 (25 + (9)), prime_8235109336690846723986161_pow_chk_s2]
  rw [modPowLoop_add 25 (9), prime_8235109336690846723986161_pow_chk_s3]
  exact prime_8235109336690846723986161_pow_chk_s4
private theorem prime_8235109336690846723986161_g1_mp_s1 :
    modPowStepN 25 (15 % 8235109336690846723986161) ((8235109336690846723986161 - 1) / 2) 8235109336690846723986161 1 = (3761993042835530325008273, 122712691674990158, 3274592534362863299058889) := by
  decide
private theorem prime_8235109336690846723986161_g1_mp_s2 :
    modPowStepN 25 3761993042835530325008273 122712691674990158 8235109336690846723986161 3274592534362863299058889 = (7138465144025528589001813, 3657123198, 2115940567537950338263098) := by
  decide
private theorem prime_8235109336690846723986161_g1_mp_s3 :
    modPowStepN 25 7138465144025528589001813 3657123198 8235109336690846723986161 2115940567537950338263098 = (6858612165222279451323871, 108, 5711977685572812665317490) := by
  decide
private theorem prime_8235109336690846723986161_g1_mp_s4 :
    modPowLoop 9 6858612165222279451323871 108 8235109336690846723986161 5711977685572812665317490 = 8235109336690846723986160 := by
  decide
private theorem prime_8235109336690846723986161_g1_mp : modPowWithFuel 84 15 ((8235109336690846723986161 - 1) / 2) 8235109336690846723986161 = 8235109336690846723986160 := by
  unfold modPowWithFuel
  have hm_not : ¬ (8235109336690846723986161 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 84 = 25 + (25 + (25 + (9))) by rfl]
  rw [modPowLoop_add 25 (25 + (25 + (9))), prime_8235109336690846723986161_g1_mp_s1]
  rw [modPowLoop_add 25 (25 + (9)), prime_8235109336690846723986161_g1_mp_s2]
  rw [modPowLoop_add 25 (9), prime_8235109336690846723986161_g1_mp_s3]
  exact prime_8235109336690846723986161_g1_mp_s4
private theorem prime_8235109336690846723986161_g1_chk : gcd (modPowWithFuel 84 15 ((8235109336690846723986161 - 1) / 2) 8235109336690846723986161 - 1) 8235109336690846723986161 = 1 := by
  rw [prime_8235109336690846723986161_g1_mp]
  decide
private theorem prime_8235109336690846723986161_g2_mp_s1 :
    modPowStepN 25 (15 % 8235109336690846723986161) ((8235109336690846723986161 - 1) / 5) 8235109336690846723986161 1 = (3761993042835530325008273, 49085076669996063, 8060322467294160998767218) := by
  decide
private theorem prime_8235109336690846723986161_g2_mp_s2 :
    modPowStepN 25 3761993042835530325008273 49085076669996063 8235109336690846723986161 8060322467294160998767218 = (7138465144025528589001813, 1462849279, 2359415874790923371833326) := by
  decide
private theorem prime_8235109336690846723986161_g2_mp_s3 :
    modPowStepN 25 7138465144025528589001813 1462849279 8235109336690846723986161 2359415874790923371833326 = (6858612165222279451323871, 43, 5076848787140299556199469) := by
  decide
private theorem prime_8235109336690846723986161_g2_mp_s4 :
    modPowLoop 9 6858612165222279451323871 43 8235109336690846723986161 5076848787140299556199469 = 5405841804716073036054437 := by
  decide
private theorem prime_8235109336690846723986161_g2_mp : modPowWithFuel 84 15 ((8235109336690846723986161 - 1) / 5) 8235109336690846723986161 = 5405841804716073036054437 := by
  unfold modPowWithFuel
  have hm_not : ¬ (8235109336690846723986161 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 84 = 25 + (25 + (25 + (9))) by rfl]
  rw [modPowLoop_add 25 (25 + (25 + (9))), prime_8235109336690846723986161_g2_mp_s1]
  rw [modPowLoop_add 25 (25 + (9)), prime_8235109336690846723986161_g2_mp_s2]
  rw [modPowLoop_add 25 (9), prime_8235109336690846723986161_g2_mp_s3]
  exact prime_8235109336690846723986161_g2_mp_s4
private theorem prime_8235109336690846723986161_g2_chk : gcd (modPowWithFuel 84 15 ((8235109336690846723986161 - 1) / 5) 8235109336690846723986161 - 1) 8235109336690846723986161 = 1 := by
  rw [prime_8235109336690846723986161_g2_mp]
  decide
private theorem prime_8235109336690846723986161_g3_mp_s1 :
    modPowStepN 25 (15 % 8235109336690846723986161) ((8235109336690846723986161 - 1) / 17) 8235109336690846723986161 1 = (3761993042835530325008273, 14436787255881195, 6629113183095514959531113) := by
  decide
private theorem prime_8235109336690846723986161_g3_mp_s2 :
    modPowStepN 25 3761993042835530325008273 14436787255881195 8235109336690846723986161 6629113183095514959531113 = (7138465144025528589001813, 430249788, 7590170089456342457040194) := by
  decide
private theorem prime_8235109336690846723986161_g3_mp_s3 :
    modPowStepN 25 7138465144025528589001813 430249788 8235109336690846723986161 7590170089456342457040194 = (6858612165222279451323871, 12, 1389599947481749962307644) := by
  decide
private theorem prime_8235109336690846723986161_g3_mp_s4 :
    modPowLoop 9 6858612165222279451323871 12 8235109336690846723986161 1389599947481749962307644 = 7334979863674581587519231 := by
  decide
private theorem prime_8235109336690846723986161_g3_mp : modPowWithFuel 84 15 ((8235109336690846723986161 - 1) / 17) 8235109336690846723986161 = 7334979863674581587519231 := by
  unfold modPowWithFuel
  have hm_not : ¬ (8235109336690846723986161 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 84 = 25 + (25 + (25 + (9))) by rfl]
  rw [modPowLoop_add 25 (25 + (25 + (9))), prime_8235109336690846723986161_g3_mp_s1]
  rw [modPowLoop_add 25 (25 + (9)), prime_8235109336690846723986161_g3_mp_s2]
  rw [modPowLoop_add 25 (9), prime_8235109336690846723986161_g3_mp_s3]
  exact prime_8235109336690846723986161_g3_mp_s4
private theorem prime_8235109336690846723986161_g3_chk : gcd (modPowWithFuel 84 15 ((8235109336690846723986161 - 1) / 17) 8235109336690846723986161 - 1) 8235109336690846723986161 = 1 := by
  rw [prime_8235109336690846723986161_g3_mp]
  decide
private theorem prime_8235109336690846723986161_g4_mp_s1 :
    modPowStepN 25 (15 % 8235109336690846723986161) ((8235109336690846723986161 - 1) / 71) 8235109336690846723986161 1 = (3761993042835530325008273, 3456695540140567, 1610448872072032555395058) := by
  decide
private theorem prime_8235109336690846723986161_g4_mp_s2 :
    modPowStepN 25 3761993042835530325008273 3456695540140567 8235109336690846723986161 1610448872072032555395058 = (7138465144025528589001813, 103017554, 4101008185531189801527684) := by
  decide
private theorem prime_8235109336690846723986161_g4_mp_s3 :
    modPowStepN 25 7138465144025528589001813 103017554 8235109336690846723986161 4101008185531189801527684 = (6858612165222279451323871, 3, 7345938075103754426013569) := by
  decide
private theorem prime_8235109336690846723986161_g4_mp_s4 :
    modPowLoop 9 6858612165222279451323871 3 8235109336690846723986161 7345938075103754426013569 = 7694398233140780817715267 := by
  decide
private theorem prime_8235109336690846723986161_g4_mp : modPowWithFuel 84 15 ((8235109336690846723986161 - 1) / 71) 8235109336690846723986161 = 7694398233140780817715267 := by
  unfold modPowWithFuel
  have hm_not : ¬ (8235109336690846723986161 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 84 = 25 + (25 + (25 + (9))) by rfl]
  rw [modPowLoop_add 25 (25 + (25 + (9))), prime_8235109336690846723986161_g4_mp_s1]
  rw [modPowLoop_add 25 (25 + (9)), prime_8235109336690846723986161_g4_mp_s2]
  rw [modPowLoop_add 25 (9), prime_8235109336690846723986161_g4_mp_s3]
  exact prime_8235109336690846723986161_g4_mp_s4
private theorem prime_8235109336690846723986161_g4_chk : gcd (modPowWithFuel 84 15 ((8235109336690846723986161 - 1) / 71) 8235109336690846723986161 - 1) 8235109336690846723986161 = 1 := by
  rw [prime_8235109336690846723986161_g4_mp]
  decide
private theorem prime_8235109336690846723986161_g5_mp_s1 :
    modPowStepN 25 (15 % 8235109336690846723986161) ((8235109336690846723986161 - 1) / 149) 8235109336690846723986161 1 = (3761993042835530325008273, 1647150223825371, 6622961094324476401513612) := by
  decide
private theorem prime_8235109336690846723986161_g5_mp_s2 :
    modPowStepN 25 3761993042835530325008273 1647150223825371 8235109336690846723986161 6622961094324476401513612 = (7138465144025528589001813, 49088901, 1970723708000534896087415) := by
  decide
private theorem prime_8235109336690846723986161_g5_mp_s3 :
    modPowStepN 25 7138465144025528589001813 49088901 8235109336690846723986161 1970723708000534896087415 = (6858612165222279451323871, 1, 1171051392978260636644893) := by
  decide
private theorem prime_8235109336690846723986161_g5_mp_s4 :
    modPowLoop 9 6858612165222279451323871 1 8235109336690846723986161 1171051392978260636644893 = 4 := by
  decide
private theorem prime_8235109336690846723986161_g5_mp : modPowWithFuel 84 15 ((8235109336690846723986161 - 1) / 149) 8235109336690846723986161 = 4 := by
  unfold modPowWithFuel
  have hm_not : ¬ (8235109336690846723986161 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 84 = 25 + (25 + (25 + (9))) by rfl]
  rw [modPowLoop_add 25 (25 + (25 + (9))), prime_8235109336690846723986161_g5_mp_s1]
  rw [modPowLoop_add 25 (25 + (9)), prime_8235109336690846723986161_g5_mp_s2]
  rw [modPowLoop_add 25 (9), prime_8235109336690846723986161_g5_mp_s3]
  exact prime_8235109336690846723986161_g5_mp_s4
private theorem prime_8235109336690846723986161_g5_chk : gcd (modPowWithFuel 84 15 ((8235109336690846723986161 - 1) / 149) 8235109336690846723986161 - 1) 8235109336690846723986161 = 1 := by
  rw [prime_8235109336690846723986161_g5_mp]
  decide
private theorem prime_8235109336690846723986161_g6_mp_s1 :
    modPowStepN 25 (15 % 8235109336690846723986161) ((8235109336690846723986161 - 1) / 572381836983566689) 8235109336690846723986161 1 = (1540777864640557934324071, 0, 7553413113008895000716844) := by
  decide
private theorem prime_8235109336690846723986161_g6_mp_s2 :
    modPowStepN 25 1540777864640557934324071 0 8235109336690846723986161 7553413113008895000716844 = (1540777864640557934324071, 0, 7553413113008895000716844) := by
  decide
private theorem prime_8235109336690846723986161_g6_mp_s3 :
    modPowStepN 25 1540777864640557934324071 0 8235109336690846723986161 7553413113008895000716844 = (1540777864640557934324071, 0, 7553413113008895000716844) := by
  decide
private theorem prime_8235109336690846723986161_g6_mp_s4 :
    modPowLoop 9 1540777864640557934324071 0 8235109336690846723986161 7553413113008895000716844 = 7553413113008895000716844 := by
  decide
private theorem prime_8235109336690846723986161_g6_mp : modPowWithFuel 84 15 ((8235109336690846723986161 - 1) / 572381836983566689) 8235109336690846723986161 = 7553413113008895000716844 := by
  unfold modPowWithFuel
  have hm_not : ¬ (8235109336690846723986161 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 84 = 25 + (25 + (25 + (9))) by rfl]
  rw [modPowLoop_add 25 (25 + (25 + (9))), prime_8235109336690846723986161_g6_mp_s1]
  rw [modPowLoop_add 25 (25 + (9)), prime_8235109336690846723986161_g6_mp_s2]
  rw [modPowLoop_add 25 (9), prime_8235109336690846723986161_g6_mp_s3]
  exact prime_8235109336690846723986161_g6_mp_s4
private theorem prime_8235109336690846723986161_g6_chk : gcd (modPowWithFuel 84 15 ((8235109336690846723986161 - 1) / 572381836983566689) 8235109336690846723986161 - 1) 8235109336690846723986161 = 1 := by
  rw [prime_8235109336690846723986161_g6_mp]
  decide
private theorem prime_8235109336690846723986161_cert : IsPrime 8235109336690846723986161 := by
  apply pocklington_list 8235109336690846723986161 84 15 [(2, 4), (5, 1), (17, 1), (71, 1), (149, 1), (572381836983566689, 1)]
  · decide
  · decide
  · decide
  · exact prime_8235109336690846723986161_pow_chk
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, prime_8235109336690846723986161_g1_chk⟩
    · dsimp only; exact ⟨prime_5_cert, by decide, by decide, prime_8235109336690846723986161_g2_chk⟩
    · dsimp only; exact ⟨prime_17_cert, by decide, by decide, prime_8235109336690846723986161_g3_chk⟩
    · dsimp only; exact ⟨prime_71_cert, by decide, by decide, prime_8235109336690846723986161_g4_chk⟩
    · dsimp only; exact ⟨prime_149_cert, by decide, by decide, prime_8235109336690846723986161_g5_chk⟩
    · dsimp only; exact ⟨prime_572381836983566689_cert, by decide, by decide, prime_8235109336690846723986161_g6_chk⟩
  · decide

theorem pow2_k149_p1_is_prime : IsPrime 86656268566282183151 := prime_86656268566282183151_cert
theorem pow2_k149_p2_is_prime : IsPrime 8235109336690846723986161 := prime_8235109336690846723986161_cert
private theorem k149_carry_2_2_chk_s1 :
    kummerStepN 25 2 (2 ^ 149 - 2) 2 0 0 = (0, 21267647932558653966460912964485513215, 1, 24) := by
  decide
private theorem k149_carry_2_2_chk_s2 :
    kummerStepN 25 0 21267647932558653966460912964485513215 2 1 24 = (0, 633825300114114700748351602687, 1, 49) := by
  decide
private theorem k149_carry_2_2_chk_s3 :
    kummerStepN 25 0 633825300114114700748351602687 2 1 49 = (0, 18889465931478580854783, 1, 74) := by
  decide
private theorem k149_carry_2_2_chk_s4 :
    kummerStepN 25 0 18889465931478580854783 2 1 74 = (0, 562949953421311, 1, 99) := by
  decide
private theorem k149_carry_2_2_chk_s5 :
    kummerStepN 25 0 562949953421311 2 1 99 = (0, 16777215, 1, 124) := by
  decide
private theorem k149_carry_2_2_chk_s6 :
    kummerCarryLoop 26 0 16777215 2 1 124 = 148 := by
  decide
private theorem k149_carry_2_2_chk : kummerCarryCount (2 ^ 149) 2 2 = 148 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 2 > 2 ^ 149) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  rw [show 149 + 2 = 25 + (25 + (25 + (25 + (25 + (26))))) by rfl]
  rw [kummerCarryLoop_add 25 (25 + (25 + (25 + (25 + (26))))), k149_carry_2_2_chk_s1]
  rw [kummerCarryLoop_add 25 (25 + (25 + (25 + (26)))), k149_carry_2_2_chk_s2]
  rw [kummerCarryLoop_add 25 (25 + (25 + (26))), k149_carry_2_2_chk_s3]
  rw [kummerCarryLoop_add 25 (25 + (26)), k149_carry_2_2_chk_s4]
  rw [kummerCarryLoop_add 25 (26), k149_carry_2_2_chk_s5]
  exact k149_carry_2_2_chk_s6
private theorem k149_carry_j_2_chk_s1 :
    kummerStepN 25 128187607486771957240347442690809417317798185 (2 ^ 149 - 128187607486771957240347442690809417317798185) 2 0 0 = (3820288404428123153458459457481188098, 17447359528130530813002453507004325117, 1, 25) := by
  decide
private theorem k149_carry_j_2_chk_s2 :
    kummerStepN 25 3820288404428123153458459457481188098 17447359528130530813002453507004325117 2 1 25 = (113853466642741058869912012144, 519971833471373641878439590543, 1, 50) := by
  decide
private theorem k149_carry_j_2_chk_s3 :
    kummerStepN 25 113853466642741058869912012144 519971833471373641878439590543 2 1 50 = (3393097717843683328327, 15496368213634897526456, 1, 75) := by
  decide
private theorem k149_carry_j_2_chk_s4 :
    kummerStepN 25 3393097717843683328327 15496368213634897526456 2 1 75 = (101122192080130, 461827761341181, 1, 100) := by
  decide
private theorem k149_carry_j_2_chk_s5 :
    kummerStepN 25 101122192080130 461827761341181 2 1 100 = (3013676, 13763539, 1, 125) := by
  decide
private theorem k149_carry_j_2_chk_s6 :
    kummerCarryLoop 26 3013676 13763539 2 1 125 = 149 := by
  decide
private theorem k149_carry_j_2_chk : kummerCarryCount (2 ^ 149) 128187607486771957240347442690809417317798185 2 = 149 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 128187607486771957240347442690809417317798185 > 2 ^ 149) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  rw [show 149 + 2 = 25 + (25 + (25 + (25 + (25 + (26))))) by rfl]
  rw [kummerCarryLoop_add 25 (25 + (25 + (25 + (25 + (26))))), k149_carry_j_2_chk_s1]
  rw [kummerCarryLoop_add 25 (25 + (25 + (25 + (26)))), k149_carry_j_2_chk_s2]
  rw [kummerCarryLoop_add 25 (25 + (25 + (26))), k149_carry_j_2_chk_s3]
  rw [kummerCarryLoop_add 25 (25 + (26)), k149_carry_j_2_chk_s4]
  rw [kummerCarryLoop_add 25 (26), k149_carry_j_2_chk_s5]
  exact k149_carry_j_2_chk_s6
private theorem k149_carry_p1_chk : kummerCarryCount (2 ^ 149) 128187607486771957240347442690809417317798185 86656268566282183151 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide
private theorem k149_carry_p2_chk : kummerCarryCount (2 ^ 149) 128187607486771957240347442690809417317798185 8235109336690846723986161 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide
theorem strict_2pow149_kernel_check :
    kummerCarryCount (2 ^ 149) 2 2 = 148 /\
    kummerCarryCount (2 ^ 149) 128187607486771957240347442690809417317798185 2 = 149 /\
    (kummerCarryCount (2 ^ 149) 128187607486771957240347442690809417317798185 86656268566282183151 = 0 /\ IsPrime 86656268566282183151 /\ 86656268566282183151 ∣ (2 ^ 149 - 1)) /\
    (kummerCarryCount (2 ^ 149) 128187607486771957240347442690809417317798185 8235109336690846723986161 = 0 /\ IsPrime 8235109336690846723986161 /\ 8235109336690846723986161 ∣ (2 ^ 149 - 1)) := by
  refine ⟨k149_carry_2_2_chk, k149_carry_j_2_chk, ?_⟩
  refine ⟨⟨k149_carry_p1_chk, pow2_k149_p1_is_prime, by decide⟩, ?_⟩
  exact ⟨k149_carry_p2_chk, pow2_k149_p2_is_prime, by decide⟩

end Erdos699R07
