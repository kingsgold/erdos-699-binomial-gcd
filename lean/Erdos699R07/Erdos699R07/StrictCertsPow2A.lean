/-
  Erdos699R07/StrictCertsPow2A.lean
  Pure Lean 4 (Init-only) Pocklington + Kummer strict witness certificates for 2^{4,9,11,41,67,101}
-/

import Erdos699R07.PocklingtonCore

namespace Erdos699R07

private theorem prime_2_cert : IsPrime 2 := isPrimeNat_sound 2 (by decide)
private theorem prime_3_cert : IsPrime 3 := isPrimeNat_sound 3 (by decide)
private theorem prime_5_cert : IsPrime 5 := isPrimeNat_sound 5 (by decide)
private theorem prime_7_cert : IsPrime 7 := isPrimeNat_sound 7 (by decide)
private theorem prime_23_cert : IsPrime 23 := isPrimeNat_sound 23 (by decide)
private theorem prime_29_cert : IsPrime 29 := isPrimeNat_sound 29 (by decide)
private theorem prime_41_cert : IsPrime 41 := isPrimeNat_sound 41 (by decide)
private theorem prime_59_cert : IsPrime 59 := isPrimeNat_sound 59 (by decide)
private theorem prime_67_cert : IsPrime 67 := isPrimeNat_sound 67 (by decide)
private theorem prime_73_cert : IsPrime 73 := isPrimeNat_sound 73 (by decide)
private theorem prime_89_cert : IsPrime 89 := isPrimeNat_sound 89 (by decide)
private theorem prime_101_cert : IsPrime 101 := isPrimeNat_sound 101 (by decide)
private theorem prime_283_cert : IsPrime 283 := isPrimeNat_sound 283 (by decide)
private theorem prime_1223_cert : IsPrime 1223 := isPrimeNat_sound 1223 (by decide)
private theorem prime_2551_cert : IsPrime 2551 := isPrimeNat_sound 2551 (by decide)
private theorem prime_13367_cert : IsPrime 13367 := isPrimeNat_sound 13367 (by decide)

private theorem prime_164511353_cert : IsPrime 164511353 := by
  apply pocklington_list 164511353 29 3 [(2, 3), (41, 1), (59, 1)]
  · decide
  · decide
  · decide
  · decide
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_41_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_59_cert, by decide, by decide, by decide⟩
  · decide

private theorem prime_193707721_cert : IsPrime 193707721 := by
  apply pocklington_list 193707721 29 59 [(2, 3), (3, 3), (5, 1), (67, 1)]
  · decide
  · decide
  · decide
  · decide
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_3_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_5_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_67_cert, by decide, by decide, by decide⟩
  · decide

private theorem prime_761838257287_pow_chk_s1 :
    modPowStepN 25 (3 % 761838257287) (761838257287 - 1) 761838257287 1 = (719596885881, 22704, 610679280524) := by
  decide
private theorem prime_761838257287_pow_chk_s2 :
    modPowLoop 16 719596885881 22704 761838257287 610679280524 = 1 := by
  decide
private theorem prime_761838257287_pow_chk : modPowWithFuel 41 3 (761838257287 - 1) 761838257287 = 1 := by
  unfold modPowWithFuel
  have hm_not : ¬ (761838257287 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 41 = 25 + (16) by rfl]
  rw [modPowLoop_add 25 (16), prime_761838257287_pow_chk_s1]
  exact prime_761838257287_pow_chk_s2
private theorem prime_761838257287_g1_mp_s1 :
    modPowStepN 25 (3 % 761838257287) ((761838257287 - 1) / 2) 761838257287 1 = (719596885881, 11352, 338502458507) := by
  decide
private theorem prime_761838257287_g1_mp_s2 :
    modPowLoop 16 719596885881 11352 761838257287 338502458507 = 761838257286 := by
  decide
private theorem prime_761838257287_g1_mp : modPowWithFuel 41 3 ((761838257287 - 1) / 2) 761838257287 = 761838257286 := by
  unfold modPowWithFuel
  have hm_not : ¬ (761838257287 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 41 = 25 + (16) by rfl]
  rw [modPowLoop_add 25 (16), prime_761838257287_g1_mp_s1]
  exact prime_761838257287_g1_mp_s2
private theorem prime_761838257287_g1_chk : gcd (modPowWithFuel 41 3 ((761838257287 - 1) / 2) 761838257287 - 1) 761838257287 = 1 := by
  rw [prime_761838257287_g1_mp]
  decide
private theorem prime_761838257287_g2_mp_s1 :
    modPowStepN 25 (3 % 761838257287) ((761838257287 - 1) / 3) 761838257287 1 = (719596885881, 7568, 644308294647) := by
  decide
private theorem prime_761838257287_g2_mp_s2 :
    modPowLoop 16 719596885881 7568 761838257287 644308294647 = 117431938835 := by
  decide
private theorem prime_761838257287_g2_mp : modPowWithFuel 41 3 ((761838257287 - 1) / 3) 761838257287 = 117431938835 := by
  unfold modPowWithFuel
  have hm_not : ¬ (761838257287 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 41 = 25 + (16) by rfl]
  rw [modPowLoop_add 25 (16), prime_761838257287_g2_mp_s1]
  exact prime_761838257287_g2_mp_s2
private theorem prime_761838257287_g2_chk : gcd (modPowWithFuel 41 3 ((761838257287 - 1) / 3) 761838257287 - 1) 761838257287 = 1 := by
  rw [prime_761838257287_g2_mp]
  decide
private theorem prime_761838257287_g3_mp_s1 :
    modPowStepN 25 (3 % 761838257287) ((761838257287 - 1) / 29) 761838257287 1 = (719596885881, 782, 66872124846) := by
  decide
private theorem prime_761838257287_g3_mp_s2 :
    modPowLoop 16 719596885881 782 761838257287 66872124846 = 165427668523 := by
  decide
private theorem prime_761838257287_g3_mp : modPowWithFuel 41 3 ((761838257287 - 1) / 29) 761838257287 = 165427668523 := by
  unfold modPowWithFuel
  have hm_not : ¬ (761838257287 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 41 = 25 + (16) by rfl]
  rw [modPowLoop_add 25 (16), prime_761838257287_g3_mp_s1]
  exact prime_761838257287_g3_mp_s2
private theorem prime_761838257287_g3_chk : gcd (modPowWithFuel 41 3 ((761838257287 - 1) / 29) 761838257287 - 1) 761838257287 = 1 := by
  rw [prime_761838257287_g3_mp]
  decide
private theorem prime_761838257287_g4_mp_s1 :
    modPowStepN 25 (3 % 761838257287) ((761838257287 - 1) / 67) 761838257287 1 = (719596885881, 338, 371091939359) := by
  decide
private theorem prime_761838257287_g4_mp_s2 :
    modPowLoop 16 719596885881 338 761838257287 371091939359 = 356659771753 := by
  decide
private theorem prime_761838257287_g4_mp : modPowWithFuel 41 3 ((761838257287 - 1) / 67) 761838257287 = 356659771753 := by
  unfold modPowWithFuel
  have hm_not : ¬ (761838257287 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 41 = 25 + (16) by rfl]
  rw [modPowLoop_add 25 (16), prime_761838257287_g4_mp_s1]
  exact prime_761838257287_g4_mp_s2
private theorem prime_761838257287_g4_chk : gcd (modPowWithFuel 41 3 ((761838257287 - 1) / 67) 761838257287 - 1) 761838257287 = 1 := by
  rw [prime_761838257287_g4_mp]
  decide
private theorem prime_761838257287_g5_mp_s1 :
    modPowStepN 25 (3 % 761838257287) ((761838257287 - 1) / 2551) 761838257287 1 = (719596885881, 8, 482726024946) := by
  decide
private theorem prime_761838257287_g5_mp_s2 :
    modPowLoop 16 719596885881 8 761838257287 482726024946 = 606727432103 := by
  decide
private theorem prime_761838257287_g5_mp : modPowWithFuel 41 3 ((761838257287 - 1) / 2551) 761838257287 = 606727432103 := by
  unfold modPowWithFuel
  have hm_not : ¬ (761838257287 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 41 = 25 + (16) by rfl]
  rw [modPowLoop_add 25 (16), prime_761838257287_g5_mp_s1]
  exact prime_761838257287_g5_mp_s2
private theorem prime_761838257287_g5_chk : gcd (modPowWithFuel 41 3 ((761838257287 - 1) / 2551) 761838257287 - 1) 761838257287 = 1 := by
  rw [prime_761838257287_g5_mp]
  decide
private theorem prime_761838257287_cert : IsPrime 761838257287 := by
  apply pocklington_list 761838257287 41 3 [(2, 1), (3, 2), (29, 1), (67, 1), (2551, 1)]
  · decide
  · decide
  · decide
  · exact prime_761838257287_pow_chk
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, prime_761838257287_g1_chk⟩
    · dsimp only; exact ⟨prime_3_cert, by decide, by decide, prime_761838257287_g2_chk⟩
    · dsimp only; exact ⟨prime_29_cert, by decide, by decide, prime_761838257287_g3_chk⟩
    · dsimp only; exact ⟨prime_67_cert, by decide, by decide, prime_761838257287_g4_chk⟩
    · dsimp only; exact ⟨prime_2551_cert, by decide, by decide, prime_761838257287_g5_chk⟩
  · decide

private theorem prime_44029_cert : IsPrime 44029 := by
  apply pocklington_list 44029 17 6 [(2, 2), (3, 2), (1223, 1)]
  · decide
  · decide
  · decide
  · decide
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_3_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_1223_cert, by decide, by decide, by decide⟩
  · decide

private theorem prime_7432339208719_pow_chk_s1 :
    modPowStepN 25 (3 % 7432339208719) (7432339208719 - 1) 7432339208719 1 = (1329193038037, 221500, 4974559080531) := by
  decide
private theorem prime_7432339208719_pow_chk_s2 :
    modPowLoop 19 1329193038037 221500 7432339208719 4974559080531 = 1 := by
  decide
private theorem prime_7432339208719_pow_chk : modPowWithFuel 44 3 (7432339208719 - 1) 7432339208719 = 1 := by
  unfold modPowWithFuel
  have hm_not : ¬ (7432339208719 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 44 = 25 + (19) by rfl]
  rw [modPowLoop_add 25 (19), prime_7432339208719_pow_chk_s1]
  exact prime_7432339208719_pow_chk_s2
private theorem prime_7432339208719_g1_mp_s1 :
    modPowStepN 25 (3 % 7432339208719) ((7432339208719 - 1) / 2) 7432339208719 1 = (1329193038037, 110750, 5876024978633) := by
  decide
private theorem prime_7432339208719_g1_mp_s2 :
    modPowLoop 19 1329193038037 110750 7432339208719 5876024978633 = 7432339208718 := by
  decide
private theorem prime_7432339208719_g1_mp : modPowWithFuel 44 3 ((7432339208719 - 1) / 2) 7432339208719 = 7432339208718 := by
  unfold modPowWithFuel
  have hm_not : ¬ (7432339208719 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 44 = 25 + (19) by rfl]
  rw [modPowLoop_add 25 (19), prime_7432339208719_g1_mp_s1]
  exact prime_7432339208719_g1_mp_s2
private theorem prime_7432339208719_g1_chk : gcd (modPowWithFuel 44 3 ((7432339208719 - 1) / 2) 7432339208719 - 1) 7432339208719 = 1 := by
  rw [prime_7432339208719_g1_mp]
  decide
private theorem prime_7432339208719_g2_mp_s1 :
    modPowStepN 25 (3 % 7432339208719) ((7432339208719 - 1) / 3) 7432339208719 1 = (1329193038037, 73833, 1827276993297) := by
  decide
private theorem prime_7432339208719_g2_mp_s2 :
    modPowLoop 19 1329193038037 73833 7432339208719 1827276993297 = 4075085883645 := by
  decide
private theorem prime_7432339208719_g2_mp : modPowWithFuel 44 3 ((7432339208719 - 1) / 3) 7432339208719 = 4075085883645 := by
  unfold modPowWithFuel
  have hm_not : ¬ (7432339208719 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 44 = 25 + (19) by rfl]
  rw [modPowLoop_add 25 (19), prime_7432339208719_g2_mp_s1]
  exact prime_7432339208719_g2_mp_s2
private theorem prime_7432339208719_g2_chk : gcd (modPowWithFuel 44 3 ((7432339208719 - 1) / 3) 7432339208719 - 1) 7432339208719 = 1 := by
  rw [prime_7432339208719_g2_mp]
  decide
private theorem prime_7432339208719_g3_mp_s1 :
    modPowStepN 25 (3 % 7432339208719) ((7432339208719 - 1) / 101) 7432339208719 1 = (1329193038037, 2193, 586266177719) := by
  decide
private theorem prime_7432339208719_g3_mp_s2 :
    modPowLoop 19 1329193038037 2193 7432339208719 586266177719 = 7034406095501 := by
  decide
private theorem prime_7432339208719_g3_mp : modPowWithFuel 44 3 ((7432339208719 - 1) / 101) 7432339208719 = 7034406095501 := by
  unfold modPowWithFuel
  have hm_not : ¬ (7432339208719 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 44 = 25 + (19) by rfl]
  rw [modPowLoop_add 25 (19), prime_7432339208719_g3_mp_s1]
  exact prime_7432339208719_g3_mp_s2
private theorem prime_7432339208719_g3_chk : gcd (modPowWithFuel 44 3 ((7432339208719 - 1) / 101) 7432339208719 - 1) 7432339208719 = 1 := by
  rw [prime_7432339208719_g3_mp]
  decide
private theorem prime_7432339208719_g4_mp_s1 :
    modPowStepN 25 (3 % 7432339208719) ((7432339208719 - 1) / 44029) 7432339208719 1 = (1329193038037, 5, 278036853946) := by
  decide
private theorem prime_7432339208719_g4_mp_s2 :
    modPowLoop 19 1329193038037 5 7432339208719 278036853946 = 1692044395169 := by
  decide
private theorem prime_7432339208719_g4_mp : modPowWithFuel 44 3 ((7432339208719 - 1) / 44029) 7432339208719 = 1692044395169 := by
  unfold modPowWithFuel
  have hm_not : ¬ (7432339208719 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 44 = 25 + (19) by rfl]
  rw [modPowLoop_add 25 (19), prime_7432339208719_g4_mp_s1]
  exact prime_7432339208719_g4_mp_s2
private theorem prime_7432339208719_g4_chk : gcd (modPowWithFuel 44 3 ((7432339208719 - 1) / 44029) 7432339208719 - 1) 7432339208719 = 1 := by
  rw [prime_7432339208719_g4_mp]
  decide
private theorem prime_7432339208719_cert : IsPrime 7432339208719 := by
  apply pocklington_list 7432339208719 44 3 [(2, 1), (3, 1), (101, 1), (44029, 1)]
  · decide
  · decide
  · decide
  · exact prime_7432339208719_pow_chk
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, prime_7432339208719_g1_chk⟩
    · dsimp only; exact ⟨prime_3_cert, by decide, by decide, prime_7432339208719_g2_chk⟩
    · dsimp only; exact ⟨prime_101_cert, by decide, by decide, prime_7432339208719_g3_chk⟩
    · dsimp only; exact ⟨prime_44029_cert, by decide, by decide, prime_7432339208719_g4_chk⟩
  · decide

private theorem prime_79241_cert : IsPrime 79241 := by
  apply pocklington_list 79241 18 3 [(2, 3), (5, 1), (7, 1), (283, 1)]
  · decide
  · decide
  · decide
  · decide
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_5_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_7_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_283_cert, by decide, by decide, by decide⟩
  · decide

private theorem prime_341117531003194129_pow_chk_s1 :
    modPowStepN 25 (13 % 341117531003194129) (341117531003194129 - 1) 341117531003194129 1 = (232568570937304169, 10166094631, 133056070666085526) := by
  decide
private theorem prime_341117531003194129_pow_chk_s2 :
    modPowStepN 25 232568570937304169 10166094631 341117531003194129 133056070666085526 = (283172078443031838, 302, 98801660529955988) := by
  decide
private theorem prime_341117531003194129_pow_chk_s3 :
    modPowLoop 10 283172078443031838 302 341117531003194129 98801660529955988 = 1 := by
  decide
private theorem prime_341117531003194129_pow_chk : modPowWithFuel 60 13 (341117531003194129 - 1) 341117531003194129 = 1 := by
  unfold modPowWithFuel
  have hm_not : ¬ (341117531003194129 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 60 = 25 + (25 + (10)) by rfl]
  rw [modPowLoop_add 25 (25 + (10)), prime_341117531003194129_pow_chk_s1]
  rw [modPowLoop_add 25 (10), prime_341117531003194129_pow_chk_s2]
  exact prime_341117531003194129_pow_chk_s3
private theorem prime_341117531003194129_g1_mp_s1 :
    modPowStepN 25 (13 % 341117531003194129) ((341117531003194129 - 1) / 2) 341117531003194129 1 = (232568570937304169, 5083047315, 237278229628758638) := by
  decide
private theorem prime_341117531003194129_g1_mp_s2 :
    modPowStepN 25 232568570937304169 5083047315 341117531003194129 237278229628758638 = (283172078443031838, 151, 113560994186883280) := by
  decide
private theorem prime_341117531003194129_g1_mp_s3 :
    modPowLoop 10 283172078443031838 151 341117531003194129 113560994186883280 = 341117531003194128 := by
  decide
private theorem prime_341117531003194129_g1_mp : modPowWithFuel 60 13 ((341117531003194129 - 1) / 2) 341117531003194129 = 341117531003194128 := by
  unfold modPowWithFuel
  have hm_not : ¬ (341117531003194129 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 60 = 25 + (25 + (10)) by rfl]
  rw [modPowLoop_add 25 (25 + (10)), prime_341117531003194129_g1_mp_s1]
  rw [modPowLoop_add 25 (10), prime_341117531003194129_g1_mp_s2]
  exact prime_341117531003194129_g1_mp_s3
private theorem prime_341117531003194129_g1_chk : gcd (modPowWithFuel 60 13 ((341117531003194129 - 1) / 2) 341117531003194129 - 1) 341117531003194129 = 1 := by
  rw [prime_341117531003194129_g1_mp]
  decide
private theorem prime_341117531003194129_g2_mp_s1 :
    modPowStepN 25 (13 % 341117531003194129) ((341117531003194129 - 1) / 3) 341117531003194129 1 = (232568570937304169, 3388698210, 336177357725772345) := by
  decide
private theorem prime_341117531003194129_g2_mp_s2 :
    modPowStepN 25 232568570937304169 3388698210 341117531003194129 336177357725772345 = (283172078443031838, 100, 333242489861822130) := by
  decide
private theorem prime_341117531003194129_g2_mp_s3 :
    modPowLoop 10 283172078443031838 100 341117531003194129 333242489861822130 = 174298295857939128 := by
  decide
private theorem prime_341117531003194129_g2_mp : modPowWithFuel 60 13 ((341117531003194129 - 1) / 3) 341117531003194129 = 174298295857939128 := by
  unfold modPowWithFuel
  have hm_not : ¬ (341117531003194129 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 60 = 25 + (25 + (10)) by rfl]
  rw [modPowLoop_add 25 (25 + (10)), prime_341117531003194129_g2_mp_s1]
  rw [modPowLoop_add 25 (10), prime_341117531003194129_g2_mp_s2]
  exact prime_341117531003194129_g2_mp_s3
private theorem prime_341117531003194129_g2_chk : gcd (modPowWithFuel 60 13 ((341117531003194129 - 1) / 3) 341117531003194129 - 1) 341117531003194129 = 1 := by
  rw [prime_341117531003194129_g2_mp]
  decide
private theorem prime_341117531003194129_g3_mp_s1 :
    modPowStepN 25 (13 % 341117531003194129) ((341117531003194129 - 1) / 101) 341117531003194129 1 = (232568570937304169, 100654402, 91579623418418414) := by
  decide
private theorem prime_341117531003194129_g3_mp_s2 :
    modPowStepN 25 232568570937304169 100654402 341117531003194129 91579623418418414 = (283172078443031838, 2, 291499327445593148) := by
  decide
private theorem prime_341117531003194129_g3_mp_s3 :
    modPowLoop 10 283172078443031838 2 341117531003194129 291499327445593148 = 26397399537068650 := by
  decide
private theorem prime_341117531003194129_g3_mp : modPowWithFuel 60 13 ((341117531003194129 - 1) / 101) 341117531003194129 = 26397399537068650 := by
  unfold modPowWithFuel
  have hm_not : ¬ (341117531003194129 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 60 = 25 + (25 + (10)) by rfl]
  rw [modPowLoop_add 25 (25 + (10)), prime_341117531003194129_g3_mp_s1]
  rw [modPowLoop_add 25 (10), prime_341117531003194129_g3_mp_s2]
  exact prime_341117531003194129_g3_mp_s3
private theorem prime_341117531003194129_g3_chk : gcd (modPowWithFuel 60 13 ((341117531003194129 - 1) / 101) 341117531003194129 - 1) 341117531003194129 = 1 := by
  rw [prime_341117531003194129_g3_mp]
  decide
private theorem prime_341117531003194129_g4_mp_s1 :
    modPowStepN 25 (13 % 341117531003194129) ((341117531003194129 - 1) / 79241) 341117531003194129 1 = (232568570937304169, 128293, 69806336316037636) := by
  decide
private theorem prime_341117531003194129_g4_mp_s2 :
    modPowStepN 25 232568570937304169 128293 341117531003194129 69806336316037636 = (75202182379681349, 0, 118819919042072036) := by
  decide
private theorem prime_341117531003194129_g4_mp_s3 :
    modPowLoop 10 75202182379681349 0 341117531003194129 118819919042072036 = 118819919042072036 := by
  decide
private theorem prime_341117531003194129_g4_mp : modPowWithFuel 60 13 ((341117531003194129 - 1) / 79241) 341117531003194129 = 118819919042072036 := by
  unfold modPowWithFuel
  have hm_not : ¬ (341117531003194129 <= 1) := by decide
  simp only [hm_not, ↓reduceIte]
  rw [show 60 = 25 + (25 + (10)) by rfl]
  rw [modPowLoop_add 25 (25 + (10)), prime_341117531003194129_g4_mp_s1]
  rw [modPowLoop_add 25 (10), prime_341117531003194129_g4_mp_s2]
  exact prime_341117531003194129_g4_mp_s3
private theorem prime_341117531003194129_g4_chk : gcd (modPowWithFuel 60 13 ((341117531003194129 - 1) / 79241) 341117531003194129 - 1) 341117531003194129 = 1 := by
  rw [prime_341117531003194129_g4_mp]
  decide
private theorem prime_341117531003194129_cert : IsPrime 341117531003194129 := by
  apply pocklington_list 341117531003194129 60 13 [(2, 4), (3, 2), (101, 1), (79241, 1)]
  · decide
  · decide
  · decide
  · exact prime_341117531003194129_pow_chk
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, prime_341117531003194129_g1_chk⟩
    · dsimp only; exact ⟨prime_3_cert, by decide, by decide, prime_341117531003194129_g2_chk⟩
    · dsimp only; exact ⟨prime_101_cert, by decide, by decide, prime_341117531003194129_g3_chk⟩
    · dsimp only; exact ⟨prime_79241_cert, by decide, by decide, prime_341117531003194129_g4_chk⟩
  · decide

theorem pow2_k4_p1_is_prime : IsPrime 3 := prime_3_cert
theorem pow2_k4_p2_is_prime : IsPrime 5 := prime_5_cert
private theorem k4_carry_2_2_chk : kummerCarryCount (2 ^ 4) 2 2 = 3 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 2 > 2 ^ 4) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  decide
private theorem k4_carry_j_2_chk : kummerCarryCount (2 ^ 4) 6 2 = 3 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 6 > 2 ^ 4) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  decide
private theorem k4_carry_p1_chk : kummerCarryCount (2 ^ 4) 6 3 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide
private theorem k4_carry_p2_chk : kummerCarryCount (2 ^ 4) 6 5 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide
theorem strict_2pow4_kernel_check :
    kummerCarryCount (2 ^ 4) 2 2 = 3 /\
    kummerCarryCount (2 ^ 4) 6 2 = 3 /\
    (kummerCarryCount (2 ^ 4) 6 3 = 0 /\ IsPrime 3 /\ 3 ∣ (2 ^ 4 - 1)) /\
    (kummerCarryCount (2 ^ 4) 6 5 = 0 /\ IsPrime 5 /\ 5 ∣ (2 ^ 4 - 1)) := by
  refine ⟨k4_carry_2_2_chk, k4_carry_j_2_chk, ?_⟩
  refine ⟨⟨k4_carry_p1_chk, pow2_k4_p1_is_prime, by decide⟩, ?_⟩
  exact ⟨k4_carry_p2_chk, pow2_k4_p2_is_prime, by decide⟩

theorem pow2_k9_p1_is_prime : IsPrime 7 := prime_7_cert
theorem pow2_k9_p2_is_prime : IsPrime 73 := prime_73_cert
private theorem k9_carry_2_2_chk : kummerCarryCount (2 ^ 9) 2 2 = 8 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 2 > 2 ^ 9) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  decide
private theorem k9_carry_j_2_chk : kummerCarryCount (2 ^ 9) 147 2 = 9 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 147 > 2 ^ 9) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  decide
private theorem k9_carry_p1_chk : kummerCarryCount (2 ^ 9) 147 7 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide
private theorem k9_carry_p2_chk : kummerCarryCount (2 ^ 9) 147 73 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide
theorem strict_2pow9_kernel_check :
    kummerCarryCount (2 ^ 9) 2 2 = 8 /\
    kummerCarryCount (2 ^ 9) 147 2 = 9 /\
    (kummerCarryCount (2 ^ 9) 147 7 = 0 /\ IsPrime 7 /\ 7 ∣ (2 ^ 9 - 1)) /\
    (kummerCarryCount (2 ^ 9) 147 73 = 0 /\ IsPrime 73 /\ 73 ∣ (2 ^ 9 - 1)) := by
  refine ⟨k9_carry_2_2_chk, k9_carry_j_2_chk, ?_⟩
  refine ⟨⟨k9_carry_p1_chk, pow2_k9_p1_is_prime, by decide⟩, ?_⟩
  exact ⟨k9_carry_p2_chk, pow2_k9_p2_is_prime, by decide⟩

theorem pow2_k11_p1_is_prime : IsPrime 23 := prime_23_cert
theorem pow2_k11_p2_is_prime : IsPrime 89 := prime_89_cert
private theorem k11_carry_2_2_chk : kummerCarryCount (2 ^ 11) 2 2 = 10 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 2 > 2 ^ 11) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  decide
private theorem k11_carry_j_2_chk : kummerCarryCount (2 ^ 11) 713 2 = 11 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 713 > 2 ^ 11) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  decide
private theorem k11_carry_p1_chk : kummerCarryCount (2 ^ 11) 713 23 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide
private theorem k11_carry_p2_chk : kummerCarryCount (2 ^ 11) 713 89 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide
theorem strict_2pow11_kernel_check :
    kummerCarryCount (2 ^ 11) 2 2 = 10 /\
    kummerCarryCount (2 ^ 11) 713 2 = 11 /\
    (kummerCarryCount (2 ^ 11) 713 23 = 0 /\ IsPrime 23 /\ 23 ∣ (2 ^ 11 - 1)) /\
    (kummerCarryCount (2 ^ 11) 713 89 = 0 /\ IsPrime 89 /\ 89 ∣ (2 ^ 11 - 1)) := by
  refine ⟨k11_carry_2_2_chk, k11_carry_j_2_chk, ?_⟩
  refine ⟨⟨k11_carry_p1_chk, pow2_k11_p1_is_prime, by decide⟩, ?_⟩
  exact ⟨k11_carry_p2_chk, pow2_k11_p2_is_prime, by decide⟩

theorem pow2_k41_p1_is_prime : IsPrime 13367 := prime_13367_cert
theorem pow2_k41_p2_is_prime : IsPrime 164511353 := prime_164511353_cert
private theorem k41_carry_2_2_chk : kummerCarryCount (2 ^ 41) 2 2 = 40 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 2 > 2 ^ 41) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  decide
private theorem k41_carry_j_2_chk : kummerCarryCount (2 ^ 41) 285920731515 2 = 41 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 285920731515 > 2 ^ 41) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  decide
private theorem k41_carry_p1_chk : kummerCarryCount (2 ^ 41) 285920731515 13367 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide
private theorem k41_carry_p2_chk : kummerCarryCount (2 ^ 41) 285920731515 164511353 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide
theorem strict_2pow41_kernel_check :
    kummerCarryCount (2 ^ 41) 2 2 = 40 /\
    kummerCarryCount (2 ^ 41) 285920731515 2 = 41 /\
    (kummerCarryCount (2 ^ 41) 285920731515 13367 = 0 /\ IsPrime 13367 /\ 13367 ∣ (2 ^ 41 - 1)) /\
    (kummerCarryCount (2 ^ 41) 285920731515 164511353 = 0 /\ IsPrime 164511353 /\ 164511353 ∣ (2 ^ 41 - 1)) := by
  refine ⟨k41_carry_2_2_chk, k41_carry_j_2_chk, ?_⟩
  refine ⟨⟨k41_carry_p1_chk, pow2_k41_p1_is_prime, by decide⟩, ?_⟩
  exact ⟨k41_carry_p2_chk, pow2_k41_p2_is_prime, by decide⟩

theorem pow2_k67_p1_is_prime : IsPrime 193707721 := prime_193707721_cert
theorem pow2_k67_p2_is_prime : IsPrime 761838257287 := prime_761838257287_cert
private theorem k67_carry_2_2_chk : kummerCarryCount (2 ^ 67) 2 2 = 66 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 2 > 2 ^ 67) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  decide
private theorem k67_carry_j_2_chk : kummerCarryCount (2 ^ 67) 23206563898901803639 2 = 67 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 23206563898901803639 > 2 ^ 67) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  decide
private theorem k67_carry_p1_chk : kummerCarryCount (2 ^ 67) 23206563898901803639 193707721 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide
private theorem k67_carry_p2_chk : kummerCarryCount (2 ^ 67) 23206563898901803639 761838257287 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide
theorem strict_2pow67_kernel_check :
    kummerCarryCount (2 ^ 67) 2 2 = 66 /\
    kummerCarryCount (2 ^ 67) 23206563898901803639 2 = 67 /\
    (kummerCarryCount (2 ^ 67) 23206563898901803639 193707721 = 0 /\ IsPrime 193707721 /\ 193707721 ∣ (2 ^ 67 - 1)) /\
    (kummerCarryCount (2 ^ 67) 23206563898901803639 761838257287 = 0 /\ IsPrime 761838257287 /\ 761838257287 ∣ (2 ^ 67 - 1)) := by
  refine ⟨k67_carry_2_2_chk, k67_carry_j_2_chk, ?_⟩
  refine ⟨⟨k67_carry_p1_chk, pow2_k67_p1_is_prime, by decide⟩, ?_⟩
  exact ⟨k67_carry_p2_chk, pow2_k67_p2_is_prime, by decide⟩

theorem pow2_k101_p1_is_prime : IsPrime 7432339208719 := prime_7432339208719_cert
theorem pow2_k101_p2_is_prime : IsPrime 341117531003194129 := prime_341117531003194129_cert
private theorem k101_carry_2_2_chk_s1 :
    kummerStepN 25 2 (2 ^ 101 - 2) 2 0 0 = (0, 75557863725914323419135, 1, 24) := by
  decide
private theorem k101_carry_2_2_chk_s2 :
    kummerStepN 25 0 75557863725914323419135 2 1 24 = (0, 2251799813685247, 1, 49) := by
  decide
private theorem k101_carry_2_2_chk_s3 :
    kummerStepN 25 0 2251799813685247 2 1 49 = (0, 67108863, 1, 74) := by
  decide
private theorem k101_carry_2_2_chk_s4 :
    kummerStepN 25 0 67108863 2 1 74 = (0, 1, 1, 99) := by
  decide
private theorem k101_carry_2_2_chk_s5 :
    kummerCarryLoop 3 0 1 2 1 99 = 100 := by
  decide
private theorem k101_carry_2_2_chk : kummerCarryCount (2 ^ 101) 2 2 = 100 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 2 > 2 ^ 101) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  rw [show 101 + 2 = 25 + (25 + (25 + (25 + (3)))) by rfl]
  rw [kummerCarryLoop_add 25 (25 + (25 + (25 + (3)))), k101_carry_2_2_chk_s1]
  rw [kummerCarryLoop_add 25 (25 + (25 + (3))), k101_carry_2_2_chk_s2]
  rw [kummerCarryLoop_add 25 (25 + (3)), k101_carry_2_2_chk_s3]
  rw [kummerCarryLoop_add 25 (3), k101_carry_2_2_chk_s4]
  exact k101_carry_2_2_chk_s5
private theorem k101_carry_j_2_chk_s1 :
    kummerStepN 25 137177249633792241973877360183 (2 ^ 101 - 137177249633792241973877360183) 2 0 0 = (4088200617843635141071, 71469663108070688278064, 1, 25) := by
  decide
private theorem k101_carry_j_2_chk_s2 :
    kummerStepN 25 4088200617843635141071 71469663108070688278064 2 1 25 = (121837872798551, 2129961940886696, 1, 50) := by
  decide
private theorem k101_carry_j_2_chk_s3 :
    kummerStepN 25 121837872798551 2129961940886696 2 1 50 = (3631051, 63477812, 1, 75) := by
  decide
private theorem k101_carry_j_2_chk_s4 :
    kummerStepN 25 3631051 63477812 2 1 75 = (0, 1, 1, 100) := by
  decide
private theorem k101_carry_j_2_chk_s5 :
    kummerCarryLoop 3 0 1 2 1 100 = 101 := by
  decide
private theorem k101_carry_j_2_chk : kummerCarryCount (2 ^ 101) 137177249633792241973877360183 2 = 101 := by
  unfold kummerCarryCount
  have hcond : (2 < 2 || 137177249633792241973877360183 > 2 ^ 101) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.log2_two_pow]
  rw [show 101 + 2 = 25 + (25 + (25 + (25 + (3)))) by rfl]
  rw [kummerCarryLoop_add 25 (25 + (25 + (25 + (3)))), k101_carry_j_2_chk_s1]
  rw [kummerCarryLoop_add 25 (25 + (25 + (3))), k101_carry_j_2_chk_s2]
  rw [kummerCarryLoop_add 25 (25 + (3)), k101_carry_j_2_chk_s3]
  rw [kummerCarryLoop_add 25 (3), k101_carry_j_2_chk_s4]
  exact k101_carry_j_2_chk_s5
private theorem k101_carry_p1_chk : kummerCarryCount (2 ^ 101) 137177249633792241973877360183 7432339208719 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide
private theorem k101_carry_p2_chk : kummerCarryCount (2 ^ 101) 137177249633792241973877360183 341117531003194129 = 0 := by
  unfold kummerCarryCount
  simp only [Nat.log2_two_pow]
  decide
theorem strict_2pow101_kernel_check :
    kummerCarryCount (2 ^ 101) 2 2 = 100 /\
    kummerCarryCount (2 ^ 101) 137177249633792241973877360183 2 = 101 /\
    (kummerCarryCount (2 ^ 101) 137177249633792241973877360183 7432339208719 = 0 /\ IsPrime 7432339208719 /\ 7432339208719 ∣ (2 ^ 101 - 1)) /\
    (kummerCarryCount (2 ^ 101) 137177249633792241973877360183 341117531003194129 = 0 /\ IsPrime 341117531003194129 /\ 341117531003194129 ∣ (2 ^ 101 - 1)) := by
  refine ⟨k101_carry_2_2_chk, k101_carry_j_2_chk, ?_⟩
  refine ⟨⟨k101_carry_p1_chk, pow2_k101_p1_is_prime, by decide⟩, ?_⟩
  exact ⟨k101_carry_p2_chk, pow2_k101_p2_is_prime, by decide⟩

end Erdos699R07
