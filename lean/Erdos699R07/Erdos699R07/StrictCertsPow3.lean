/-
  Erdos699R07/StrictCertsPow3.lean
  Pure Lean 4 (Init-only) Pocklington + Kummer strict witness certificates for 3^{2,3,5,7,13}+1
-/

import Erdos699R07.PocklingtonCore

namespace Erdos699R07

private theorem prime_2_cert : IsPrime 2 := isPrimeNat_sound 2 (by decide)
private theorem prime_3_cert : IsPrime 3 := isPrimeNat_sound 3 (by decide)
private theorem prime_5_cert : IsPrime 5 := isPrimeNat_sound 5 (by decide)
private theorem prime_7_cert : IsPrime 7 := isPrimeNat_sound 7 (by decide)
private theorem prime_11_cert : IsPrime 11 := isPrimeNat_sound 11 (by decide)
private theorem prime_13_cert : IsPrime 13 := isPrimeNat_sound 13 (by decide)
private theorem prime_61_cert : IsPrime 61 := isPrimeNat_sound 61 (by decide)
private theorem prime_547_cert : IsPrime 547 := isPrimeNat_sound 547 (by decide)
private theorem prime_1093_cert : IsPrime 1093 := isPrimeNat_sound 1093 (by decide)

private theorem prime_398581_cert : IsPrime 398581 := by
  apply pocklington_list 398581 20 2 [(2, 2), (3, 1), (5, 1), (7, 1), (13, 1)]
  · decide
  · decide
  · decide
  · decide
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_3_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_5_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_7_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_13_cert, by decide, by decide, by decide⟩
  · decide

private theorem prime_797161_cert : IsPrime 797161 := by
  apply pocklington_list 797161 21 17 [(2, 3), (3, 1), (5, 1), (7, 1), (13, 1)]
  · decide
  · decide
  · decide
  · decide
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl
    · dsimp only; exact ⟨prime_2_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_3_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_5_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_7_cert, by decide, by decide, by decide⟩
    · dsimp only; exact ⟨prime_13_cert, by decide, by decide, by decide⟩
  · decide

theorem pow3_m2_p1_is_prime : IsPrime 5 := prime_5_cert
theorem strict_3pow2p1_kernel_check :
    kummerCarryCount 10 3 3 = 1 /\
    kummerCarryCount 10 5 3 = 2 /\
    (kummerCarryCount 10 5 5 = 0 /\ IsPrime 5 /\ 5 ∣ 10) := by
  refine ⟨by decide, by decide, ?_⟩
  exact ⟨by decide, pow3_m2_p1_is_prime, by decide⟩

theorem pow3_m3_p1_is_prime : IsPrime 7 := prime_7_cert
theorem pow3_m3_p2_is_prime : IsPrime 13 := prime_13_cert
theorem strict_3pow3p1_kernel_check :
    kummerCarryCount 28 3 3 = 2 /\
    kummerCarryCount 28 14 3 = 3 /\
    (kummerCarryCount 28 14 7 = 0 /\ IsPrime 7 /\ 7 ∣ 28) /\
    (kummerCarryCount 28 14 13 = 0 /\ IsPrime 13 /\ 13 ∣ 26) := by
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨⟨by decide, pow3_m3_p1_is_prime, by decide⟩, ?_⟩
  exact ⟨by decide, pow3_m3_p2_is_prime, by decide⟩

theorem pow3_m5_p1_is_prime : IsPrime 11 := prime_11_cert
theorem pow3_m5_p2_is_prime : IsPrime 61 := prime_61_cert
theorem strict_3pow5p1_kernel_check :
    kummerCarryCount 244 3 3 = 4 /\
    kummerCarryCount 244 122 3 = 5 /\
    (kummerCarryCount 244 122 11 = 0 /\ IsPrime 11 /\ 11 ∣ 242) /\
    (kummerCarryCount 244 122 61 = 0 /\ IsPrime 61 /\ 61 ∣ 244) := by
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨⟨by decide, pow3_m5_p1_is_prime, by decide⟩, ?_⟩
  exact ⟨by decide, pow3_m5_p2_is_prime, by decide⟩

theorem pow3_m7_p1_is_prime : IsPrime 547 := prime_547_cert
theorem pow3_m7_p2_is_prime : IsPrime 1093 := prime_1093_cert
theorem strict_3pow7p1_kernel_check :
    kummerCarryCount 2188 3 3 = 6 /\
    kummerCarryCount 2188 1094 3 = 7 /\
    (kummerCarryCount 2188 1094 547 = 0 /\ IsPrime 547 /\ 547 ∣ 2188) /\
    (kummerCarryCount 2188 1094 1093 = 0 /\ IsPrime 1093 /\ 1093 ∣ 2186) := by
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨⟨by decide, pow3_m7_p1_is_prime, by decide⟩, ?_⟩
  exact ⟨by decide, pow3_m7_p2_is_prime, by decide⟩

theorem pow3_m13_p1_is_prime : IsPrime 398581 := prime_398581_cert
theorem pow3_m13_p2_is_prime : IsPrime 797161 := prime_797161_cert
theorem strict_3pow13p1_kernel_check :
    kummerCarryCount 1594324 3 3 = 12 /\
    kummerCarryCount 1594324 797162 3 = 13 /\
    (kummerCarryCount 1594324 797162 398581 = 0 /\ IsPrime 398581 /\ 398581 ∣ 1594324) /\
    (kummerCarryCount 1594324 797162 797161 = 0 /\ IsPrime 797161 /\ 797161 ∣ 1594322) := by
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨⟨by decide, pow3_m13_p1_is_prime, by decide⟩, ?_⟩
  exact ⟨by decide, pow3_m13_p2_is_prime, by decide⟩

end Erdos699R07
