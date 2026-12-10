import Goldbach.Certificate
import Goldbach.WitnessData

/-!
# Kernel-Certified Bounded Strong Goldbach Theorems (`[4, 4002]`)

Every theorem in this module is checked inside Lean 4's trusted kernel using
`decide` (zero `sorry`, zero `native_decide` / `Lean.ofReduceBool`).

Certifies 40 consecutive 50-element witness chunks covering `[4, 4002]`,
stitches them via `goldbachRange_append_step2` into `goldbach_up_to_4000`,
and certifies exact minimal Goldbach prime records `p(2n)` up to `4000`
(including the first record exceeding 100: `p(2642) = 103`).
-/

namespace Goldbach

theorem chunk_4_102 : GoldbachRange 4 102 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_4_102 (by decide) (by decide) (by decide)
theorem chunk_104_202 : GoldbachRange 104 202 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_104_202 (by decide) (by decide) (by decide)
theorem chunk_204_302 : GoldbachRange 204 302 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_204_302 (by decide) (by decide) (by decide)
theorem chunk_304_402 : GoldbachRange 304 402 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_304_402 (by decide) (by decide) (by decide)
theorem chunk_404_502 : GoldbachRange 404 502 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_404_502 (by decide) (by decide) (by decide)
theorem chunk_504_602 : GoldbachRange 504 602 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_504_602 (by decide) (by decide) (by decide)
theorem chunk_604_702 : GoldbachRange 604 702 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_604_702 (by decide) (by decide) (by decide)
theorem chunk_704_802 : GoldbachRange 704 802 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_704_802 (by decide) (by decide) (by decide)
theorem chunk_804_902 : GoldbachRange 804 902 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_804_902 (by decide) (by decide) (by decide)
theorem chunk_904_1002 : GoldbachRange 904 1002 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_904_1002 (by decide) (by decide) (by decide)
theorem chunk_1004_1102 : GoldbachRange 1004 1102 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_1004_1102 (by decide) (by decide) (by decide)
theorem chunk_1104_1202 : GoldbachRange 1104 1202 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_1104_1202 (by decide) (by decide) (by decide)
theorem chunk_1204_1302 : GoldbachRange 1204 1302 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_1204_1302 (by decide) (by decide) (by decide)
theorem chunk_1304_1402 : GoldbachRange 1304 1402 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_1304_1402 (by decide) (by decide) (by decide)
theorem chunk_1404_1502 : GoldbachRange 1404 1502 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_1404_1502 (by decide) (by decide) (by decide)
theorem chunk_1504_1602 : GoldbachRange 1504 1602 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_1504_1602 (by decide) (by decide) (by decide)
theorem chunk_1604_1702 : GoldbachRange 1604 1702 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_1604_1702 (by decide) (by decide) (by decide)
theorem chunk_1704_1802 : GoldbachRange 1704 1802 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_1704_1802 (by decide) (by decide) (by decide)
theorem chunk_1804_1902 : GoldbachRange 1804 1902 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_1804_1902 (by decide) (by decide) (by decide)
theorem chunk_1904_2002 : GoldbachRange 1904 2002 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_1904_2002 (by decide) (by decide) (by decide)
theorem chunk_2004_2102 : GoldbachRange 2004 2102 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_2004_2102 (by decide) (by decide) (by decide)
theorem chunk_2104_2202 : GoldbachRange 2104 2202 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_2104_2202 (by decide) (by decide) (by decide)
theorem chunk_2204_2302 : GoldbachRange 2204 2302 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_2204_2302 (by decide) (by decide) (by decide)
theorem chunk_2304_2402 : GoldbachRange 2304 2402 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_2304_2402 (by decide) (by decide) (by decide)
theorem chunk_2404_2502 : GoldbachRange 2404 2502 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_2404_2502 (by decide) (by decide) (by decide)
theorem chunk_2504_2602 : GoldbachRange 2504 2602 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_2504_2602 (by decide) (by decide) (by decide)
theorem chunk_2604_2702 : GoldbachRange 2604 2702 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_2604_2702 (by decide) (by decide) (by decide)
theorem chunk_2704_2802 : GoldbachRange 2704 2802 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_2704_2802 (by decide) (by decide) (by decide)
theorem chunk_2804_2902 : GoldbachRange 2804 2902 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_2804_2902 (by decide) (by decide) (by decide)
theorem chunk_2904_3002 : GoldbachRange 2904 3002 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_2904_3002 (by decide) (by decide) (by decide)
theorem chunk_3004_3102 : GoldbachRange 3004 3102 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_3004_3102 (by decide) (by decide) (by decide)
theorem chunk_3104_3202 : GoldbachRange 3104 3202 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_3104_3202 (by decide) (by decide) (by decide)
theorem chunk_3204_3302 : GoldbachRange 3204 3302 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_3204_3302 (by decide) (by decide) (by decide)
theorem chunk_3304_3402 : GoldbachRange 3304 3402 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_3304_3402 (by decide) (by decide) (by decide)
theorem chunk_3404_3502 : GoldbachRange 3404 3502 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_3404_3502 (by decide) (by decide) (by decide)
theorem chunk_3504_3602 : GoldbachRange 3504 3602 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_3504_3602 (by decide) (by decide) (by decide)
theorem chunk_3604_3702 : GoldbachRange 3604 3702 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_3604_3702 (by decide) (by decide) (by decide)
theorem chunk_3704_3802 : GoldbachRange 3704 3802 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_3704_3802 (by decide) (by decide) (by decide)
theorem chunk_3804_3902 : GoldbachRange 3804 3902 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_3804_3902 (by decide) (by decide) (by decide)
theorem chunk_3904_4002 : GoldbachRange 3904 4002 :=
  goldbachRange_of_verifyWitnesses WitnessData.w_3904_4002 (by decide) (by decide) (by decide)

private theorem stitched_4_202 : GoldbachRange 4 202 :=
  goldbachRange_append_step2 (b := 102) (by decide) chunk_4_102 chunk_104_202
private theorem stitched_4_302 : GoldbachRange 4 302 :=
  goldbachRange_append_step2 (b := 202) (by decide) stitched_4_202 chunk_204_302
private theorem stitched_4_402 : GoldbachRange 4 402 :=
  goldbachRange_append_step2 (b := 302) (by decide) stitched_4_302 chunk_304_402
private theorem stitched_4_502 : GoldbachRange 4 502 :=
  goldbachRange_append_step2 (b := 402) (by decide) stitched_4_402 chunk_404_502
private theorem stitched_4_602 : GoldbachRange 4 602 :=
  goldbachRange_append_step2 (b := 502) (by decide) stitched_4_502 chunk_504_602
private theorem stitched_4_702 : GoldbachRange 4 702 :=
  goldbachRange_append_step2 (b := 602) (by decide) stitched_4_602 chunk_604_702
private theorem stitched_4_802 : GoldbachRange 4 802 :=
  goldbachRange_append_step2 (b := 702) (by decide) stitched_4_702 chunk_704_802
private theorem stitched_4_902 : GoldbachRange 4 902 :=
  goldbachRange_append_step2 (b := 802) (by decide) stitched_4_802 chunk_804_902
private theorem stitched_4_1002 : GoldbachRange 4 1002 :=
  goldbachRange_append_step2 (b := 902) (by decide) stitched_4_902 chunk_904_1002
private theorem stitched_4_1102 : GoldbachRange 4 1102 :=
  goldbachRange_append_step2 (b := 1002) (by decide) stitched_4_1002 chunk_1004_1102
private theorem stitched_4_1202 : GoldbachRange 4 1202 :=
  goldbachRange_append_step2 (b := 1102) (by decide) stitched_4_1102 chunk_1104_1202
private theorem stitched_4_1302 : GoldbachRange 4 1302 :=
  goldbachRange_append_step2 (b := 1202) (by decide) stitched_4_1202 chunk_1204_1302
private theorem stitched_4_1402 : GoldbachRange 4 1402 :=
  goldbachRange_append_step2 (b := 1302) (by decide) stitched_4_1302 chunk_1304_1402
private theorem stitched_4_1502 : GoldbachRange 4 1502 :=
  goldbachRange_append_step2 (b := 1402) (by decide) stitched_4_1402 chunk_1404_1502
private theorem stitched_4_1602 : GoldbachRange 4 1602 :=
  goldbachRange_append_step2 (b := 1502) (by decide) stitched_4_1502 chunk_1504_1602
private theorem stitched_4_1702 : GoldbachRange 4 1702 :=
  goldbachRange_append_step2 (b := 1602) (by decide) stitched_4_1602 chunk_1604_1702
private theorem stitched_4_1802 : GoldbachRange 4 1802 :=
  goldbachRange_append_step2 (b := 1702) (by decide) stitched_4_1702 chunk_1704_1802
private theorem stitched_4_1902 : GoldbachRange 4 1902 :=
  goldbachRange_append_step2 (b := 1802) (by decide) stitched_4_1802 chunk_1804_1902

/-- Every even integer `4 ≤ n ≤ 2002` is a sum of two primes (kernel-certified). -/
theorem goldbach_up_to_2002 : GoldbachUpTo 2002 :=
  goldbachRange_append_step2 (b := 1902) (by decide) stitched_4_1902 chunk_1904_2002

/-- Every even integer `4 ≤ n ≤ 2000` is a sum of two primes (kernel-certified). -/
theorem goldbach_up_to_2000 : GoldbachUpTo 2000 :=
  goldbachRange_mono goldbach_up_to_2002 (by decide) (by decide)

/-- Every odd integer `7 ≤ n ≤ 2003` is a sum of three primes (immediate corollary). -/
theorem weak_goldbach_up_to_2003 : WeakGoldbachUpTo 2003 :=
  strongUpTo_implies_weakUpTo goldbach_up_to_2000

private theorem stitched_4_2102 : GoldbachRange 4 2102 :=
  goldbachRange_append_step2 (b := 2002) (by decide) goldbach_up_to_2002 chunk_2004_2102
private theorem stitched_4_2202 : GoldbachRange 4 2202 :=
  goldbachRange_append_step2 (b := 2102) (by decide) stitched_4_2102 chunk_2104_2202
private theorem stitched_4_2302 : GoldbachRange 4 2302 :=
  goldbachRange_append_step2 (b := 2202) (by decide) stitched_4_2202 chunk_2204_2302
private theorem stitched_4_2402 : GoldbachRange 4 2402 :=
  goldbachRange_append_step2 (b := 2302) (by decide) stitched_4_2302 chunk_2304_2402
private theorem stitched_4_2502 : GoldbachRange 4 2502 :=
  goldbachRange_append_step2 (b := 2402) (by decide) stitched_4_2402 chunk_2404_2502
private theorem stitched_4_2602 : GoldbachRange 4 2602 :=
  goldbachRange_append_step2 (b := 2502) (by decide) stitched_4_2502 chunk_2504_2602
private theorem stitched_4_2702 : GoldbachRange 4 2702 :=
  goldbachRange_append_step2 (b := 2602) (by decide) stitched_4_2602 chunk_2604_2702
private theorem stitched_4_2802 : GoldbachRange 4 2802 :=
  goldbachRange_append_step2 (b := 2702) (by decide) stitched_4_2702 chunk_2704_2802
private theorem stitched_4_2902 : GoldbachRange 4 2902 :=
  goldbachRange_append_step2 (b := 2802) (by decide) stitched_4_2802 chunk_2804_2902
private theorem stitched_4_3002 : GoldbachRange 4 3002 :=
  goldbachRange_append_step2 (b := 2902) (by decide) stitched_4_2902 chunk_2904_3002
private theorem stitched_4_3102 : GoldbachRange 4 3102 :=
  goldbachRange_append_step2 (b := 3002) (by decide) stitched_4_3002 chunk_3004_3102
private theorem stitched_4_3202 : GoldbachRange 4 3202 :=
  goldbachRange_append_step2 (b := 3102) (by decide) stitched_4_3102 chunk_3104_3202
private theorem stitched_4_3302 : GoldbachRange 4 3302 :=
  goldbachRange_append_step2 (b := 3202) (by decide) stitched_4_3202 chunk_3204_3302
private theorem stitched_4_3402 : GoldbachRange 4 3402 :=
  goldbachRange_append_step2 (b := 3302) (by decide) stitched_4_3302 chunk_3304_3402
private theorem stitched_4_3502 : GoldbachRange 4 3502 :=
  goldbachRange_append_step2 (b := 3402) (by decide) stitched_4_3402 chunk_3404_3502
private theorem stitched_4_3602 : GoldbachRange 4 3602 :=
  goldbachRange_append_step2 (b := 3502) (by decide) stitched_4_3502 chunk_3504_3602
private theorem stitched_4_3702 : GoldbachRange 4 3702 :=
  goldbachRange_append_step2 (b := 3602) (by decide) stitched_4_3602 chunk_3604_3702
private theorem stitched_4_3802 : GoldbachRange 4 3802 :=
  goldbachRange_append_step2 (b := 3702) (by decide) stitched_4_3702 chunk_3704_3802
private theorem stitched_4_3902 : GoldbachRange 4 3902 :=
  goldbachRange_append_step2 (b := 3802) (by decide) stitched_4_3802 chunk_3804_3902

/-- Every even integer `4 ≤ n ≤ 4002` is a sum of two primes (kernel-certified). -/
theorem goldbach_up_to_4002 : GoldbachUpTo 4002 :=
  goldbachRange_append_step2 (b := 3902) (by decide) stitched_4_3902 chunk_3904_4002

/-- Every even integer `4 ≤ n ≤ 4000` is a sum of two primes (kernel-certified). -/
theorem goldbach_up_to_4000 : GoldbachUpTo 4000 :=
  goldbachRange_mono goldbach_up_to_4002 (by decide) (by decide)

/-- Every odd integer `7 ≤ n ≤ 4003` is a sum of three primes. -/
theorem weak_goldbach_up_to_4003 : WeakGoldbachUpTo 4003 :=
  strongUpTo_implies_weakUpTo goldbach_up_to_4000

/-- Independent autonomous verification (no external witness list) for `[4, 200]`. -/
theorem goldbach_search_up_to_200 : GoldbachUpTo 200 :=
  goldbachRange_of_verifyRangeSearch (count := 99) (by decide) (by decide) (by decide)

/-! ## Certified Minimal Goldbach Prime Records `p(2n)` up to `4000` -/

theorem minimal_prime_98_eq : findGoldbachPrime 98 = some 19 := by decide
theorem minimal_prime_98_is_minimal :
    ∀ r, r < 19 → ¬ (IsPrime r ∧ IsPrime (98 - r)) :=
  findGoldbachPrime_minimal minimal_prime_98_eq

theorem minimal_prime_220_eq : findGoldbachPrime 220 = some 23 := by decide
theorem minimal_prime_220_is_minimal :
    ∀ r, r < 23 → ¬ (IsPrime r ∧ IsPrime (220 - r)) :=
  findGoldbachPrime_minimal minimal_prime_220_eq

theorem minimal_prime_308_eq : findGoldbachPrime 308 = some 31 := by decide
theorem minimal_prime_308_is_minimal :
    ∀ r, r < 31 → ¬ (IsPrime r ∧ IsPrime (308 - r)) :=
  findGoldbachPrime_minimal minimal_prime_308_eq

theorem minimal_prime_556_eq : findGoldbachPrime 556 = some 47 := by decide
theorem minimal_prime_556_is_minimal :
    ∀ r, r < 47 → ¬ (IsPrime r ∧ IsPrime (556 - r)) :=
  findGoldbachPrime_minimal minimal_prime_556_eq

theorem minimal_prime_992_eq : findGoldbachPrime 992 = some 73 := by decide
theorem minimal_prime_992_is_minimal :
    ∀ r, r < 73 → ¬ (IsPrime r ∧ IsPrime (992 - r)) :=
  findGoldbachPrime_minimal minimal_prime_992_eq

theorem minimal_prime_2642_eq : findGoldbachPrime 2642 = some 103 := by decide
theorem minimal_prime_2642_is_minimal :
    ∀ r, r < 103 → ¬ (IsPrime r ∧ IsPrime (2642 - r)) :=
  findGoldbachPrime_minimal minimal_prime_2642_eq

end Goldbach
