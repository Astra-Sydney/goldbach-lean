import Goldbach.Certificate
import Goldbach.WitnessData

/-!
# Kernel-Certified Bounded Goldbach Theorems

Every theorem in this module is checked inside Lean 4's trusted kernel using
`decide` (zero `sorry`, zero `native_decide` / `Lean.ofReduceBool`).

We certify 20 consecutive witness chunks covering `[4, 2002]`, compose them via
`goldbachRange_append_step2` into `goldbach_up_to_2000`, deduce `weak_goldbach_up_to_2003`,
demonstrate autonomous range search (`goldbach_search_up_to_200`), and formally certify
exact minimal Goldbach prime records `p(2n)` up to `2000`.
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

/-- Independent autonomous verification (no external witness list) for `[4, 200]`. -/
theorem goldbach_search_up_to_200 : GoldbachUpTo 200 :=
  goldbachRange_of_verifyRangeSearch (count := 99) (by decide) (by decide) (by decide)

/-! ## Certified Minimal Goldbach Prime Records `p(2n)` up to `2000` -/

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

end Goldbach
