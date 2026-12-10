import Goldbach.PrimeLadder
import Goldbach.LadderData
import Goldbach.Verified

/-!
# Kernel-Certified Weak Goldbach up to `1,000,000` (via Prime Ladder Reduction)

Combines `goldbach_up_to_4000 : GoldbachUpTo 4000` with a 250-prime odd ladder
(split into 25 chunks of 10 primes each, consecutive jumps `≤ 3996`, verified by
our `6k ± 1` wheel primality checker inside Lean 4's trusted kernel) to prove:

- `weak_goldbach_up_to_1000000`: every odd integer `7 ≤ n ≤ 1,000,000` is a sum of 3 primes
- `four_primes_up_to_1000000`: every even integer `8 ≤ n ≤ 1,000,000` is a sum of 4 primes
- `all_ge_6_up_to_4002_weak_goldbach`: every integer `6 ≤ n ≤ 4002` (even or odd) is a sum of 3 primes
-/

namespace Goldbach

set_option maxRecDepth 4096

private theorem weak_base : WeakGoldbachUpTo (3 + 4000) :=
  weakGoldbachUpTo_mono weak_goldbach_up_to_4003 (by decide)

private theorem weak_step_1 : WeakGoldbachUpTo (39869 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 3)
    goldbach_up_to_4000 (by decide) LadderData.l_1 weak_base (by decide) (by decide)

private theorem weak_step_2 : WeakGoldbachUpTo (79769 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 39869)
    goldbach_up_to_4000 (by decide) LadderData.l_2 weak_step_1 (by decide) (by decide)

private theorem weak_step_3 : WeakGoldbachUpTo (119659 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 79769)
    goldbach_up_to_4000 (by decide) LadderData.l_3 weak_step_2 (by decide) (by decide)

private theorem weak_step_4 : WeakGoldbachUpTo (159589 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 119659)
    goldbach_up_to_4000 (by decide) LadderData.l_4 weak_step_3 (by decide) (by decide)

private theorem weak_step_5 : WeakGoldbachUpTo (199489 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 159589)
    goldbach_up_to_4000 (by decide) LadderData.l_5 weak_step_4 (by decide) (by decide)

private theorem weak_step_6 : WeakGoldbachUpTo (239357 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 199489)
    goldbach_up_to_4000 (by decide) LadderData.l_6 weak_step_5 (by decide) (by decide)

private theorem weak_step_7 : WeakGoldbachUpTo (279221 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 239357)
    goldbach_up_to_4000 (by decide) LadderData.l_7 weak_step_6 (by decide) (by decide)

private theorem weak_step_8 : WeakGoldbachUpTo (319097 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 279221)
    goldbach_up_to_4000 (by decide) LadderData.l_8 weak_step_7 (by decide) (by decide)

private theorem weak_step_9 : WeakGoldbachUpTo (359003 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 319097)
    goldbach_up_to_4000 (by decide) LadderData.l_9 weak_step_8 (by decide) (by decide)

private theorem weak_step_10 : WeakGoldbachUpTo (398863 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 359003)
    goldbach_up_to_4000 (by decide) LadderData.l_10 weak_step_9 (by decide) (by decide)

private theorem weak_step_11 : WeakGoldbachUpTo (438733 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 398863)
    goldbach_up_to_4000 (by decide) LadderData.l_11 weak_step_10 (by decide) (by decide)

private theorem weak_step_12 : WeakGoldbachUpTo (478603 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 438733)
    goldbach_up_to_4000 (by decide) LadderData.l_12 weak_step_11 (by decide) (by decide)

private theorem weak_step_13 : WeakGoldbachUpTo (518509 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 478603)
    goldbach_up_to_4000 (by decide) LadderData.l_13 weak_step_12 (by decide) (by decide)

private theorem weak_step_14 : WeakGoldbachUpTo (558343 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 518509)
    goldbach_up_to_4000 (by decide) LadderData.l_14 weak_step_13 (by decide) (by decide)

private theorem weak_step_15 : WeakGoldbachUpTo (598159 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 558343)
    goldbach_up_to_4000 (by decide) LadderData.l_15 weak_step_14 (by decide) (by decide)

private theorem weak_step_16 : WeakGoldbachUpTo (638023 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 598159)
    goldbach_up_to_4000 (by decide) LadderData.l_16 weak_step_15 (by decide) (by decide)

private theorem weak_step_17 : WeakGoldbachUpTo (677927 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 638023)
    goldbach_up_to_4000 (by decide) LadderData.l_17 weak_step_16 (by decide) (by decide)

private theorem weak_step_18 : WeakGoldbachUpTo (717817 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 677927)
    goldbach_up_to_4000 (by decide) LadderData.l_18 weak_step_17 (by decide) (by decide)

private theorem weak_step_19 : WeakGoldbachUpTo (757661 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 717817)
    goldbach_up_to_4000 (by decide) LadderData.l_19 weak_step_18 (by decide) (by decide)

private theorem weak_step_20 : WeakGoldbachUpTo (797509 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 757661)
    goldbach_up_to_4000 (by decide) LadderData.l_20 weak_step_19 (by decide) (by decide)

private theorem weak_step_21 : WeakGoldbachUpTo (837379 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 797509)
    goldbach_up_to_4000 (by decide) LadderData.l_21 weak_step_20 (by decide) (by decide)

private theorem weak_step_22 : WeakGoldbachUpTo (877267 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 837379)
    goldbach_up_to_4000 (by decide) LadderData.l_22 weak_step_21 (by decide) (by decide)

private theorem weak_step_23 : WeakGoldbachUpTo (917093 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 877267)
    goldbach_up_to_4000 (by decide) LadderData.l_23 weak_step_22 (by decide) (by decide)

private theorem weak_step_24 : WeakGoldbachUpTo (956999 + 4000) :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 917093)
    goldbach_up_to_4000 (by decide) LadderData.l_24 weak_step_23 (by decide) (by decide)

/-- Every odd integer `7 ≤ n ≤ 1,000,899` is a sum of three primes (kernel-certified). -/
theorem weak_goldbach_up_to_1000899 : WeakGoldbachUpTo 1000899 :=
  weakGoldbachUpTo_of_ladder (M := 4000) (gap := 3996) (prev := 956999)
    goldbach_up_to_4000 (by decide) LadderData.l_25 weak_step_24 (by decide) (by decide)

/-- Every odd integer `7 ≤ n ≤ 1,000,000` is a sum of three primes (499,997 odd integers certified). -/
theorem weak_goldbach_up_to_1000000 : WeakGoldbachUpTo 1000000 :=
  weakGoldbachUpTo_mono weak_goldbach_up_to_1000899 (by decide)

/-- Every even integer `8 ≤ n ≤ 1,000,000` is a sum of four primes (kernel-certified). -/
theorem four_primes_up_to_1000000 :
    ∀ n, 8 ≤ n → n ≤ 1000000 → IsEven n → IsFourPrimes n :=
  fun n hn8 hnle heven =>
    weakUpTo_implies_fourPrimesUpTo weak_goldbach_up_to_1000000 n hn8 (by omega) heven

/-- Every integer `6 ≤ n ≤ 4002` (both even and odd) is a sum of three primes. -/
theorem all_ge_6_up_to_4002_weak_goldbach :
    ∀ n, 6 ≤ n → n ≤ 4002 → IsWeakGoldbach n :=
  strongUpTo_implies_all_ge_six_weakUpTo goldbach_up_to_4000

end Goldbach
