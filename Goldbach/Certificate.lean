import Goldbach.Theorems

/-!
# Certified Goldbach Witness Checker & Minimal-Prime Search Engine

Provides two formally verified mechanisms for proving bounded Goldbach intervals:
1. `verifyWitnesses`: verifies externally supplied witness lists (`List Nat`) inside Lean's kernel.
2. `findGoldbachPrime` / `verifyRangeSearch`: autonomously finds the *minimal* Goldbach prime `p(n)`
   with both soundness (`findGoldbachPrime_sound`) and exact minimality (`findGoldbachPrime_minimal`).
-/

namespace Goldbach

/-- Check whether `p` is a valid Goldbach prime witness for `n` (`p ≤ n`, `p` and `n - p` prime). -/
def checkWitness (n p : Nat) : Bool :=
  if p ≤ n then
    if isPrimeCheck p = true then isPrimeCheck (n - p) else false
  else false

theorem checkWitness_sound {n p : Nat} (h : checkWitness n p = true) : IsGoldbach n := by
  unfold checkWitness at h
  by_cases hle : p ≤ n
  · rw [if_pos hle] at h
    by_cases hp : isPrimeCheck p = true
    · rw [if_pos hp] at h
      exact isGoldbach_of_witness hle (isPrime_of_isPrimeCheck hp) (isPrime_of_isPrimeCheck h)
    · rw [if_neg hp] at h
      exact Bool.noConfusion h
  · rw [if_neg hle] at h
    exact Bool.noConfusion h

theorem checkWitness_complete {n p : Nat} (hle : p ≤ n)
    (hp : IsPrime p) (hq : IsPrime (n - p)) : checkWitness n p = true := by
  unfold checkWitness
  rw [if_pos hle]
  have hpc : isPrimeCheck p = true := isPrimeCheck_of_isPrime hp
  rw [if_pos hpc]
  exact isPrimeCheck_of_isPrime hq

/-- Verify a list of witnesses for consecutive even integers `start, start + 2, ...`. -/
def verifyWitnesses (start : Nat) : List Nat → Bool
  | [] => true
  | p :: rest =>
    if checkWitness start p = true then
      verifyWitnesses (start + 2) rest
    else false

theorem verifyWitnesses_sound (start : Nat) (ws : List Nat)
    (hstart : start % 2 = 0)
    (hcheck : verifyWitnesses start ws = true) :
    ∀ n, start ≤ n → n < start + 2 * ws.length → IsEven n → IsGoldbach n := by
  induction ws generalizing start with
  | nil =>
    intro n hlo hhi _
    simp only [List.length_nil] at hhi
    omega
  | cons p rest ih =>
    intro n hlo hhi heven
    simp only [verifyWitnesses] at hcheck
    by_cases hw : checkWitness start p = true
    · rw [if_pos hw] at hcheck
      by_cases hns : n = start
      · subst hns
        exact checkWitness_sound hw
      · have hnmod : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp heven
        have hlo' : start + 2 ≤ n := by omega
        simp only [List.length_cons] at hhi
        have hhi' : n < (start + 2) + 2 * rest.length := by omega
        exact ih (start + 2) (by omega) hcheck n hlo' hhi' heven
    · rw [if_neg hw] at hcheck
      exact Bool.noConfusion hcheck

/-- Convert a kernel-verified `verifyWitnesses` check into a `GoldbachRange a b` proof. -/
theorem goldbachRange_of_verifyWitnesses {a b : Nat} (ws : List Nat)
    (ha : a % 2 = 0)
    (hlen : b < a + 2 * ws.length)
    (hcheck : verifyWitnesses a ws = true) :
    GoldbachRange a b := by
  intro n hlo hhi heven
  exact verifyWitnesses_sound a ws ha hcheck n hlo (by omega) heven

/-- Structurally recursive search for the smallest odd Goldbach prime `p ≤ n / 2`. -/
def findOddWitness (n p : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    if n < 2 * p then none
    else if checkWitness n p = true then some p
    else findOddWitness n (p + 2) fuel

/-- Find the minimal prime `p` such that `n - p` is also prime (returns `none` if none exists). -/
def findGoldbachPrime (n : Nat) : Option Nat :=
  if checkWitness n 2 = true then some 2
  else findOddWitness n 3 n

theorem findOddWitness_sound (n p fuel q : Nat)
    (h : findOddWitness n p fuel = some q) : IsGoldbach n := by
  induction fuel generalizing p with
  | zero =>
    simp only [findOddWitness] at h
    exact Option.noConfusion h
  | succ fuel ih =>
    simp only [findOddWitness] at h
    by_cases hlt : n < 2 * p
    · rw [if_pos hlt] at h
      exact Option.noConfusion h
    · rw [if_neg hlt] at h
      by_cases hw : checkWitness n p = true
      · exact checkWitness_sound hw
      · rw [if_neg hw] at h
        exact ih (p + 2) h

theorem findOddWitness_minimal (n p fuel q : Nat)
    (hp_odd : p % 2 = 1)
    (h : findOddWitness n p fuel = some q) :
    ∀ r, p ≤ r → r < q → r % 2 = 1 → ¬ (IsPrime r ∧ IsPrime (n - r)) := by
  induction fuel generalizing p with
  | zero =>
    simp only [findOddWitness] at h
    exact Option.noConfusion h
  | succ fuel ih =>
    simp only [findOddWitness] at h
    by_cases hlt : n < 2 * p
    · rw [if_pos hlt] at h
      exact Option.noConfusion h
    · rw [if_neg hlt] at h
      by_cases hw : checkWitness n p = true
      · rw [if_pos hw] at h
        injection h with hqp
        intro r hpr hrq _ _
        omega
      · rw [if_neg hw] at h
        intro r hpr hrq hrodd hpair
        by_cases hrp : r = p
        · rw [hrp] at hpair
          have hle : p ≤ n := by omega
          exact hw (checkWitness_complete hle hpair.1 hpair.2)
        · have hpr2 : p + 2 ≤ r := by omega
          exact ih (p + 2) (by omega) h r hpr2 hrq hrodd hpair

/-- Soundness of `findGoldbachPrime`: returning `some q` certifies `IsGoldbach n`. -/
theorem findGoldbachPrime_sound {n q : Nat} (h : findGoldbachPrime n = some q) :
    IsGoldbach n := by
  unfold findGoldbachPrime at h
  by_cases h2 : checkWitness n 2 = true
  · exact checkWitness_sound h2
  · rw [if_neg h2] at h
    exact findOddWitness_sound n 3 n q h

/-- Exact minimality of `findGoldbachPrime`: no smaller prime `r < q` yields a Goldbach pair. -/
theorem findGoldbachPrime_minimal {n q : Nat} (h : findGoldbachPrime n = some q) :
    ∀ r, r < q → ¬ (IsPrime r ∧ IsPrime (n - r)) := by
  unfold findGoldbachPrime at h
  by_cases h2 : checkWitness n 2 = true
  · rw [if_pos h2] at h
    injection h with hq
    intro r hr hpair
    have := hpair.1.1
    omega
  · rw [if_neg h2] at h
    intro r hr hpair
    have hr2 : 2 ≤ r := hpair.1.1
    by_cases hreq2 : r = 2
    · subst hreq2
      have hle : 2 ≤ n := by
        have := hpair.2.1
        omega
      exact h2 (checkWitness_complete hle hpair.1 hpair.2)
    · have hr_gt2 : 2 < r := by omega
      have hr_odd : r % 2 = 1 := isOdd_of_isPrime_of_gt_two hpair.1 hr_gt2
      have hr3 : 3 ≤ r := by omega
      exact findOddWitness_minimal n 3 n q (by omega) h r hr3 hr hr_odd hpair

/-- Boolean wrapper around `findGoldbachPrime`. -/
def checkGoldbachSingle (n : Nat) : Bool :=
  match findGoldbachPrime n with
  | some _ => true
  | none => false

private theorem isGoldbach_of_find_eq {n : Nat} :
    ∀ (res : Option Nat), findGoldbachPrime n = res →
      (match res with | some _ => true | none => false) = true → IsGoldbach n
  | none, _, h => Bool.noConfusion h
  | some _, hfind, _ => findGoldbachPrime_sound hfind

theorem checkGoldbachSingle_sound {n : Nat} (h : checkGoldbachSingle n = true) :
    IsGoldbach n :=
  isGoldbach_of_find_eq (findGoldbachPrime n) rfl h

/-- Autonomously verify `count` consecutive even integers starting at `start`. -/
def verifyRangeSearch (start : Nat) : Nat → Bool
  | 0 => true
  | count + 1 =>
    if checkGoldbachSingle start = true then
      verifyRangeSearch (start + 2) count
    else false

theorem verifyRangeSearch_sound (start count : Nat)
    (hstart : start % 2 = 0)
    (hcheck : verifyRangeSearch start count = true) :
    ∀ n, start ≤ n → n < start + 2 * count → IsEven n → IsGoldbach n := by
  induction count generalizing start with
  | zero =>
    intro n hlo hhi _
    omega
  | succ count ih =>
    intro n hlo hhi heven
    simp only [verifyRangeSearch] at hcheck
    by_cases hs : checkGoldbachSingle start = true
    · rw [if_pos hs] at hcheck
      by_cases hns : n = start
      · subst hns
        exact checkGoldbachSingle_sound hs
      · have hnmod : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp heven
        exact ih (start + 2) (by omega) hcheck n (by omega) (by omega) heven
    · rw [if_neg hs] at hcheck
      exact Bool.noConfusion hcheck

/-- Convert a kernel-verified autonomous `verifyRangeSearch` check into `GoldbachRange a b`. -/
theorem goldbachRange_of_verifyRangeSearch {a b count : Nat}
    (ha : a % 2 = 0)
    (hlen : b < a + 2 * count)
    (hcheck : verifyRangeSearch a count = true) :
    GoldbachRange a b := by
  intro n hlo hhi heven
  exact verifyRangeSearch_sound a count ha hcheck n hlo (by omega) heven

end Goldbach
