import Goldbach.Certificate

/-!
# Quantitative Goldbach Counting Function `r₂(n)` (Goldbach Comet)

Defines the unordered Goldbach pair enumerator `goldbachPairs n` and the
representation counting function `goldbachCount n = (goldbachPairs n).length`.
Proves soundness, completeness, and the exact characterization:
`0 < goldbachCount n ↔ IsGoldbach n`.
-/

namespace Goldbach

theorem checkWitness_spec {n p : Nat} (h : checkWitness n p = true) :
    p ≤ n ∧ IsPrime p ∧ IsPrime (n - p) := by
  unfold checkWitness at h
  by_cases hle : p ≤ n
  · rw [if_pos hle] at h
    by_cases hp : isPrimeCheck p = true
    · rw [if_pos hp] at h
      exact ⟨hle, isPrime_of_isPrimeCheck hp, isPrime_of_isPrimeCheck h⟩
    · rw [if_neg hp] at h
      exact Bool.noConfusion h
  · rw [if_neg hle] at h
    exact Bool.noConfusion h

/-- Structurally recursive enumerator of all unordered Goldbach pairs `(p, n - p)` with `p ≤ n / 2`. -/
def goldbachPairsAux (n p : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | fuel + 1 =>
    if n < 2 * p then []
    else if checkWitness n p = true then
      (p, n - p) :: goldbachPairsAux n (p + 1) fuel
    else
      goldbachPairsAux n (p + 1) fuel

/-- All unordered prime pairs `(p, q)` with `p ≤ q` and `p + q = n`. -/
def goldbachPairs (n : Nat) : List (Nat × Nat) :=
  goldbachPairsAux n 2 n

/-- Unordered Goldbach representation count `G(n)` (the Goldbach Comet function). -/
def goldbachCount (n : Nat) : Nat :=
  (goldbachPairs n).length

theorem goldbachPairsAux_sound (n p fuel : Nat) :
    ∀ a b, (a, b) ∈ goldbachPairsAux n p fuel →
      IsPrime a ∧ IsPrime b ∧ a + b = n ∧ a ≤ b := by
  induction fuel generalizing p with
  | zero =>
    intro a b hmem
    simp only [goldbachPairsAux] at hmem
    simp at hmem
  | succ fuel ih =>
    intro a b hmem
    simp only [goldbachPairsAux] at hmem
    by_cases hlt : n < 2 * p
    · rw [if_pos hlt] at hmem
      simp at hmem
    · rw [if_neg hlt] at hmem
      by_cases hw : checkWitness n p = true
      · rw [if_pos hw] at hmem
        rcases List.mem_cons.mp hmem with heq | htail
        · injection heq with ha hb
          rw [ha, hb]
          have hspec := checkWitness_spec hw
          exact ⟨hspec.2.1, hspec.2.2, by omega, by omega⟩
        · exact ih (p + 1) a b htail
      · rw [if_neg hw] at hmem
        exact ih (p + 1) a b hmem

/-- Every pair returned by `goldbachPairs n` is a valid unordered Goldbach decomposition. -/
theorem goldbachPairs_sound (n a b : Nat) (hmem : (a, b) ∈ goldbachPairs n) :
    IsPrime a ∧ IsPrime b ∧ a + b = n ∧ a ≤ b :=
  goldbachPairsAux_sound n 2 n a b hmem

theorem goldbachPairsAux_complete (n p fuel : Nat)
    (hfuel : n < 2 * (p + fuel)) :
    ∀ a, p ≤ a → a ≤ n / 2 → IsPrime a → IsPrime (n - a) →
      (a, n - a) ∈ goldbachPairsAux n p fuel := by
  induction fuel generalizing p with
  | zero =>
    intro a hpa ha _ _
    omega
  | succ fuel ih =>
    intro a hpa ha hprime_a hprime_b
    simp only [goldbachPairsAux]
    have hnotlt : ¬ (n < 2 * p) := by omega
    rw [if_neg hnotlt]
    by_cases hap : a = p
    · rw [hap] at hprime_a hprime_b
      have hw : checkWitness n p = true :=
        checkWitness_complete (by omega) hprime_a hprime_b
      rw [if_pos hw, hap]
      exact List.mem_cons.mpr (Or.inl rfl)
    · have hpa1 : p + 1 ≤ a := by omega
      have hfuel' : n < 2 * (p + 1 + fuel) := by omega
      have htail : (a, n - a) ∈ goldbachPairsAux n (p + 1) fuel :=
        ih (p + 1) hfuel' a hpa1 ha hprime_a hprime_b
      by_cases hw : checkWitness n p = true
      · rw [if_pos hw]
        exact List.mem_cons.mpr (Or.inr htail)
      · rw [if_neg hw]
        exact htail

/-- Every unordered Goldbach decomposition `(a, n - a)` with `a ≤ n / 2` appears in `goldbachPairs n`. -/
theorem goldbachPairs_complete (n a : Nat)
    (ha2 : 2 ≤ a) (ha : a ≤ n / 2) (hp : IsPrime a) (hq : IsPrime (n - a)) :
    (a, n - a) ∈ goldbachPairs n :=
  goldbachPairsAux_complete n 2 n (by omega) a ha2 ha hp hq

private theorem list_length_pos_of_mem {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    0 < xs.length := by
  cases xs with
  | nil => simp at h
  | cons _ _ =>
    simp only [List.length_cons]
    omega

private theorem list_exists_mem_of_length_pos {α : Type} {xs : List α} (h : 0 < xs.length) :
    ∃ x, x ∈ xs := by
  cases xs with
  | nil =>
    simp only [List.length_nil] at h
    omega
  | cons a _ =>
    exact ⟨a, List.mem_cons.mpr (Or.inl rfl)⟩

/-- Exact quantitative characterization: `n` is a Goldbach number iff `goldbachCount n > 0`. -/
theorem goldbachCount_pos_iff (n : Nat) : 0 < goldbachCount n ↔ IsGoldbach n := by
  constructor
  · intro hpos
    unfold goldbachCount at hpos
    rcases list_exists_mem_of_length_pos hpos with ⟨⟨a, b⟩, hmem⟩
    have h := goldbachPairs_sound n a b hmem
    exact ⟨a, b, h.1, h.2.1, h.2.2.1⟩
  · intro hg
    rcases (isGoldbach_iff_exists_le_half n).mp hg with ⟨a, ha, hp, hq⟩
    have hmem : (a, n - a) ∈ goldbachPairs n := goldbachPairs_complete n a hp.1 ha hp hq
    exact list_length_pos_of_mem hmem

/-- Reformulation of the Strong Goldbach Conjecture in terms of `goldbachCount`. -/
theorem strongGoldbach_iff_count_pos :
    StrongGoldbachConjecture ↔ ∀ n, 4 ≤ n → IsEven n → 0 < goldbachCount n := by
  constructor
  · intro h n hn heven
    exact (goldbachCount_pos_iff n).mpr (h n hn heven)
  · intro h n hn heven
    exact (goldbachCount_pos_iff n).mp (h n hn heven)

/-! ## Kernel-Certified Goldbach Comet Values `G(n)` -/

theorem goldbachCount_4 : goldbachCount 4 = 1 := by decide
theorem goldbachCount_6 : goldbachCount 6 = 1 := by decide
theorem goldbachCount_10 : goldbachCount 10 = 2 := by decide
theorem goldbachCount_20 : goldbachCount 20 = 2 := by decide
theorem goldbachCount_50 : goldbachCount 50 = 4 := by decide
theorem goldbachCount_100 : goldbachCount 100 = 6 := by decide
theorem goldbachCount_200 : goldbachCount 200 = 8 := by decide
theorem goldbachCount_500 : goldbachCount 500 = 13 := by decide
theorem goldbachCount_1000 : goldbachCount 1000 = 28 := by decide

end Goldbach
