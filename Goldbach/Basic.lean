/-!
# Core Definitions for the Goldbach Conjecture

Pure, dependency-free Lean 4 formalization of primality, parity,
the Strong (Binary) Goldbach Conjecture, the Weak (Ternary) Goldbach Conjecture,
and bounded interval verification predicates.
-/

namespace Goldbach

/-- Standard textbook definition of a prime natural number. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Evenness as divisibility by `2`. -/
def IsEven (n : Nat) : Prop :=
  2 ∣ n

/-- Oddness as remainder `1` modulo `2`. -/
def IsOdd (n : Nat) : Prop :=
  n % 2 = 1

/-- A natural number `n` satisfies the binary Goldbach property if it is the sum of two primes. -/
def IsGoldbach (n : Nat) : Prop :=
  ∃ p q, IsPrime p ∧ IsPrime q ∧ p + q = n

/-- A natural number `n` satisfies the ternary Goldbach property if it is the sum of three primes. -/
def IsWeakGoldbach (n : Nat) : Prop :=
  ∃ p q r, IsPrime p ∧ IsPrime q ∧ IsPrime r ∧ p + q + r = n

/-- The Strong (Binary) Goldbach Conjecture: every even integer `n ≥ 4` is the sum of two primes. -/
def StrongGoldbachConjecture : Prop :=
  ∀ n, 4 ≤ n → IsEven n → IsGoldbach n

/-- The Weak (Ternary) Goldbach Conjecture: every odd integer `n ≥ 7` is the sum of three primes. -/
def WeakGoldbachConjecture : Prop :=
  ∀ n, 7 ≤ n → IsOdd n → IsWeakGoldbach n

/-- Every even integer in the closed interval `[a, b]` is a sum of two primes. -/
def GoldbachRange (a b : Nat) : Prop :=
  ∀ n, a ≤ n → n ≤ b → IsEven n → IsGoldbach n

/-- Strong Goldbach verified for all even integers up to `N`. -/
def GoldbachUpTo (N : Nat) : Prop :=
  GoldbachRange 4 N

/-- Weak Goldbach verified for all odd integers up to `N`. -/
def WeakGoldbachUpTo (N : Nat) : Prop :=
  ∀ n, 7 ≤ n → n ≤ N → IsOdd n → IsWeakGoldbach n

theorem isEven_iff_mod_two (n : Nat) : IsEven n ↔ n % 2 = 0 :=
  Nat.dvd_iff_mod_eq_zero

theorem not_isPrime_zero : ¬ IsPrime 0 := by
  intro h
  have := h.1
  omega

theorem not_isPrime_one : ¬ IsPrime 1 := by
  intro h
  have := h.1
  omega

theorem isPrime_two : IsPrime 2 := by
  refine ⟨by omega, ?_⟩
  intro d hd
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hk⟩
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_mul] at hk
    omega
  by_cases h1 : d = 1
  · exact Or.inl h1
  · exact Or.inr (by omega)

theorem isPrime_three : IsPrime 3 := by
  refine ⟨by omega, ?_⟩
  intro d hd
  have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hk⟩
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_mul] at hk
    omega
  have hd2 : d ≠ 2 := by
    intro h2
    rw [h2] at hk
    omega
  by_cases h1 : d = 1
  · exact Or.inl h1
  · exact Or.inr (by omega)

theorem isPrime_five : IsPrime 5 := by
  refine ⟨by omega, ?_⟩
  intro d hd
  have hle : d ≤ 5 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hk⟩
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_mul] at hk
    omega
  have hd2 : d ≠ 2 := by
    intro h2
    rw [h2] at hk
    omega
  have hd3 : d ≠ 3 := by
    intro h3
    rw [h3] at hk
    omega
  have hd4 : d ≠ 4 := by
    intro h4
    rw [h4] at hk
    omega
  by_cases h1 : d = 1
  · exact Or.inl h1
  · exact Or.inr (by omega)

/-- The only even prime is `2`. -/
theorem eq_two_of_isPrime_of_isEven {p : Nat} (hp : IsPrime p) (heven : IsEven p) : p = 2 := by
  rcases hp.2 2 heven with h | h
  · omega
  · exact h.symm

/-- Every prime strictly greater than `2` is odd. -/
theorem isOdd_of_isPrime_of_gt_two {p : Nat} (hp : IsPrime p) (hgt : 2 < p) : IsOdd p := by
  unfold IsOdd
  by_cases hmod : p % 2 = 0
  · have heven : IsEven p := Nat.dvd_iff_mod_eq_zero.mpr hmod
    have h2 : p = 2 := eq_two_of_isPrime_of_isEven hp heven
    omega
  · omega

/-- No even integer strictly greater than `2` is prime. -/
theorem not_isPrime_of_isEven_of_gt_two {n : Nat} (heven : IsEven n) (hgt : 2 < n) :
    ¬ IsPrime n := by
  intro hp
  have h2 : n = 2 := eq_two_of_isPrime_of_isEven hp heven
  omega

end Goldbach
