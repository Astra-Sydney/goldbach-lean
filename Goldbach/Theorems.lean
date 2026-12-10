import Goldbach.Primality

/-!
# Structural Theorems on the Goldbach Conjecture

Proves foundational mathematical properties and reductions around the
Strong and Weak Goldbach Conjectures, plus interval-stitching theorems
that compose independently verified ranges into larger certified bounds.
-/

namespace Goldbach

/-- Any prime `p ≤ n` such that `n - p` is also prime witnesses `IsGoldbach n`. -/
theorem isGoldbach_of_witness {n p : Nat} (hle : p ≤ n)
    (hp : IsPrime p) (hq : IsPrime (n - p)) : IsGoldbach n :=
  ⟨p, n - p, hp, hq, by omega⟩

/-- Symmetry reduction: a Goldbach partition always has a prime summand `p ≤ n / 2`. -/
theorem isGoldbach_iff_exists_le_half (n : Nat) :
    IsGoldbach n ↔ ∃ p, p ≤ n / 2 ∧ IsPrime p ∧ IsPrime (n - p) := by
  constructor
  · intro ⟨p, q, hp, hq, hpq⟩
    rcases Nat.le_total p q with hle | hle
    · refine ⟨p, by omega, hp, ?_⟩
      have hsub : n - p = q := by omega
      rw [hsub]
      exact hq
    · refine ⟨q, by omega, hq, ?_⟩
      have hsub : n - q = p := by omega
      rw [hsub]
      exact hp
  · intro ⟨p, hle, hp, hq⟩
    exact ⟨p, n - p, hp, hq, by omega⟩

/-- `4 = 2 + 2` is the unique Goldbach decomposition of `4`. -/
theorem goldbach_four_unique {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (hpq : p + q = 4) : p = 2 ∧ q = 2 := by
  have hp1 := hp.1
  have hq1 := hq.1
  exact ⟨by omega, by omega⟩

/-- For every even integer `n ≥ 6`, both primes in any Goldbach partition of `n` are odd. -/
theorem goldbach_parts_odd {n p q : Nat} (hn : 6 ≤ n) (heven : IsEven n)
    (hp : IsPrime p) (hq : IsPrime q) (hpq : p + q = n) : IsOdd p ∧ IsOdd q := by
  have hnmod : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp heven
  have hp2 : 2 < p := by
    by_cases h : 2 < p
    · exact h
    · exfalso
      have hp_eq : p = 2 := by
        have := hp.1
        omega
      have hq_even : IsEven q := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have hq_gt : 2 < q := by omega
      exact not_isPrime_of_isEven_of_gt_two hq_even hq_gt hq
  have hq2 : 2 < q := by
    by_cases h : 2 < q
    · exact h
    · exfalso
      have hq_eq : q = 2 := by
        have := hq.1
        omega
      have hp_even : IsEven p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have hp_gt : 2 < p := by omega
      exact not_isPrime_of_isEven_of_gt_two hp_even hp_gt hp
  exact ⟨isOdd_of_isPrime_of_gt_two hp hp2, isOdd_of_isPrime_of_gt_two hq hq2⟩

/-- Every double of a prime satisfies `IsGoldbach`. -/
theorem isGoldbach_double_prime {p : Nat} (hp : IsPrime p) : IsGoldbach (2 * p) :=
  ⟨p, p, hp, hp, by omega⟩

/-- Any sum of two primes satisfies `IsGoldbach`. -/
theorem isGoldbach_sum_primes {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) :
    IsGoldbach (p + q) :=
  ⟨p, q, hp, hq, rfl⟩

/-- Equivalence between the even-integer and `2 * k` formulations of Strong Goldbach. -/
theorem strongGoldbach_iff_double :
    StrongGoldbachConjecture ↔ ∀ k, 2 ≤ k → IsGoldbach (2 * k) := by
  constructor
  · intro h k hk
    exact h (2 * k) (by omega) ⟨k, rfl⟩
  · intro h n hn heven
    rcases heven with ⟨k, hk⟩
    subst hk
    exact h k (by omega)

/-- Equivalence with the half-bounded witness formulation. -/
theorem strongGoldbach_iff_exists_le_half :
    StrongGoldbachConjecture ↔
      ∀ n, 4 ≤ n → IsEven n → ∃ p, p ≤ n / 2 ∧ IsPrime p ∧ IsPrime (n - p) := by
  constructor
  · intro h n hn heven
    exact (isGoldbach_iff_exists_le_half n).mp (h n hn heven)
  · intro h n hn heven
    exact (isGoldbach_iff_exists_le_half n).mpr (h n hn heven)

/-- The Strong Goldbach Conjecture implies the Weak (Ternary) Goldbach Conjecture. -/
theorem strong_implies_weak : StrongGoldbachConjecture → WeakGoldbachConjecture := by
  intro hStrong n hn hodd
  unfold IsOdd at hodd
  have heven : IsEven (n - 3) := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  rcases hStrong (n - 3) (by omega) heven with ⟨p, q, hp, hq, hpq⟩
  exact ⟨3, p, q, isPrime_three, hp, hq, by omega⟩

/-- Any bounded Strong Goldbach verification up to `N` implies Weak Goldbach up to `N + 3`. -/
theorem strongUpTo_implies_weakUpTo {N : Nat} (h : GoldbachUpTo N) :
    WeakGoldbachUpTo (N + 3) := by
  intro n hn hle hodd
  unfold IsOdd at hodd
  have heven : IsEven (n - 3) := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  rcases h (n - 3) (by omega) (by omega) heven with ⟨p, q, hp, hq, hpq⟩
  exact ⟨3, p, q, isPrime_three, hp, hq, by omega⟩

/-- Restriction (monotonicity) of a verified Goldbach range to any sub-interval. -/
theorem goldbachRange_mono {a b a' b' : Nat} (h : GoldbachRange a b)
    (ha : a ≤ a') (hb : b' ≤ b) : GoldbachRange a' b' := by
  intro n hlo hhi heven
  exact h n (by omega) (by omega) heven

/-- Stitching two overlapping or touching verified intervals `[a, b]` and `[b, c]`. -/
theorem goldbachRange_append {a b c : Nat}
    (h1 : GoldbachRange a b) (h2 : GoldbachRange b c) : GoldbachRange a c := by
  intro n hlo hhi heven
  by_cases hnb : n ≤ b
  · exact h1 n hlo hnb heven
  · exact h2 n (by omega) hhi heven

/--
Zero-overlap stitching for even-aligned chunks `[a, b]` and `[b + 2, c]` when `b` is even.
This allows distributed/PR-submitted chunk certificates to compose without redundancy.
-/
theorem goldbachRange_append_step2 {a b c : Nat} (hb : b % 2 = 0)
    (h1 : GoldbachRange a b) (h2 : GoldbachRange (b + 2) c) : GoldbachRange a c := by
  intro n hlo hhi heven
  have hnmod : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp heven
  by_cases hnb : n ≤ b
  · exact h1 n hlo hnb heven
  · exact h2 n (by omega) hhi heven

end Goldbach
