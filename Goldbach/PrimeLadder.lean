import Goldbach.PrimeTheory

/-!
# Prime Ladder Reduction & Four-Prime Goldbach Theorems

Formalizes the classic **Prime Ladder (Mesh) Reduction** used in computational and
analytic proofs of Ternary (Weak) Goldbach: given a finite Strong Goldbach base
`GoldbachUpTo M` and an increasing ladder of odd primes with consecutive gaps `≤ M - 4`,
every odd integer up to `last_prime + M` is a sum of three primes.

Also proves:
- Strong Goldbach implies *every* integer `n ≥ 6` (even or odd) is a sum of three primes.
- Weak Goldbach implies every even integer `n ≥ 8` is a sum of four primes (`IsFourPrimes`).
-/

namespace Goldbach

/-- A natural number `n` is a sum of four primes. -/
def IsFourPrimes (n : Nat) : Prop :=
  ∃ p₁ p₂ p₃ p₄, IsPrime p₁ ∧ IsPrime p₂ ∧ IsPrime p₃ ∧ IsPrime p₄ ∧
    p₁ + p₂ + p₃ + p₄ = n

/-- Strong Goldbach implies every integer `n ≥ 6` (both even and odd) is a sum of three primes. -/
theorem strong_implies_all_ge_six_weak :
    StrongGoldbachConjecture → ∀ n, 6 ≤ n → IsWeakGoldbach n := by
  intro hStrong n hn
  by_cases hmod : n % 2 = 0
  · have heven : IsEven (n - 2) := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    rcases hStrong (n - 2) (by omega) heven with ⟨p, q, hp, hq, hpq⟩
    exact ⟨2, p, q, isPrime_two, hp, hq, by omega⟩
  · have heven : IsEven (n - 3) := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    rcases hStrong (n - 3) (by omega) heven with ⟨p, q, hp, hq, hpq⟩
    exact ⟨3, p, q, isPrime_three, hp, hq, by omega⟩

/-- Bounded version: `GoldbachUpTo N` implies every integer `6 ≤ n ≤ N + 2` is a sum of three primes. -/
theorem strongUpTo_implies_all_ge_six_weakUpTo {N : Nat} (h : GoldbachUpTo N) :
    ∀ n, 6 ≤ n → n ≤ N + 2 → IsWeakGoldbach n := by
  intro n hn hle
  by_cases hmod : n % 2 = 0
  · have heven : IsEven (n - 2) := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    rcases h (n - 2) (by omega) (by omega) heven with ⟨p, q, hp, hq, hpq⟩
    exact ⟨2, p, q, isPrime_two, hp, hq, by omega⟩
  · have heven : IsEven (n - 3) := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    rcases h (n - 3) (by omega) (by omega) heven with ⟨p, q, hp, hq, hpq⟩
    exact ⟨3, p, q, isPrime_three, hp, hq, by omega⟩

/-- Weak Goldbach implies every even integer `n ≥ 8` is a sum of four primes. -/
theorem weak_implies_four_primes :
    WeakGoldbachConjecture → ∀ n, 8 ≤ n → IsEven n → IsFourPrimes n := by
  intro hWeak n hn heven
  have hnmod : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp heven
  by_cases h8 : n = 8
  · exact ⟨2, 2, 2, 2, isPrime_two, isPrime_two, isPrime_two, isPrime_two, by omega⟩
  · have hodd : IsOdd (n - 3) := by
      unfold IsOdd
      omega
    rcases hWeak (n - 3) (by omega) hodd with ⟨p, q, r, hp, hq, hr, hpqr⟩
    exact ⟨3, p, q, r, isPrime_three, hp, hq, hr, by omega⟩

/-- Bounded version: `WeakGoldbachUpTo N` implies every even `8 ≤ n ≤ N + 3` is a sum of four primes. -/
theorem weakUpTo_implies_fourPrimesUpTo {N : Nat} (hWeak : WeakGoldbachUpTo N) :
    ∀ n, 8 ≤ n → n ≤ N + 3 → IsEven n → IsFourPrimes n := by
  intro n hn hle heven
  have hnmod : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp heven
  by_cases h8 : n = 8
  · exact ⟨2, 2, 2, 2, isPrime_two, isPrime_two, isPrime_two, isPrime_two, by omega⟩
  · have hodd : IsOdd (n - 3) := by
      unfold IsOdd
      omega
    rcases hWeak (n - 3) (by omega) (by omega) hodd with ⟨p, q, r, hp, hq, hr, hpqr⟩
    exact ⟨3, p, q, r, isPrime_three, hp, hq, hr, by omega⟩

/-- Monotonicity of bounded Weak Goldbach bounds. -/
theorem weakGoldbachUpTo_mono {M N : Nat} (h : WeakGoldbachUpTo N) (hMN : M ≤ N) :
    WeakGoldbachUpTo M := by
  intro n hn7 hnM hodd
  exact h n hn7 (by omega) hodd

/--
Verify an increasing ladder of odd primes `ps` starting from `prev`, where every
consecutive jump is at most `gap` and every rung is certified prime by `isPrimeWheel`.
-/
def verifyPrimeLadder (gap : Nat) (prev : Nat) : List Nat → Bool
  | [] => true
  | p :: rest =>
    if prev ≤ p then
      if p ≤ prev + gap then
        if p % 2 = 1 then
          if isPrimeWheel p = true then
            verifyPrimeLadder gap p rest
          else false
        else false
      else false
    else false

/-- The final prime reached by a ladder starting at `prev`. -/
def ladderEnd (prev : Nat) : List Nat → Nat
  | [] => prev
  | p :: rest => ladderEnd p rest

/--
Soundness of the Prime Ladder Reduction:
if Strong Goldbach holds up to `M`, `gap + 4 ≤ M`, Weak Goldbach already holds up to
`prev + M`, and `verifyPrimeLadder gap prev ps = true`, then Weak Goldbach holds all
the way up to `ladderEnd prev ps + M`.
-/
theorem verifyPrimeLadder_sound {M gap : Nat}
    (hBase : GoldbachUpTo M)
    (hgap : gap + 4 ≤ M)
    (prev : Nat) (ps : List Nat)
    (hprev : WeakGoldbachUpTo (prev + M))
    (hcheck : verifyPrimeLadder gap prev ps = true) :
    WeakGoldbachUpTo (ladderEnd prev ps + M) := by
  induction ps generalizing prev with
  | nil =>
    exact hprev
  | cons p rest ih =>
    simp only [verifyPrimeLadder] at hcheck
    by_cases hge : prev ≤ p
    · rw [if_pos hge] at hcheck
      by_cases hle : p ≤ prev + gap
      · rw [if_pos hle] at hcheck
        by_cases hodd : p % 2 = 1
        · rw [if_pos hodd] at hcheck
          by_cases hprime : isPrimeWheel p = true
          · rw [if_pos hprime] at hcheck
            have hp : IsPrime p := isPrime_of_isPrimeWheel hprime
            have hnext : WeakGoldbachUpTo (p + M) := by
              intro n hn7 hnle hnodd
              by_cases hcov : n ≤ prev + M
              · exact hprev n hn7 hcov hnodd
              · unfold IsOdd at hnodd
                have heven : IsEven (n - p) :=
                  Nat.dvd_iff_mod_eq_zero.mpr (by omega)
                rcases hBase (n - p) (by omega) (by omega) heven with ⟨q, r, hq, hr, hqr⟩
                exact ⟨p, q, r, hp, hq, hr, by omega⟩
            exact ih p hnext hcheck
          · rw [if_neg hprime] at hcheck
            exact Bool.noConfusion hcheck
        · rw [if_neg hodd] at hcheck
          exact Bool.noConfusion hcheck
      · rw [if_neg hle] at hcheck
        exact Bool.noConfusion hcheck
    · rw [if_neg hge] at hcheck
      exact Bool.noConfusion hcheck

/-- Convenience wrapper for chaining prime ladder chunks up to a named target bound. -/
theorem weakGoldbachUpTo_of_ladder {M gap prev target : Nat}
    (hBase : GoldbachUpTo M)
    (hgap : gap + 4 ≤ M)
    (ps : List Nat)
    (hprev : WeakGoldbachUpTo (prev + M))
    (hend : target ≤ ladderEnd prev ps + M)
    (hcheck : verifyPrimeLadder gap prev ps = true) :
    WeakGoldbachUpTo target :=
  weakGoldbachUpTo_mono (verifyPrimeLadder_sound hBase hgap prev ps hprev hcheck) hend

end Goldbach
