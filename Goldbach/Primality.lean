import Goldbach.Basic

/-!
# Formally Verified Primality Checker

Proves the square-root divisor criterion and implements a structurally recursive,
kernel-fast odd trial-division primality checker `isPrimeCheck` together with
complete proofs of both soundness and completeness (`isPrimeCheck_iff`).
-/

namespace Goldbach

/-- Any nontrivial divisor of `n ≥ 2` yields a divisor `m` with `2 ≤ m` and `m * m ≤ n`. -/
theorem exists_dvd_sq_le_of_proper_dvd {n d : Nat} (hn : 2 ≤ n)
    (hdvd : d ∣ n) (hd1 : d ≠ 1) (hdn : d ≠ n) :
    ∃ m, 2 ≤ m ∧ m * m ≤ n ∧ m ∣ n := by
  rcases hdvd with ⟨k, hk⟩
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_mul] at hk
    omega
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero] at hk
    omega
  have hk1 : k ≠ 1 := by
    intro h1
    rw [h1, Nat.mul_one] at hk
    exact hdn hk.symm
  have hd2 : 2 ≤ d := by omega
  have hk2 : 2 ≤ k := by omega
  rcases Nat.le_total d k with hdk | hkd
  · refine ⟨d, hd2, ?_, ⟨k, hk⟩⟩
    rw [hk]
    exact Nat.mul_le_mul (Nat.le_refl d) hdk
  · refine ⟨k, hk2, ?_, ⟨d, ?_⟩⟩
    · rw [hk]
      exact Nat.mul_le_mul hkd (Nat.le_refl k)
    · rw [Nat.mul_comm]
      exact hk

/-- Every composite number `n ≥ 2` has a divisor `m` with `2 ≤ m` and `m * m ≤ n`. -/
theorem exists_dvd_sq_le_of_not_isPrime {n : Nat} (hn : 2 ≤ n) (hnp : ¬ IsPrime n) :
    ∃ m, 2 ≤ m ∧ m * m ≤ n ∧ m ∣ n := by
  by_cases hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
  · rcases hex with ⟨d, hdvd, hd1, hdn⟩
    exact exists_dvd_sq_le_of_proper_dvd hn hdvd hd1 hdn
  · exfalso
    apply hnp
    refine ⟨hn, ?_⟩
    intro d hdvd
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases h2 : d = n
      · exact Or.inr h2
      · exfalso
        exact hex ⟨d, hdvd, h1, h2⟩

/-- A prime `n` has no divisor `d` satisfying `2 ≤ d` and `d * d ≤ n`. -/
theorem not_dvd_of_isPrime_of_sq_le {n d : Nat} (hp : IsPrime n)
    (hd : 2 ≤ d) (hsq : d * d ≤ n) : ¬ (d ∣ n) := by
  intro hdvd
  rcases hp.2 d hdvd with h1 | hn
  · omega
  · have hmul : 2 * d ≤ d * d := Nat.mul_le_mul hd (Nat.le_refl d)
    omega

/-- Every divisor of an odd number is odd. -/
theorem odd_dvd_of_odd {n d : Nat} (hn : n % 2 = 1) (hdvd : d ∣ n) : d % 2 = 1 := by
  by_cases hmod : d % 2 = 0
  · have h2d : 2 ∣ d := Nat.dvd_iff_mod_eq_zero.mpr hmod
    have h2n : 2 ∣ n := Nat.dvd_trans h2d hdvd
    have hn0 : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2n
    omega
  · omega

/--
Structurally recursive odd trial division starting at `d` with step `2`.
Because recursion is structural on `fuel` (never `WellFounded.fix`), Lean's
kernel evaluates this directly using fast GMP arithmetic.
-/
def noDivisorOdd (n d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if n < d * d then true
    else if n % d = 0 then false
    else noDivisorOdd n (d + 2) fuel

/-- Computable primality test backed by `noDivisorOdd`. -/
def isPrimeCheck (n : Nat) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else noDivisorOdd n 3 n

theorem noDivisorOdd_sound (n d fuel : Nat)
    (hd_odd : d % 2 = 1)
    (hfuel : n < (d + 2 * fuel) * (d + 2 * fuel))
    (hcheck : noDivisorOdd n d fuel = true) :
    ∀ k, d ≤ k → k * k ≤ n → k % 2 = 1 → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    intro k hdk hksq _hkodd _hdvd
    simp only [Nat.mul_zero, Nat.add_zero] at hfuel
    have hdd : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    omega
  | succ fuel ih =>
    intro k hdk hksq hkodd hdvd
    simp only [noDivisorOdd] at hcheck
    by_cases hlt : n < d * d
    · have hdd : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · rw [if_neg hlt] at hcheck
      by_cases hmod : n % d = 0
      · rw [if_pos hmod] at hcheck
        exact Bool.noConfusion hcheck
      · rw [if_neg hmod] at hcheck
        by_cases hkeq : k = d
        · rw [hkeq] at hdvd
          exact hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd)
        · have hkd2 : d + 2 ≤ k := by omega
          have hfuel' : n < (d + 2 + 2 * fuel) * (d + 2 + 2 * fuel) := by
            have heq : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
            rw [heq]
            exact hfuel
          exact ih (d + 2) (by omega) hfuel' hcheck k hkd2 hksq hkodd hdvd

theorem noDivisorOdd_complete (n d fuel : Nat)
    (hno : ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n)) :
    noDivisorOdd n d fuel = true := by
  induction fuel generalizing d with
  | zero =>
    rfl
  | succ fuel ih =>
    simp only [noDivisorOdd]
    by_cases hlt : n < d * d
    · exact if_pos hlt
    · rw [if_neg hlt]
      have hd_not_dvd : ¬ (d ∣ n) := hno d (Nat.le_refl d) (by omega)
      have hmod : n % d ≠ 0 := by
        intro h0
        exact hd_not_dvd (Nat.dvd_iff_mod_eq_zero.mpr h0)
      rw [if_neg hmod]
      exact ih (d + 2) (fun k hk1 hk2 => hno k (by omega) hk2)

/-- Soundness of `isPrimeCheck`: if it returns `true`, then `n` is mathematically prime. -/
theorem isPrime_of_isPrimeCheck {n : Nat} (h : isPrimeCheck n = true) : IsPrime n := by
  unfold isPrimeCheck at h
  by_cases hlt2 : n < 2
  · rw [if_pos hlt2] at h
    exact Bool.noConfusion h
  · rw [if_neg hlt2] at h
    by_cases h2 : n = 2
    · subst h2
      exact isPrime_two
    · rw [if_neg h2] at h
      by_cases heven : n % 2 = 0
      · rw [if_pos heven] at h
        exact Bool.noConfusion h
      · rw [if_neg heven] at h
        have hn2 : 2 ≤ n := by omega
        have hn_odd : n % 2 = 1 := by omega
        have hfuel : n < (3 + 2 * n) * (3 + 2 * n) := by
          have h1 : n + 1 ≤ 3 + 2 * n := by omega
          have h2' : 1 ≤ 3 + 2 * n := by omega
          have hmul : (n + 1) * 1 ≤ (3 + 2 * n) * (3 + 2 * n) := Nat.mul_le_mul h1 h2'
          rw [Nat.mul_one] at hmul
          omega
        refine ⟨hn2, ?_⟩
        intro d hdvd
        by_cases hd1 : d = 1
        · exact Or.inl hd1
        · by_cases hdn : d = n
          · exact Or.inr hdn
          · exfalso
            rcases exists_dvd_sq_le_of_proper_dvd hn2 hdvd hd1 hdn with ⟨m, hm2, hmsq, hmdvd⟩
            have hm_odd : m % 2 = 1 := odd_dvd_of_odd hn_odd hmdvd
            have hm3 : 3 ≤ m := by omega
            exact noDivisorOdd_sound n 3 n (by omega) hfuel h m hm3 hmsq hm_odd hmdvd

/-- Completeness of `isPrimeCheck`: every prime returns `true`. -/
theorem isPrimeCheck_of_isPrime {n : Nat} (hp : IsPrime n) : isPrimeCheck n = true := by
  unfold isPrimeCheck
  have hlt2 : ¬ (n < 2) := by
    have := hp.1
    omega
  rw [if_neg hlt2]
  by_cases h2 : n = 2
  · exact if_pos h2
  · rw [if_neg h2]
    have hgt2 : 2 < n := by
      have := hp.1
      omega
    have hodd : n % 2 = 1 := isOdd_of_isPrime_of_gt_two hp hgt2
    have heven : ¬ (n % 2 = 0) := by omega
    rw [if_neg heven]
    exact noDivisorOdd_complete n 3 n
      (fun k hk1 hk2 => not_dvd_of_isPrime_of_sq_le hp (by omega) hk2)

/-- Full equivalence between `isPrimeCheck` and `IsPrime`. -/
theorem isPrimeCheck_iff (n : Nat) : isPrimeCheck n = true ↔ IsPrime n :=
  ⟨isPrime_of_isPrimeCheck, isPrimeCheck_of_isPrime⟩

/-- Decidability instance allowing `by decide` on `IsPrime n`. -/
instance instDecidableIsPrime (n : Nat) : Decidable (IsPrime n) :=
  if h : isPrimeCheck n = true then
    isTrue (isPrime_of_isPrimeCheck h)
  else
    isFalse (fun hp => h (isPrimeCheck_of_isPrime hp))

end Goldbach
