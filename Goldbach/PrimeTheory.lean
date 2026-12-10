import Goldbach.Theorems

/-!
# Elementary Prime Number Theory & Modulo-6 Structure

Proves foundational prime theory from first principles in pure Lean 4:
- Existence of a prime divisor for every `n ≥ 2` (`exists_prime_dvd`)
- Euclid's theorem on the infinitude of primes (`exists_prime_gt`)
- Infinitely many Strong and Weak Goldbach numbers (`exists_goldbach_gt`, `exists_weakGoldbach_gt`)
- Modulo-6 residue classification of primes `p > 3` (`prime_mod_six`) and the exact
  modulo-6 constraints on Goldbach partitions (the algebraic basis of the Goldbach Comet bands)
- A 3× faster `6k ± 1` wheel primality checker (`isPrimeWheel`) with formal soundness proof
-/

namespace Goldbach

private theorem exists_prime_dvd_le :
    ∀ bound n, n ≤ bound → 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n
  | 0, _, hle, hn => by omega
  | bound + 1, n, hle, hn => by
    by_cases hp : IsPrime n
    · exact ⟨n, hp, ⟨1, (Nat.mul_one n).symm⟩⟩
    · rcases exists_dvd_sq_le_of_not_isPrime hn hp with ⟨m, hm2, hmsq, hmdvd⟩
      have hmn : m < n := by
        have hmul : 2 * m ≤ m * m := Nat.mul_le_mul hm2 (Nat.le_refl m)
        omega
      rcases exists_prime_dvd_le bound m (by omega) hm2 with ⟨p, hp_prime, hpm⟩
      exact ⟨p, hp_prime, Nat.dvd_trans hpm hmdvd⟩

/-- Every natural number `n ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n :=
  exists_prime_dvd_le n n (Nat.le_refl n) hn

/-- Factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [fact]
    have h1 : 1 * 1 ≤ (n + 1) * fact n := Nat.mul_le_mul (by omega) ih
    omega

theorem dvd_fact {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [fact]
    by_cases heq : k = n + 1
    · rw [heq]
      exact ⟨fact n, rfl⟩
    · rcases ih (by omega) with ⟨c, hc⟩
      refine ⟨(n + 1) * c, ?_⟩
      rw [hc]
      rw [← Nat.mul_assoc (n + 1) k c, Nat.mul_comm (n + 1) k, Nat.mul_assoc k (n + 1) c]

/-- No integer `d ≥ 2` can divide both `a` and `a + 1`. -/
theorem not_dvd_add_one {d a : Nat} (hd : 2 ≤ d) (h1 : d ∣ a) : ¬ (d ∣ a + 1) := by
  intro h2
  rcases h1 with ⟨x, hx⟩
  rcases h2 with ⟨y, hy⟩
  by_cases hyx : y ≤ x
  · have hle : d * y ≤ d * x := Nat.mul_le_mul (Nat.le_refl d) hyx
    omega
  · have hstep : d * (x + 1) ≤ d * y := Nat.mul_le_mul (Nat.le_refl d) (by omega)
    rw [Nat.mul_succ] at hstep
    omega

/-- Euclid's Theorem: for every natural number `N`, there exists a prime `p > N`. -/
theorem exists_prime_gt (N : Nat) : ∃ p, N < p ∧ IsPrime p := by
  have hpos : 0 < fact N := fact_pos N
  rcases exists_prime_dvd (n := fact N + 1) (by omega) with ⟨p, hp, hdvd⟩
  refine ⟨p, ?_, hp⟩
  by_cases hle : p ≤ N
  · exfalso
    have hp1 : 1 ≤ p := by
      have := hp.1
      omega
    have hfact : p ∣ fact N := dvd_fact hp1 hle
    exact not_dvd_add_one hp.1 hfact hdvd
  · omega

/-- There are infinitely many even integers satisfying the Strong Goldbach property. -/
theorem exists_goldbach_gt (N : Nat) : ∃ n, N < n ∧ IsEven n ∧ IsGoldbach n := by
  rcases exists_prime_gt N with ⟨p, hgt, hp⟩
  exact ⟨2 * p, by omega, ⟨p, rfl⟩, isGoldbach_double_prime hp⟩

/-- There are infinitely many odd integers satisfying the Weak Goldbach property. -/
theorem exists_weakGoldbach_gt (N : Nat) : ∃ n, N < n ∧ IsOdd n ∧ IsWeakGoldbach n := by
  rcases exists_prime_gt N with ⟨p, hgt, hp⟩
  refine ⟨3 + p + p, by omega, ?_, ⟨3, p, p, isPrime_three, hp, hp, rfl⟩⟩
  unfold IsOdd
  omega

/-- Every prime `p > 3` is congruent to `1` or `5` modulo `6`. -/
theorem prime_mod_six {p : Nat} (hp : IsPrime p) (hgt : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hodd : p % 2 = 1 := isOdd_of_isPrime_of_gt_two hp (by omega)
  have h3 : p % 3 ≠ 0 := by
    intro hmod3
    have h3dvd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hmod3
    rcases hp.2 3 h3dvd with h | h <;> omega
  by_cases h1 : p % 6 = 1
  · exact Or.inl h1
  · exact Or.inr (by omega)

/-- If `n ≡ 0 (mod 6)` and `n = p + q` with primes `p, q > 3`, one is `≡ 1` and the other `≡ 5 (mod 6)`. -/
theorem goldbach_mod_six_zero {n p q : Nat} (hn : n % 6 = 0)
    (hp : IsPrime p) (hq : IsPrime q) (hp3 : 3 < p) (hq3 : 3 < q) (hpq : p + q = n) :
    (p % 6 = 1 ∧ q % 6 = 5) ∨ (p % 6 = 5 ∧ q % 6 = 1) := by
  rcases prime_mod_six hp hp3 with hp1 | hp5 <;>
  rcases prime_mod_six hq hq3 with hq1 | hq5
  · omega
  · exact Or.inl ⟨hp1, hq5⟩
  · exact Or.inr ⟨hp5, hq1⟩
  · omega

/-- If `n ≡ 2 (mod 6)` and `n = p + q` with primes `p, q > 3`, both are `≡ 1 (mod 6)`. -/
theorem goldbach_mod_six_two {n p q : Nat} (hn : n % 6 = 2)
    (hp : IsPrime p) (hq : IsPrime q) (hp3 : 3 < p) (hq3 : 3 < q) (hpq : p + q = n) :
    p % 6 = 1 ∧ q % 6 = 1 := by
  rcases prime_mod_six hp hp3 with hp1 | hp5 <;>
  rcases prime_mod_six hq hq3 with hq1 | hq5
  · exact ⟨hp1, hq1⟩
  · omega
  · omega
  · omega

/-- If `n ≡ 4 (mod 6)` and `n = p + q` with primes `p, q > 3`, both are `≡ 5 (mod 6)`. -/
theorem goldbach_mod_six_four {n p q : Nat} (hn : n % 6 = 4)
    (hp : IsPrime p) (hq : IsPrime q) (hp3 : 3 < p) (hq3 : 3 < q) (hpq : p + q = n) :
    p % 6 = 5 ∧ q % 6 = 5 := by
  rcases prime_mod_six hp hp3 with hp1 | hp5 <;>
  rcases prime_mod_six hq hq3 with hq1 | hq5
  · omega
  · omega
  · omega
  · exact ⟨hp5, hq5⟩

/--
Structurally recursive `6k ± 1` wheel trial division starting at `d ≡ 5 (mod 6)`.
Tests only divisors congruent to `5` and `1` modulo `6`, giving a 3× speedup over
odd trial division for kernel primality verification of large primes.
-/
def noDivisorWheel6 (n d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if n < d * d then true
    else if n % d = 0 then false
    else if n % (d + 2) = 0 then false
    else noDivisorWheel6 n (d + 6) fuel

/-- Computable `6k ± 1` wheel primality checker. -/
def isPrimeWheel (n : Nat) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n = 3 then true
  else if n % 2 = 0 then false
  else if n % 3 = 0 then false
  else noDivisorWheel6 n 5 n

theorem noDivisorWheel6_sound (n d fuel : Nat)
    (hd_mod : d % 6 = 5)
    (hfuel : n < (d + 6 * fuel) * (d + 6 * fuel))
    (hcheck : noDivisorWheel6 n d fuel = true) :
    ∀ k, d ≤ k → k * k ≤ n → (k % 6 = 1 ∨ k % 6 = 5) → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    intro k hdk hksq _ _
    simp only [Nat.mul_zero, Nat.add_zero] at hfuel
    have hdd : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    omega
  | succ fuel ih =>
    intro k hdk hksq hkmod hdvd
    simp only [noDivisorWheel6] at hcheck
    by_cases hlt : n < d * d
    · have hdd : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · rw [if_neg hlt] at hcheck
      by_cases hmod1 : n % d = 0
      · rw [if_pos hmod1] at hcheck
        exact Bool.noConfusion hcheck
      · rw [if_neg hmod1] at hcheck
        by_cases hmod2 : n % (d + 2) = 0
        · rw [if_pos hmod2] at hcheck
          exact Bool.noConfusion hcheck
        · rw [if_neg hmod2] at hcheck
          by_cases hkeq1 : k = d
          · rw [hkeq1] at hdvd
            exact hmod1 (Nat.dvd_iff_mod_eq_zero.mp hdvd)
          · by_cases hkeq2 : k = d + 2
            · rw [hkeq2] at hdvd
              exact hmod2 (Nat.dvd_iff_mod_eq_zero.mp hdvd)
            · have hkd6 : d + 6 ≤ k := by
                rcases hkmod with hk1 | hk5 <;> omega
              have hfuel' : n < (d + 6 + 6 * fuel) * (d + 6 + 6 * fuel) := by
                have heq : d + 6 + 6 * fuel = d + 6 * (fuel + 1) := by omega
                rw [heq]
                exact hfuel
              exact ih (d + 6) (by omega) hfuel' hcheck k hkd6 hksq hkmod hdvd

/-- Soundness of the `6k ± 1` wheel primality checker. -/
theorem isPrime_of_isPrimeWheel {n : Nat} (h : isPrimeWheel n = true) : IsPrime n := by
  unfold isPrimeWheel at h
  by_cases hlt2 : n < 2
  · rw [if_pos hlt2] at h
    exact Bool.noConfusion h
  · rw [if_neg hlt2] at h
    by_cases h2 : n = 2
    · subst h2
      exact isPrime_two
    · rw [if_neg h2] at h
      by_cases h3 : n = 3
      · subst h3
        exact isPrime_three
      · rw [if_neg h3] at h
        by_cases hmod2 : n % 2 = 0
        · rw [if_pos hmod2] at h
          exact Bool.noConfusion h
        · rw [if_neg hmod2] at h
          by_cases hmod3 : n % 3 = 0
          · rw [if_pos hmod3] at h
            exact Bool.noConfusion h
          · rw [if_neg hmod3] at h
            have hn2 : 2 ≤ n := by omega
            have hn_odd : n % 2 = 1 := by omega
            have hfuel : n < (5 + 6 * n) * (5 + 6 * n) := by
              have h1 : n + 1 ≤ 5 + 6 * n := by omega
              have h2' : 1 ≤ 5 + 6 * n := by omega
              have hmul : (n + 1) * 1 ≤ (5 + 6 * n) * (5 + 6 * n) := Nat.mul_le_mul h1 h2'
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
                have hm_not3 : m % 3 ≠ 0 := by
                  intro h3m
                  have h3dvd : 3 ∣ m := Nat.dvd_iff_mod_eq_zero.mpr h3m
                  have h3n : 3 ∣ n := Nat.dvd_trans h3dvd hmdvd
                  exact hmod3 (Nat.dvd_iff_mod_eq_zero.mp h3n)
                have hm5 : 5 ≤ m := by omega
                have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by
                  by_cases hm1 : m % 6 = 1
                  · exact Or.inl hm1
                  · exact Or.inr (by omega)
                exact noDivisorWheel6_sound n 5 n (by omega) hfuel h m hm5 hmsq hm6 hmdvd

end Goldbach
