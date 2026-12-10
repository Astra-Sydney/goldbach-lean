import Goldbach.PrimeTheory

/-!
# Schnirelmann Density, Additive Bases & the Goldbach–Schnirelmann Bridge

Formalizes the complete additive-combinatorics pillar of Lev Schnirelmann's
historic 1930 breakthrough on Goldbach's Conjecture, for arbitrary subsets
`A B : Nat → Prop`, with zero external dependencies and zero `sorry`:

1. `schnirelmann_half_density` & `sumset_univ_of_density_sum_ge_one`:
   If `0 ∈ A, 0 ∈ B` and `A(n) + B(n) ≥ n`, then `n ∈ A + B`; globally `σ(A) + σ(B) ≥ 1 → A + B = ℕ`.
2. `schnirelmann_density_ineq`:
   Schnirelmann's Density Inequality `σ(A + B) ≥ σ(A) + σ(B) - σ(A)σ(B)` in exact rational form.
3. `schnirelmann_basis_theorem`:
   Every set `A` with `0 ∈ A` and positive Schnirelmann density `σ(A) ≥ p / q > 0`
   is an additive basis of finite order `≤ 2 * q`.
4. `schnirelmann_goldbach_bridge`:
   If `TwoPrimeSet = {0, 1} ∪ P ∪ (P + P)` has positive Schnirelmann density `p / q > 0`,
   then *every* integer `n ≥ 2` is a sum of at most `4 * q + 1` primes.
-/

namespace Goldbach

/-! ## Counting Functions on Arbitrary Subsets of `Nat` -/

section
open Classical

/-- Exact count `A(n) = |A ∩ {1, ..., n}|` for an arbitrary predicate `A : Nat → Prop`. -/
noncomputable def countSet (A : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => countSet A n + if A (n + 1) then 1 else 0

/-- Exact count `|A ∩ {a + 1, ..., a + d}|`. -/
noncomputable def countRange (A : Nat → Prop) (a : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => countRange A a d + if A (a + d + 1) then 1 else 0

/-- Reverse-indexed count `|{i ∈ {1, ..., k} | A (hi - i)}|`. -/
noncomputable def countRev (A : Nat → Prop) (hi : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countRev A hi k + if A (hi - (k + 1)) then 1 else 0

end

theorem countSet_zero (A : Nat → Prop) : countSet A 0 = 0 := rfl

theorem countSet_succ_of_mem {A : Nat → Prop} {n : Nat} (h : A (n + 1)) :
    countSet A (n + 1) = countSet A n + 1 := by
  simp only [countSet, if_pos h]

theorem countSet_succ_of_not_mem {A : Nat → Prop} {n : Nat} (h : ¬ A (n + 1)) :
    countSet A (n + 1) = countSet A n := by
  simp only [countSet, if_neg h, Nat.add_zero]

theorem countRange_succ_of_mem {A : Nat → Prop} {a d : Nat} (h : A (a + d + 1)) :
    countRange A a (d + 1) = countRange A a d + 1 := by
  simp only [countRange, if_pos h]

theorem countRange_succ_of_not_mem {A : Nat → Prop} {a d : Nat} (h : ¬ A (a + d + 1)) :
    countRange A a (d + 1) = countRange A a d := by
  simp only [countRange, if_neg h, Nat.add_zero]

theorem countRev_succ_of_mem {A : Nat → Prop} {hi k : Nat} (h : A (hi - (k + 1))) :
    countRev A hi (k + 1) = countRev A hi k + 1 := by
  simp only [countRev, if_pos h]

theorem countRev_succ_of_not_mem {A : Nat → Prop} {hi k : Nat} (h : ¬ A (hi - (k + 1))) :
    countRev A hi (k + 1) = countRev A hi k := by
  simp only [countRev, if_neg h, Nat.add_zero]

theorem countSet_le (A : Nat → Prop) (n : Nat) : countSet A n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    by_cases h : A (n + 1)
    · rw [countSet_succ_of_mem h]; omega
    · rw [countSet_succ_of_not_mem h]; omega

theorem countSet_add (A : Nat → Prop) (a d : Nat) :
    countSet A (a + d) = countSet A a + countRange A a d := by
  induction d with
  | zero =>
    simp only [Nat.add_zero, countRange]
  | succ d ih =>
    have heq : a + (d + 1) = (a + d) + 1 := by omega
    rw [heq]
    by_cases h : A (a + d + 1)
    · rw [countSet_succ_of_mem h, countRange_succ_of_mem h, ih]; omega
    · rw [countSet_succ_of_not_mem h, countRange_succ_of_not_mem h, ih]

theorem countRange_zero_of_all_not_mem {A : Nat → Prop} {a d : Nat}
    (hnone : ∀ k, a < k → k ≤ a + d → ¬ A k) : countRange A a d = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hnot : ¬ A (a + d + 1) := hnone (a + d + 1) (by omega) (by omega)
    rw [countRange_succ_of_not_mem hnot]
    exact ih (fun k hk1 hk2 => hnone k hk1 (by omega))

theorem countRange_ge_countSet_shift {B C : Nat → Prop} {a d : Nat}
    (hshift : ∀ b, 1 ≤ b → b ≤ d → B b → C (a + b)) :
    countSet B d ≤ countRange C a d := by
  induction d with
  | zero => exact Nat.le_refl 0
  | succ d ih =>
    have ih' : countSet B d ≤ countRange C a d :=
      ih (fun b hb1 hb2 => hshift b hb1 (by omega))
    by_cases hB : B (d + 1)
    · have hC : C (a + d + 1) := by
        have h1 : C (a + (d + 1)) := hshift (d + 1) (by omega) (by omega) hB
        have heq : a + (d + 1) = a + d + 1 := by omega
        rw [heq] at h1
        exact h1
      rw [countSet_succ_of_mem hB, countRange_succ_of_mem hC]
      omega
    · rw [countSet_succ_of_not_mem hB]
      by_cases hC : C (a + d + 1)
      · rw [countRange_succ_of_mem hC]; omega
      · rw [countRange_succ_of_not_mem hC]; exact ih'

private theorem countRev_succ_top_of_mem {B : Nat → Prop} {hi : Nat} (h : B hi) (k : Nat) :
    countRev B (hi + 1) (k + 1) = countRev B hi k + 1 := by
  induction k with
  | zero =>
    have h1 : hi + 1 - 1 = hi := by omega
    have h' : B (hi + 1 - 1) := by rw [h1]; exact h
    simp only [countRev, if_pos h']
  | succ k ih =>
    have heq : hi + 1 - (k + 2) = hi - (k + 1) := by omega
    by_cases hlast : B (hi - (k + 1))
    · have hlast' : B (hi + 1 - (k + 2)) := by rw [heq]; exact hlast
      rw [countRev_succ_of_mem hlast', countRev_succ_of_mem hlast, ih]
    · have hlast' : ¬ B (hi + 1 - (k + 2)) := by rw [heq]; exact hlast
      rw [countRev_succ_of_not_mem hlast', countRev_succ_of_not_mem hlast, ih]

private theorem countRev_succ_top_of_not_mem {B : Nat → Prop} {hi : Nat} (h : ¬ B hi) (k : Nat) :
    countRev B (hi + 1) (k + 1) = countRev B hi k := by
  induction k with
  | zero =>
    have h1 : hi + 1 - 1 = hi := by omega
    have h' : ¬ B (hi + 1 - 1) := by rw [h1]; exact h
    simp only [countRev, if_neg h', Nat.add_zero]
  | succ k ih =>
    have heq : hi + 1 - (k + 2) = hi - (k + 1) := by omega
    by_cases hlast : B (hi - (k + 1))
    · have hlast' : B (hi + 1 - (k + 2)) := by rw [heq]; exact hlast
      rw [countRev_succ_of_mem hlast', countRev_succ_of_mem hlast, ih]
    · have hlast' : ¬ B (hi + 1 - (k + 2)) := by rw [heq]; exact hlast
      rw [countRev_succ_of_not_mem hlast', countRev_succ_of_not_mem hlast, ih]

private theorem countSet_eq_countRev (B : Nat → Prop) (m : Nat) :
    countSet B m = countRev B (m + 1) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : B (m + 1)
    · rw [countSet_succ_of_mem h, ih, countRev_succ_top_of_mem h]
    · rw [countSet_succ_of_not_mem h, ih, countRev_succ_top_of_not_mem h]

/-! ## Sumsets & Rational Schnirelmann Density -/

/-- Sumset `A + B = {a + b | a ∈ A, b ∈ B}`. -/
def Sumset (A B : Nat → Prop) (n : Nat) : Prop :=
  ∃ a b, A a ∧ B b ∧ a + b = n

/-- `k`-fold iterated sumset `kA`. -/
def IterSumset : Nat → (Nat → Prop) → (Nat → Prop)
  | 0, _ => fun n => n = 0
  | k + 1, A => Sumset A (IterSumset k A)

/-- `A` has Schnirelmann density at least `p / q` (with `0 < q` and `p ≤ q`). -/
def HasSchnirelmannDensity (A : Nat → Prop) (p q : Nat) : Prop :=
  0 < q ∧ p ≤ q ∧ ∀ m, 1 ≤ m → p * m ≤ q * countSet A m

theorem sumset_zero {A B : Nat → Prop} (hA0 : A 0) (hB0 : B 0) : Sumset A B 0 :=
  ⟨0, 0, hA0, hB0, rfl⟩

theorem iterSumset_zero {A : Nat → Prop} (hA0 : A 0) (k : Nat) : IterSumset k A 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨0, 0, hA0, ih, rfl⟩

theorem sumset_iterSumset {A : Nat → Prop} (j k n : Nat)
    (h : Sumset (IterSumset j A) (IterSumset k A) n) : IterSumset (j + k) A n := by
  induction j generalizing n with
  | zero =>
    rcases h with ⟨a, b, ha, hb, hab⟩
    have hbn : b = n := by
      have ha0 : a = 0 := ha
      omega
    rw [Nat.zero_add, ← hbn]
    exact hb
  | succ j ih =>
    rcases h with ⟨a, b, ha, hb, hab⟩
    rcases ha with ⟨a1, a2, ha1, ha2, ha12⟩
    have hrec : IterSumset (j + k) A (a2 + b) := ih (a2 + b) ⟨a2, b, ha2, hb, rfl⟩
    have hsum : (j + 1) + k = (j + k) + 1 := by omega
    rw [hsum]
    exact ⟨a1, a2 + b, ha1, hrec, by omega⟩

/-! ## Schnirelmann's Half-Density Theorem (1930) -/

private theorem count_add_countRev_le_of_not_sumset {A B : Nat → Prop} {n : Nat}
    (hnot : ¬ Sumset A B n) : ∀ k, k < n → countSet A k + countRev B n k ≤ k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact Nat.le_refl 0
  | succ k ih =>
    intro hlt
    have ih' := ih (by omega)
    by_cases hA : A (k + 1)
    · have hnotB : ¬ B (n - (k + 1)) := by
        intro hB
        exact hnot ⟨k + 1, n - (k + 1), hA, hB, by omega⟩
      rw [countSet_succ_of_mem hA, countRev_succ_of_not_mem hnotB]
      omega
    · rw [countSet_succ_of_not_mem hA]
      by_cases hB : B (n - (k + 1))
      · rw [countRev_succ_of_mem hB]; omega
      · rw [countRev_succ_of_not_mem hB]; omega

/--
Schnirelmann's Half-Density Theorem (pointwise form):
if `0 ∈ A`, `0 ∈ B`, and `A(n) + B(n) ≥ n`, then `n ∈ A + B`.
-/
theorem schnirelmann_half_density {A B : Nat → Prop} {n : Nat}
    (hA0 : A 0) (hB0 : B 0)
    (hcnt : n ≤ countSet A n + countSet B n) : Sumset A B n := by
  by_cases hn0 : n = 0
  · rw [hn0]
    exact sumset_zero hA0 hB0
  · by_cases hmem : Sumset A B n
    · exact hmem
    · exfalso
      have hnotA : ¬ A n := fun hAn => hmem ⟨n, 0, hAn, hB0, by omega⟩
      have hnotB : ¬ B n := fun hBn => hmem ⟨0, n, hA0, hBn, by omega⟩
      have hpred : n = (n - 1) + 1 := by omega
      have hA_eq : countSet A n = countSet A (n - 1) := by
        have hnotA' : ¬ A ((n - 1) + 1) := by rw [← hpred]; exact hnotA
        have h := countSet_succ_of_not_mem hnotA'
        rw [← hpred] at h
        exact h
      have hB_eq : countSet B n = countSet B (n - 1) := by
        have hnotB' : ¬ B ((n - 1) + 1) := by rw [← hpred]; exact hnotB
        have h := countSet_succ_of_not_mem hnotB'
        rw [← hpred] at h
        exact h
      have hrev : countSet B (n - 1) = countRev B n (n - 1) := by
        have := countSet_eq_countRev B (n - 1)
        rw [← hpred] at this
        exact this
      have hbound : countSet A (n - 1) + countRev B n (n - 1) ≤ n - 1 :=
        count_add_countRev_le_of_not_sumset hmem (n - 1) (by omega)
      omega

/-- Global corollary: if `σ(A) + σ(B) ≥ 1`, then `A + B = ℕ`. -/
theorem sumset_univ_of_density_sum_ge_one {A B : Nat → Prop} {p1 p2 q : Nat}
    (hA0 : A 0) (hB0 : B 0)
    (hA : HasSchnirelmannDensity A p1 q)
    (hB : HasSchnirelmannDensity B p2 q)
    (hsum : q ≤ p1 + p2) : ∀ n, Sumset A B n := by
  intro n
  by_cases hn0 : n = 0
  · rw [hn0]; exact sumset_zero hA0 hB0
  · apply schnirelmann_half_density hA0 hB0
    have h1 : p1 * n ≤ q * countSet A n := hA.2.2 n (by omega)
    have h2 : p2 * n ≤ q * countSet B n := hB.2.2 n (by omega)
    have hq : 0 < q := hA.1
    have hmul : q * n ≤ q * (countSet A n + countSet B n) := by
      have h3 : q * n ≤ (p1 + p2) * n := Nat.mul_le_mul hsum (Nat.le_refl n)
      rw [Nat.add_mul] at h3
      rw [Nat.mul_add]
      omega
    by_cases hlt : n ≤ countSet A n + countSet B n
    · exact hlt
    · exfalso
      have hgt : countSet A n + countSet B n + 1 ≤ n := by omega
      have hstep : q * (countSet A n + countSet B n + 1) ≤ q * n :=
        Nat.mul_le_mul (Nat.le_refl q) hgt
      rw [Nat.mul_succ] at hstep
      omega

/-! ## Schnirelmann's Density Inequality (1930) -/

private theorem exists_largest_mem_lt {A : Nat → Prop} (hA0 : A 0) :
    ∀ n, 0 < n → ∃ a, a < n ∧ A a ∧ ∀ k, a < k → k < n → ¬ A k
  | 0, h => by omega
  | 1, _ => ⟨0, by omega, hA0, fun k hk1 hk2 => by omega⟩
  | n + 2, _ => by
    by_cases h : A (n + 1)
    · exact ⟨n + 1, by omega, h, fun k hk1 hk2 => by omega⟩
    · rcases exists_largest_mem_lt hA0 (n + 1) (by omega) with ⟨a, halt, hAa, hnone⟩
      refine ⟨a, by omega, hAa, ?_⟩
      intro k hk1 hk2
      by_cases hkeq : k = n + 1
      · rw [hkeq]; exact h
      · exact hnone k hk1 (by omega)

private theorem schnirelmann_weighted_bound_le {A B : Nat → Prop} {pB qB : Nat}
    (hA0 : A 0) (hB0 : B 0) (hpqB : pB ≤ qB)
    (hB : ∀ m, 1 ≤ m → pB * m ≤ qB * countSet B m) :
    ∀ bound N, N ≤ bound →
      (qB - pB) * countSet A N + pB * N ≤ qB * countSet (Sumset A B) N
  | 0, N, hle => by
    have hN0 : N = 0 := by omega
    rw [hN0, countSet_zero, countSet_zero, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
    exact Nat.le_refl 0
  | bound + 1, N, hle => by
    by_cases hN0 : N = 0
    · rw [hN0, countSet_zero, countSet_zero, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
      exact Nat.le_refl 0
    · by_cases hAN : A N
      · have hpred : N = (N - 1) + 1 := by omega
        have hCN : Sumset A B N := ⟨N, 0, hAN, hB0, by omega⟩
        have hAN' : A ((N - 1) + 1) := by rw [← hpred]; exact hAN
        have hCN' : Sumset A B ((N - 1) + 1) := by rw [← hpred]; exact hCN
        have hA_step : countSet A N = countSet A (N - 1) + 1 := by
          have h := countSet_succ_of_mem hAN'
          rw [← hpred] at h
          exact h
        have hC_step : countSet (Sumset A B) N = countSet (Sumset A B) (N - 1) + 1 := by
          have h := countSet_succ_of_mem hCN'
          rw [← hpred] at h
          exact h
        have ih := schnirelmann_weighted_bound_le hA0 hB0 hpqB hB bound (N - 1) (by omega)
        rw [hA_step, hC_step]
        have h1 : (qB - pB) * (countSet A (N - 1) + 1) =
            (qB - pB) * countSet A (N - 1) + (qB - pB) := Nat.mul_succ _ _
        have h2 : pB * N = pB * (N - 1) + pB := by
          have h : pB * (N - 1 + 1) = pB * (N - 1) + pB := Nat.mul_succ pB (N - 1)
          rw [← hpred] at h
          exact h
        have h3 : qB * (countSet (Sumset A B) (N - 1) + 1) =
            qB * countSet (Sumset A B) (N - 1) + qB := Nat.mul_succ _ _
        omega
      · rcases exists_largest_mem_lt hA0 N (by omega) with ⟨a, ha_lt, hAa, hnone⟩
        let d := N - a
        have hd_pos : 1 ≤ d := by omega
        have hN_eq : N = a + d := by omega
        have hA_eq : countSet A N = countSet A a := by
          rw [hN_eq, countSet_add]
          have hzero : countRange A a d = 0 := by
            apply countRange_zero_of_all_not_mem
            intro k hk1 hk2
            by_cases hkN : k = N
            · rw [hkN]; exact hAN
            · exact hnone k hk1 (by omega)
          rw [hzero, Nat.add_zero]
        have hC_ge : countSet (Sumset A B) a + countSet B d ≤ countSet (Sumset A B) N := by
          rw [hN_eq, countSet_add]
          have hshift : countSet B d ≤ countRange (Sumset A B) a d := by
            apply countRange_ge_countSet_shift
            intro b _ _ hBb
            exact ⟨a, b, hAa, hBb, rfl⟩
          omega
        have ih := schnirelmann_weighted_bound_le hA0 hB0 hpqB hB bound a (by omega)
        have hBd : pB * d ≤ qB * countSet B d := hB d hd_pos
        have hmulC : qB * (countSet (Sumset A B) a + countSet B d) ≤
            qB * countSet (Sumset A B) N := Nat.mul_le_mul (Nat.le_refl qB) hC_ge
        rw [Nat.mul_add] at hmulC
        have hpN : pB * N = pB * a + pB * d := by
          rw [hN_eq, Nat.mul_add]
        rw [hA_eq, hpN]
        omega

/--
Schnirelmann's Density Inequality (1930) in exact complementary form:
if `σ(A) ≥ pA / qA` and `σ(B) ≥ pB / qB` with `0 ∈ A, 0 ∈ B`, then
`σ(A + B) ≥ 1 - (1 - pA/qA)(1 - pB/qB) = (qA*qB - (qA - pA)*(qB - pB)) / (qA*qB)`.
-/
theorem schnirelmann_density_ineq {A B : Nat → Prop} {pA qA pB qB : Nat}
    (hA0 : A 0) (hB0 : B 0)
    (hA : HasSchnirelmannDensity A pA qA)
    (hB : HasSchnirelmannDensity B pB qB) :
    HasSchnirelmannDensity (Sumset A B) (qA * qB - (qA - pA) * (qB - pB)) (qA * qB) := by
  have hqA : 0 < qA := hA.1
  have hqB : 0 < qB := hB.1
  have hpqA : pA ≤ qA := hA.2.1
  have hpqB : pB ≤ qB := hB.2.1
  have hqAB : 0 < qA * qB := by
    have h1 : 1 * 1 ≤ qA * qB := Nat.mul_le_mul hqA hqB
    omega
  refine ⟨hqAB, by omega, ?_⟩
  intro N hN
  have hgap := schnirelmann_weighted_bound_le hA0 hB0 hpqB hB.2.2 N N (Nat.le_refl N)
  have h1 : qA * ((qB - pB) * countSet A N + pB * N) ≤
      qA * (qB * countSet (Sumset A B) N) :=
    Nat.mul_le_mul (Nat.le_refl qA) hgap
  rw [Nat.mul_add, ← Nat.mul_assoc qA qB] at h1
  have hAN : pA * N ≤ qA * countSet A N := hA.2.2 N hN
  have h2 : (qB - pB) * (pA * N) ≤ (qB - pB) * (qA * countSet A N) :=
    Nat.mul_le_mul (Nat.le_refl (qB - pB)) hAN
  have hcomm : qA * ((qB - pB) * countSet A N) = (qB - pB) * (qA * countSet A N) := by
    rw [← Nat.mul_assoc, Nat.mul_comm qA (qB - pB), Nat.mul_assoc]
  rw [hcomm] at h1
  have h3 : (qB - pB) * (pA * N) + qA * (pB * N) ≤ qA * qB * countSet (Sumset A B) N := by
    omega
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul] at h3
  -- Algebraic identity: (qB - pB) * pA + qA * pB = qA * qB - (qA - pA) * (qB - pB)
  have halg : (qB - pB) * pA + qA * pB + (qA - pA) * (qB - pB) = qA * qB := by
    have hsplitA : pA + (qA - pA) = qA := by omega
    have hsplitB : pB + (qB - pB) = qB := by omega
    have hc1 : (qB - pB) * pA = pA * (qB - pB) := Nat.mul_comm _ _
    rw [hc1]
    have hlhs : pA * (qB - pB) + (qA - pA) * (qB - pB) = qA * (qB - pB) := by
      rw [← Nat.add_mul, hsplitA]
    have hrhs : qA * pB + qA * (qB - pB) = qA * qB := by
      rw [← Nat.mul_add, hsplitB]
    omega
  have hcoeff : qA * qB - (qA - pA) * (qB - pB) = (qB - pB) * pA + qA * pB := by omega
  rw [hcoeff]
  exact h3

/-! ## Iterated Density Amplification & Schnirelmann's Additive Basis Theorem -/

theorem pow_pos_of_pos {a : Nat} (ha : 0 < a) (k : Nat) : 0 < a ^ k := by
  induction k with
  | zero =>
    rw [Nat.pow_zero]
    omega
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : 1 * 1 ≤ a ^ k * a := Nat.mul_le_mul ih ha
    omega

theorem pow_le_pow_left {a b : Nat} (hab : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih hab

/-- Iterated Schnirelmann density: `1 - σ(kA) ≤ (1 - p/q)^k`. -/
theorem iterSumset_density {A : Nat → Prop} {p q : Nat}
    (hA0 : A 0) (hA : HasSchnirelmannDensity A p q) :
    ∀ k, 1 ≤ k →
      HasSchnirelmannDensity (IterSumset k A) (q ^ k - (q - p) ^ k) (q ^ k)
  | 0, hk => by omega
  | 1, _ => by
    have hq : 0 < q := hA.1
    have hpq : p ≤ q := hA.2.1
    have h1 : q ^ 1 = q := by rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have h2 : (q - p) ^ 1 = q - p := by rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [h1, h2]
    have hsub : q - (q - p) = p := by omega
    rw [hsub]
    refine ⟨hq, hpq, ?_⟩
    intro m hm
    have hset : ∀ x, A x → IterSumset 1 A x := fun x hx => ⟨x, 0, hx, rfl, by omega⟩
    have hcnt : countSet A m ≤ countSet (IterSumset 1 A) m := by
      clear hA hq hpq hsub hm
      induction m with
      | zero => exact Nat.le_refl 0
      | succ m ih =>
        by_cases hAm : A (m + 1)
        · rw [countSet_succ_of_mem hAm, countSet_succ_of_mem (hset _ hAm)]; omega
        · rw [countSet_succ_of_not_mem hAm]
          by_cases hI : IterSumset 1 A (m + 1)
          · rw [countSet_succ_of_mem hI]; omega
          · rw [countSet_succ_of_not_mem hI]; exact ih
    have hAm := hA.2.2 m hm
    have hmul : q * countSet A m ≤ q * countSet (IterSumset 1 A) m :=
      Nat.mul_le_mul (Nat.le_refl q) hcnt
    omega
  | k + 2, _ => by
    have ih := iterSumset_density hA0 hA (k + 1) (by omega)
    have hstep := schnirelmann_density_ineq hA0 (iterSumset_zero hA0 (k + 1)) hA ih
    have hpow_le : (q - p) ^ (k + 1) ≤ q ^ (k + 1) := pow_le_pow_left (by omega) (k + 1)
    have hsub : q ^ (k + 1) - (q ^ (k + 1) - (q - p) ^ (k + 1)) = (q - p) ^ (k + 1) := by omega
    rw [hsub] at hstep
    have hq_pow : q * q ^ (k + 1) = q ^ (k + 2) := by
      rw [Nat.pow_succ q (k + 1), Nat.mul_comm]
    have hr_pow : (q - p) * (q - p) ^ (k + 1) = (q - p) ^ (k + 2) := by
      rw [Nat.pow_succ (q - p) (k + 1), Nat.mul_comm]
    rw [hq_pow, hr_pow] at hstep
    exact hstep

/-- Bernoulli's inequality in natural numbers: `a^(k+1) + (k+1) * a^k ≤ (a + 1)^(k+1)`. -/
theorem bernoulli_nat (k a : Nat) : a ^ (k + 1) + (k + 1) * a ^ k ≤ (a + 1) ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    omega
  | succ k ih =>
    have hmul : (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) ≤ (a + 1) ^ (k + 1) * (a + 1) :=
      Nat.mul_le_mul ih (Nat.le_refl (a + 1))
    rw [Nat.add_mul, Nat.mul_succ, Nat.mul_succ] at hmul
    have hpow_r : (a + 1) ^ (k + 1 + 1) = (a + 1) ^ (k + 1) * (a + 1) :=
      Nat.pow_succ (a + 1) (k + 1)
    have hpow_a : a ^ (k + 1 + 1) = a ^ (k + 1) * a := Nat.pow_succ a (k + 1)
    have hpow_m : (k + 1) * a ^ k * a = (k + 1) * a ^ (k + 1) := by
      rw [Nat.mul_assoc, ← Nat.pow_succ]
    have hadd : a ^ (k + 1) + (k + 1) * a ^ (k + 1) = (k + 1 + 1) * a ^ (k + 1) := by
      have h1 : (1 + (k + 1)) * a ^ (k + 1) = 1 * a ^ (k + 1) + (k + 1) * a ^ (k + 1) :=
        Nat.add_mul 1 (k + 1) (a ^ (k + 1))
      rw [Nat.one_mul] at h1
      have h2 : 1 + (k + 1) = k + 1 + 1 := by omega
      rw [h2] at h1
      exact h1.symm
    rw [hpow_r, hpow_a, ← hadd]
    rw [hpow_m] at hmul
    omega

/-- For `1 ≤ p ≤ q`, after `q` foldings we reach density `≥ 1 / 2`: `2 * (q - p)^q ≤ q^q`. -/
theorem two_mul_sub_pow_le {p q : Nat} (hp : 1 ≤ p) (hpq : p ≤ q) :
    2 * (q - p) ^ q ≤ q ^ q := by
  have hq : 1 ≤ q := by omega
  let k := q - 1
  have hqk : q = k + 1 := by omega
  let r := q - p
  have hrk : r ≤ k := by omega
  have hrq : r + 1 ≤ q := by omega
  have hbern : r ^ (k + 1) + (k + 1) * r ^ k ≤ (r + 1) ^ (k + 1) := bernoulli_nat k r
  have hmono : (r + 1) ^ (k + 1) ≤ q ^ (k + 1) := pow_le_pow_left hrq (k + 1)
  have hself : r ^ (k + 1) ≤ (k + 1) * r ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (Nat.le_refl (r ^ k))
  rw [← hqk] at hbern hmono hself
  change 2 * r ^ q ≤ q ^ q
  omega

/--
Schnirelmann's Additive Basis Theorem (1930):
any set `A` with `0 ∈ A` and positive Schnirelmann density `σ(A) ≥ p / q > 0`
is an additive basis of finite order `≤ 2 * q`.
-/
theorem schnirelmann_basis_theorem {A : Nat → Prop} {p q : Nat}
    (hA0 : A 0) (hp : 1 ≤ p) (hA : HasSchnirelmannDensity A p q) :
    ∀ n, IterSumset (2 * q) A n := by
  have hq1 : 1 ≤ q := by
    have := hA.1
    omega
  have hqA := iterSumset_density hA0 hA q hq1
  have htwo := two_mul_sub_pow_le hp hA.2.1
  have hpow_le : (q - p) ^ q ≤ q ^ q := pow_le_pow_left (by omega) q
  have hsum_ge : q ^ q ≤ (q ^ q - (q - p) ^ q) + (q ^ q - (q - p) ^ q) := by omega
  have hall := sumset_univ_of_density_sum_ge_one
    (iterSumset_zero hA0 q) (iterSumset_zero hA0 q) hqA hqA hsum_ge
  intro n
  have h2q : q + q = 2 * q := by omega
  rw [← h2q]
  exact sumset_iterSumset q q n (hall n)

/-! ## The Goldbach–Schnirelmann Bridge Theorem -/

/-- Sum of a list of natural numbers. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Every element of a list is prime. -/
def AllPrime : List Nat → Prop
  | [] => True
  | x :: xs => IsPrime x ∧ AllPrime xs

theorem sumList_append (xs ys : List Nat) : sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp only [List.nil_append, sumList, Nat.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, sumList, ih]
    omega

theorem allPrime_append {xs ys : List Nat} (hx : AllPrime xs) (hy : AllPrime ys) :
    AllPrime (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    simp only [List.cons_append, AllPrime]
    exact ⟨hx.1, ih hx.2⟩

/-- `n` can be expressed as the sum of at most `K` prime numbers. -/
def IsSumOfAtMostPrimes (K n : Nat) : Prop :=
  ∃ ps : List Nat, ps.length ≤ K ∧ AllPrime ps ∧ sumList ps = n

/-- Schnirelmann's prime-pair set `{0, 1} ∪ P ∪ (P + P)`. -/
def TwoPrimeSet (n : Nat) : Prop :=
  n = 0 ∨ n = 1 ∨ IsPrime n ∨ IsGoldbach n

theorem twoPrimeSet_zero : TwoPrimeSet 0 := Or.inl rfl

/-- Every integer `m ≥ 2` is a sum of at most `m / 2` primes (using only `2` and `3`). -/
theorem sum_of_twos_and_three :
    ∀ m, 2 ≤ m → ∃ ps : List Nat, ps.length ≤ m / 2 ∧ AllPrime ps ∧ sumList ps = m
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => ⟨[2], by decide, ⟨isPrime_two, trivial⟩, rfl⟩
  | 3, _ => ⟨[3], by decide, ⟨isPrime_three, trivial⟩, rfl⟩
  | m + 4, _ => by
    rcases sum_of_twos_and_three (m + 2) (by omega) with ⟨ps, hlen, hprime, hsum⟩
    refine ⟨2 :: ps, ?_, ⟨isPrime_two, hprime⟩, ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [sumList]; omega

private theorem decompose_twoPrimeSet {x : Nat} (hx : TwoPrimeSet x) :
    ∃ ones : Nat, ∃ ps : List Nat, 2 * ones + ps.length ≤ 2 ∧ AllPrime ps ∧ ones + sumList ps = x := by
  rcases hx with rfl | rfl | hp | ⟨p, q, hp, hq, hpq⟩
  · exact ⟨0, [], by decide, trivial, rfl⟩
  · exact ⟨1, [], by decide, trivial, rfl⟩
  · exact ⟨0, [x], by simp only [List.length_cons, List.length_nil]; omega, ⟨hp, trivial⟩,
      by simp only [sumList]; omega⟩
  · exact ⟨0, [p, q], by simp only [List.length_cons, List.length_nil]; omega, ⟨hp, hq, trivial⟩,
      by simp only [sumList]; omega⟩

private theorem decompose_iter_twoPrimeSet :
    ∀ h n, IterSumset h TwoPrimeSet n →
      ∃ ones : Nat, ∃ ps : List Nat,
        2 * ones + ps.length ≤ 2 * h ∧ AllPrime ps ∧ ones + sumList ps = n
  | 0, n, hn => by
    have hn0 : n = 0 := hn
    exact ⟨0, [], by simp only [List.length_nil]; omega, trivial, by simp only [sumList]; omega⟩
  | h + 1, n, ⟨a, b, ha, hb, hab⟩ => by
    rcases decompose_twoPrimeSet ha with ⟨o1, ps1, hlen1, hp1, hs1⟩
    rcases decompose_iter_twoPrimeSet h b hb with ⟨o2, ps2, hlen2, hp2, hs2⟩
    refine ⟨o1 + o2, ps1 ++ ps2, ?_, allPrime_append hp1 hp2, ?_⟩
    · simp only [List.length_append]; omega
    · rw [sumList_append]; omega

/--
Any additive basis order `h` for `TwoPrimeSet = {0, 1} ∪ P ∪ (P + P)` implies that
every integer `n ≥ 2` is a sum of at most `2 * h + 1` prime numbers.
-/
theorem goldbach_of_twoPrimeSet_basis {h : Nat}
    (hbasis : ∀ n, IterSumset h TwoPrimeSet n) :
    ∀ n, 2 ≤ n → IsSumOfAtMostPrimes (2 * h + 1) n := by
  intro n hn
  by_cases hn2 : n = 2
  · exact ⟨[2], by simp only [List.length_cons, List.length_nil]; omega, ⟨isPrime_two, trivial⟩,
      by simp only [sumList]; omega⟩
  · by_cases hn3 : n = 3
    · exact ⟨[3], by simp only [List.length_cons, List.length_nil]; omega, ⟨isPrime_three, trivial⟩,
        by simp only [sumList]; omega⟩
    · rcases decompose_iter_twoPrimeSet h (n - 2) (hbasis (n - 2)) with
        ⟨ones, ps, hlen, hprime, hsum⟩
      rcases sum_of_twos_and_three (ones + 2) (by omega) with ⟨qs, hqlen, hqprime, hqsum⟩
      refine ⟨qs ++ ps, ?_, allPrime_append hqprime hprime, ?_⟩
      · simp only [List.length_append]; omega
      · rw [sumList_append]; omega

/--
The Goldbach–Schnirelmann Bridge Theorem (1930):
if `TwoPrimeSet = {0, 1} ∪ P ∪ (P + P)` has positive Schnirelmann density `p / q > 0`,
then every integer `n ≥ 2` is a sum of at most `4 * q + 1` prime numbers.
-/
theorem schnirelmann_goldbach_bridge {p q : Nat}
    (hp : 1 ≤ p) (hdens : HasSchnirelmannDensity TwoPrimeSet p q) :
    ∀ n, 2 ≤ n → IsSumOfAtMostPrimes (4 * q + 1) n := by
  have h := goldbach_of_twoPrimeSet_basis (schnirelmann_basis_theorem twoPrimeSet_zero hp hdens)
  have h4q : 2 * (2 * q) + 1 = 4 * q + 1 := by omega
  rw [h4q] at h
  exact h

end Goldbach
