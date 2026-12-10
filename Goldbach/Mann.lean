import Goldbach.Schnirelmann

/-!
# Henry Mann's 1942 `α + β` Theorem (via Freeman Dyson's 1945 Transform)

Formalizes Henry B. Mann's landmark 1942 solution to the Khinchin–Landau `α + β`
conjecture (1946 AMS Cole Prize), using Freeman Dyson's 1945 minimal-triple
transform specialized to two subsets `A B : Nat → Prop`, with zero external
dependencies and zero `sorry`:

1. `mann_finite`:
   Finite Mann–Dyson Theorem: if `0 ∈ A`, `0 ∈ B`, `p ≤ q`, and
   `p * m ≤ q * (A(m) + B(m))` for all `1 ≤ m ≤ n`, then `p * n ≤ q * (A + B)(n)`.
2. `mann_density_ineq`:
   **Mann's `α + β` Theorem (1942)**: if `0 ∈ A, 0 ∈ B`, `σ(A) ≥ pA / qA`,
   and `σ(B) ≥ pB / qB`, then `σ(A + B) ≥ min(1, pA / qA + pB / qB)` in exact rational form.
3. `mann_iterSumset_density`:
   Linear density amplification: `σ(kA) ≥ min(1, k * σ(A))` for all `k ≥ 1`.
4. `mann_basis_theorem`:
   Sharp additive basis theorem: if `0 ∈ A` and `σ(A) ≥ p / q > 0`, then `A` is
   an additive basis of order at most `⌈q / p⌉ = (q + p - 1) / p`
   (sharpening Schnirelmann's `2 * q` bound by at least a factor of `2`).
5. `mann_goldbach_bridge` & `mann_goldbach_bridge_unit`:
   Sharp Goldbach–Mann Bridge: if `TwoPrimeSet` has Schnirelmann density `p / q > 0`,
   then every integer `n ≥ 2` is a sum of at most `2 * ((q + p - 1) / p) + 1` primes
   (in particular `2 * q + 1` when `σ(TwoPrimeSet) ≥ 1 / q`, halving Schnirelmann's `4 * q + 1`).
-/

namespace Goldbach

/-! ## Elementary Counting & Extremal Helpers -/

theorem countSet_mono_set {A B : Nat → Prop} (n : Nat)
    (hsub : ∀ x, 1 ≤ x → x ≤ n → A x → B x) :
    countSet A n ≤ countSet B n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have ih' := ih (fun x hx1 hx2 => hsub x hx1 (by omega))
    by_cases hA : A (n + 1)
    · have hB : B (n + 1) := hsub (n + 1) (by omega) (by omega) hA
      rw [countSet_succ_of_mem hA, countSet_succ_of_mem hB]
      omega
    · rw [countSet_succ_of_not_mem hA]
      by_cases hB : B (n + 1)
      · rw [countSet_succ_of_mem hB]; omega
      · rw [countSet_succ_of_not_mem hB]; exact ih'

theorem countSet_congr {A B : Nat → Prop} (n : Nat)
    (hiff : ∀ x, 1 ≤ x → x ≤ n → (A x ↔ B x)) :
    countSet A n = countSet B n := by
  have h1 : countSet A n ≤ countSet B n :=
    countSet_mono_set n (fun x hx1 hx2 hA => (hiff x hx1 hx2).mp hA)
  have h2 : countSet B n ≤ countSet A n :=
    countSet_mono_set n (fun x hx1 hx2 hB => (hiff x hx1 hx2).mpr hB)
  omega

theorem countSet_mono_le (A : Nat → Prop) {m n : Nat} (hmn : m ≤ n) :
    countSet A m ≤ countSet A n := by
  have heq : n = m + (n - m) := by omega
  have hadd := countSet_add A m (n - m)
  rw [← heq] at hadd
  omega

theorem countRange_mono_set {A B : Nat → Prop} (a d : Nat)
    (hsub : ∀ x, a < x → x ≤ a + d → A x → B x) :
    countRange A a d ≤ countRange B a d := by
  induction d with
  | zero => exact Nat.le_refl 0
  | succ d ih =>
    have ih' := ih (fun x hx1 hx2 => hsub x hx1 (by omega))
    by_cases hA : A (a + d + 1)
    · have hB : B (a + d + 1) := hsub (a + d + 1) (by omega) (by omega) hA
      rw [countRange_succ_of_mem hA, countRange_succ_of_mem hB]
      omega
    · rw [countRange_succ_of_not_mem hA]
      by_cases hB : B (a + d + 1)
      · rw [countRange_succ_of_mem hB]; omega
      · rw [countRange_succ_of_not_mem hB]; exact ih'

theorem countSet_pos_of_mem {A : Nat → Prop} {c n : Nat}
    (hc1 : 1 ≤ c) (hcn : c ≤ n) (hAc : A c) : 1 ≤ countSet A n := by
  have hpred : c = (c - 1) + 1 := by omega
  have hAc' : A ((c - 1) + 1) := by rw [← hpred]; exact hAc
  have hstep : countSet A c = countSet A (c - 1) + 1 := by
    have h := countSet_succ_of_mem hAc'
    rw [← hpred] at h
    exact h
  have hle : countSet A c ≤ countSet A n := countSet_mono_le A hcn
  omega

theorem exists_mem_of_countSet_pos {A : Nat → Prop} :
    ∀ n, 1 ≤ countSet A n → ∃ c, 1 ≤ c ∧ c ≤ n ∧ A c
  | 0, h => by simp only [countSet_zero] at h; omega
  | n + 1, h => by
    by_cases hA : A (n + 1)
    · exact ⟨n + 1, by omega, by omega, hA⟩
    · rw [countSet_succ_of_not_mem hA] at h
      rcases exists_mem_of_countSet_pos n h with ⟨c, hc1, hcn, hAc⟩
      exact ⟨c, hc1, by omega, hAc⟩

private theorem countRange_pos_of_mem {B : Nat → Prop} {lo : Nat} :
    ∀ d k, lo < k → k ≤ lo + d → B k → 1 ≤ countRange B lo d
  | 0, k, h1, h2, _ => by omega
  | d + 1, k, h1, h2, hBk => by
    by_cases hkeq : k = lo + d + 1
    · rw [hkeq] at hBk
      rw [countRange_succ_of_mem hBk]
      omega
    · have ih := countRange_pos_of_mem d k h1 (by omega) hBk
      by_cases hlast : B (lo + d + 1)
      · rw [countRange_succ_of_mem hlast]; omega
      · rw [countRange_succ_of_not_mem hlast]; exact ih

private theorem exists_least_mem_in_range {B : Nat → Prop} (lo : Nat) :
    ∀ d, 1 ≤ countRange B lo d →
      ∃ b, lo < b ∧ b ≤ lo + d ∧ B b ∧ ∀ k, lo < k → k < b → ¬ B k
  | 0, h => by simp only [countRange] at h; omega
  | d + 1, h => by
    by_cases hprev : 1 ≤ countRange B lo d
    · rcases exists_least_mem_in_range lo d hprev with ⟨b, h1, h2, hBb, hmin⟩
      exact ⟨b, h1, by omega, hBb, hmin⟩
    · by_cases hB : B (lo + d + 1)
      · refine ⟨lo + d + 1, by omega, by omega, hB, ?_⟩
        intro k hk1 hk2 hBk
        have hpos : 1 ≤ countRange B lo d := countRange_pos_of_mem d k hk1 (by omega) hBk
        exact hprev hpos
      · rw [countRange_succ_of_not_mem hB] at h
        exact False.elim (hprev h)

private theorem exists_least_le {P : Nat → Prop} :
    ∀ bound, (∃ x, x ≤ bound ∧ P x) → ∃ x, x ≤ bound ∧ P x ∧ ∀ y, y < x → ¬ P y
  | 0, ⟨x, hle, hPx⟩ => by
    have hx0 : x = 0 := by omega
    rw [hx0] at hPx
    exact ⟨0, Nat.le_refl 0, hPx, fun y hy => by omega⟩
  | bound + 1, h => by
    by_cases hprev : ∃ x, x ≤ bound ∧ P x
    · rcases exists_least_le bound hprev with ⟨x, hle, hPx, hmin⟩
      exact ⟨x, by omega, hPx, hmin⟩
    · rcases h with ⟨x, hle, hPx⟩
      have hxeq : x = bound + 1 := by
        by_cases hlt : x ≤ bound
        · exfalso; exact hprev ⟨x, hlt, hPx⟩
        · omega
      rw [hxeq] at hPx
      refine ⟨bound + 1, Nat.le_refl _, hPx, ?_⟩
      intro y hy hPy
      exact hprev ⟨y, by omega, hPy⟩

private theorem exists_largest_le {A : Nat → Prop} (hA0 : A 0) :
    ∀ n, ∃ a, a ≤ n ∧ A a ∧ ∀ k, a < k → k ≤ n → ¬ A k
  | 0 => ⟨0, Nat.le_refl 0, hA0, fun k h1 h2 => by omega⟩
  | n + 1 => by
    by_cases hA : A (n + 1)
    · exact ⟨n + 1, Nat.le_refl _, hA, fun k h1 h2 => by omega⟩
    · rcases exists_largest_le hA0 n with ⟨a, hle, hAa, hmax⟩
      refine ⟨a, by omega, hAa, ?_⟩
      intro k h1 h2
      by_cases hkeq : k = n + 1
      · rw [hkeq]; exact hA
      · exact hmax k h1 (by omega)

private theorem countSet_diff_add {B T : Nat → Prop} :
    ∀ m, (∀ x, 1 ≤ x → x ≤ m → T x → B x) →
      countSet (fun x => B x ∧ ¬ T x) m + countSet T m = countSet B m
  | 0, _ => rfl
  | m + 1, hsub => by
    have ih := countSet_diff_add m (fun x hx1 hx2 => hsub x hx1 (by omega))
    by_cases hT : T (m + 1)
    · have hB : B (m + 1) := hsub (m + 1) (by omega) (by omega) hT
      have hnot : ¬ (B (m + 1) ∧ ¬ T (m + 1)) := fun h => h.2 hT
      rw [countSet_succ_of_not_mem hnot, countSet_succ_of_mem hT, countSet_succ_of_mem hB]
      omega
    · rw [countSet_succ_of_not_mem hT]
      by_cases hB : B (m + 1)
      · have hBT : B (m + 1) ∧ ¬ T (m + 1) := ⟨hB, hT⟩
        rw [countSet_succ_of_mem hBT, countSet_succ_of_mem hB]
        omega
      · have hnot : ¬ (B (m + 1) ∧ ¬ T (m + 1)) := fun h => hB h.1
        rw [countSet_succ_of_not_mem hnot, countSet_succ_of_not_mem hB]
        exact ih

private theorem countRange_union_shift {A T : Nat → Prop} (a0 : Nat) :
    ∀ d, (∀ k, 1 ≤ k → k ≤ d → T k → ¬ A (a0 + k)) →
      countRange (fun x => A x ∨ (a0 < x ∧ T (x - a0))) a0 d =
        countRange A a0 d + countSet T d
  | 0, _ => by simp only [countRange, countSet_zero, Nat.add_zero]
  | d + 1, hdisj => by
    have ih := countRange_union_shift a0 d (fun k hk1 hk2 => hdisj k hk1 (by omega))
    have hsub_eq : a0 + d + 1 - a0 = d + 1 := by omega
    by_cases hT : T (d + 1)
    · have hnotA : ¬ A (a0 + d + 1) := by
        have h1 := hdisj (d + 1) (by omega) (by omega) hT
        have heq : a0 + (d + 1) = a0 + d + 1 := by omega
        rw [heq] at h1
        exact h1
      have hAp : A (a0 + d + 1) ∨ (a0 < a0 + d + 1 ∧ T (a0 + d + 1 - a0)) :=
        Or.inr ⟨by omega, by rw [hsub_eq]; exact hT⟩
      rw [countRange_succ_of_mem hAp, countRange_succ_of_not_mem hnotA,
          countSet_succ_of_mem hT, ih]
      omega
    · rw [countSet_succ_of_not_mem hT]
      by_cases hA : A (a0 + d + 1)
      · have hAp : A (a0 + d + 1) ∨ (a0 < a0 + d + 1 ∧ T (a0 + d + 1 - a0)) := Or.inl hA
        rw [countRange_succ_of_mem hAp, countRange_succ_of_mem hA, ih]
        omega
      · have hnotAp : ¬ (A (a0 + d + 1) ∨ (a0 < a0 + d + 1 ∧ T (a0 + d + 1 - a0))) := by
          intro h
          rcases h with h1 | ⟨_, h2⟩
          · exact hA h1
          · rw [hsub_eq] at h2; exact hT h2
        rw [countRange_succ_of_not_mem hnotAp, countRange_succ_of_not_mem hA, ih]

private theorem countSet_union_shift {A T : Nat → Prop} (a0 m : Nat)
    (hdisj : ∀ k, 1 ≤ k → k ≤ m - a0 → T k → ¬ A (a0 + k)) :
    countSet (fun x => A x ∨ (a0 < x ∧ T (x - a0))) m =
      countSet A m + countSet T (m - a0) := by
  by_cases hle : m ≤ a0
  · have hsub0 : m - a0 = 0 := by omega
    rw [hsub0, countSet_zero, Nat.add_zero]
    apply countSet_congr m
    intro x hx1 hx2
    constructor
    · intro h
      rcases h with hA | ⟨hlt, _⟩
      · exact hA
      · omega
    · intro hA; exact Or.inl hA
  · have hsplit : m = a0 + (m - a0) := by omega
    have hlow : countSet (fun x => A x ∨ (a0 < x ∧ T (x - a0))) a0 = countSet A a0 := by
      apply countSet_congr a0
      intro x hx1 hx2
      constructor
      · intro h
        rcases h with hA | ⟨hlt, _⟩
        · exact hA
        · omega
      · intro hA; exact Or.inl hA
    have hhigh := countRange_union_shift a0 (m - a0) hdisj
    have h1 := countSet_add (fun x => A x ∨ (a0 < x ∧ T (x - a0))) a0 (m - a0)
    have h2 := countSet_add A a0 (m - a0)
    rw [← hsplit] at h1 h2
    omega

/-! ## Dyson's Minimal-Triple Transform (1945) -/

private def IsDysonPair (A B : Nat → Prop) (n a c : Nat) : Prop :=
  A a ∧ a ≤ n ∧ B c ∧ 1 ≤ c ∧ c ≤ n ∧ (c + a ≤ n → ¬ A (c + a))

private def HasDysonPartner (A B : Nat → Prop) (n a : Nat) : Prop :=
  ∃ c, IsDysonPair A B n a c

private def DysonT (A B : Nat → Prop) (n a0 : Nat) (c : Nat) : Prop :=
  B c ∧ 1 ≤ c ∧ c ≤ n ∧ (c + a0 ≤ n → ¬ A (c + a0))

private def DysonA (A B : Nat → Prop) (n a0 : Nat) (x : Nat) : Prop :=
  A x ∨ (a0 < x ∧ DysonT A B n a0 (x - a0))

private def DysonB (A B : Nat → Prop) (n a0 : Nat) (x : Nat) : Prop :=
  B x ∧ ¬ DysonT A B n a0 x

private theorem exists_minimal_dyson_a0 {A B : Nat → Prop} {n : Nat}
    (hA0 : A 0) (hBn : 1 ≤ countSet B n) :
    ∃ a0, a0 ≤ n ∧ HasDysonPartner A B n a0 ∧ ∀ a, a < a0 → ¬ HasDysonPartner A B n a := by
  rcases exists_mem_of_countSet_pos n hBn with ⟨c, hc1, hcn, hBc⟩
  rcases exists_largest_le hA0 n with ⟨a, han, hAa, hmax⟩
  have hex : ∃ x, x ≤ n ∧ HasDysonPartner A B n x := by
    refine ⟨a, han, c, hAa, han, hBc, hc1, hcn, ?_⟩
    intro hle
    exact hmax (c + a) (by omega) hle
  exact exists_least_le n hex

/--
Dyson's shift-inclusion lemma: by minimality of `a0`, whenever `c ∈ B` satisfies
`1 ≤ c ≤ m ≤ n` and `m - c < a0`, translating `A ∩ [0, m - c]` by `c` lands inside
`A ∩ [c, m]`, yielding `A(m) ≥ A(m - c) + 1 + A(c - 1)`.
-/
private theorem dyson_shift_lower_bound {A B : Nat → Prop} {n a0 m c : Nat}
    (hA0 : A 0) (ha0_le : a0 ≤ n)
    (hmin : ∀ a, a < a0 → ¬ HasDysonPartner A B n a)
    (hBc : B c) (hc1 : 1 ≤ c) (hcm : c ≤ m) (hmn : m ≤ n) (hlt : m - c < a0) :
    countSet A (m - c) + 1 + countSet A (c - 1) ≤ countSet A m := by
  have hadd : ∀ a, A a → a ≤ m - c → A (c + a) := by
    intro a hAa hale
    by_cases hmem : A (c + a)
    · exact hmem
    · exfalso
      exact hmin a (by omega) ⟨c, hAa, by omega, hBc, hc1, by omega, fun _ => hmem⟩
  have hAc : A c := by
    have h0 := hadd 0 hA0 (by omega)
    rw [Nat.add_zero] at h0
    exact h0
  have hpred : c = (c - 1) + 1 := by omega
  have hAc' : A ((c - 1) + 1) := by rw [← hpred]; exact hAc
  have hc_step : countSet A c = countSet A (c - 1) + 1 := by
    have h := countSet_succ_of_mem hAc'
    rw [← hpred] at h
    exact h
  have hshift : countSet A (m - c) ≤ countRange A c (m - c) := by
    apply countRange_ge_countSet_shift
    intro a _ hale hAa
    exact hadd a hAa hale
  have hsplit : m = c + (m - c) := by omega
  have hadd_m := countSet_add A c (m - c)
  rw [← hsplit] at hadd_m
  omega

/--
Below the minimal Dyson element `a0`, `A` alone already carries the full density bound:
`p * z ≤ q * A(z)` for every `z < a0`.
-/
private theorem dyson_A_ge_below_a0 {A B : Nat → Prop} {n p q a0 : Nat}
    (hA0 : A 0) (hpq : p ≤ q) (ha0_le : a0 ≤ n)
    (hdens : ∀ m, 1 ≤ m → m ≤ n → p * m ≤ q * (countSet A m + countSet B m))
    (hmin : ∀ a, a < a0 → ¬ HasDysonPartner A B n a) :
    ∀ bound z, z ≤ bound → z < a0 → p * z ≤ q * countSet A z
  | 0, z, hle, _ => by
    have hz0 : z = 0 := by omega
    rw [hz0, Nat.mul_zero]
    exact Nat.zero_le _
  | bound + 1, z, hle, hz_lt => by
    by_cases hz0 : z = 0
    · rw [hz0, Nat.mul_zero]
      exact Nat.zero_le _
    · by_cases hBz : countSet B z = 0
      · have h := hdens z (by omega) (by omega)
        rw [hBz, Nat.add_zero] at h
        exact h
      · rcases exists_mem_of_countSet_pos (A := B) z (by omega) with ⟨c, hc1, hcz, hBc⟩
        have hmc := dyson_shift_lower_bound hA0 ha0_le hmin hBc hc1 hcz (by omega) (by omega)
        have ih1 := dyson_A_ge_below_a0 hA0 hpq ha0_le hdens hmin bound (z - c) (by omega) (by omega)
        have ih2 := dyson_A_ge_below_a0 hA0 hpq ha0_le hdens hmin bound (c - 1) (by omega) (by omega)
        have hmul : q * (countSet A (z - c) + 1 + countSet A (c - 1)) ≤ q * countSet A z :=
          Nat.mul_le_mul (Nat.le_refl q) hmc
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul
        have hz_split : z = (z - c) + 1 + (c - 1) := by omega
        have hpz : p * z = p * (z - c) + p + p * (c - 1) := by
          have h1 : p * ((z - c) + 1 + (c - 1)) = p * (z - c) + p * 1 + p * (c - 1) := by
            rw [Nat.mul_add, Nat.mul_add]
          rw [← hz_split, Nat.mul_one] at h1
          exact h1
        omega

/-- Sumset monotonicity under the Dyson transform on `[0, n]`: `(A' + B') ∩ [0, n] ⊆ A + B`. -/
private theorem dyson_sumset_sub {A B : Nat → Prop} {n a0 x : Nat}
    (hAa0 : A a0) (hxn : x ≤ n)
    (hx : Sumset (DysonA A B n a0) (DysonB A B n a0) x) :
    Sumset A B x := by
  rcases hx with ⟨u, v, hu, hv, huv⟩
  rcases hu with hAu | ⟨hu_gt, hTu⟩
  · exact ⟨u, v, hAu, hv.1, huv⟩
  · rcases hTu with ⟨hBc, hc1, hcn, _⟩
    by_cases hv0 : v = 0
    · exact ⟨a0, u - a0, hAa0, hBc, by omega⟩
    · have hAv : A (v + a0) := by
        by_cases h : A (v + a0)
        · exact h
        · exfalso
          exact hv.2 ⟨hv.1, by omega, by omega, fun _ => h⟩
      exact ⟨v + a0, u - a0, hAv, hBc, by omega⟩

/-- Preservation of the rank-1 density lower bound under the minimal Dyson transform. -/
private theorem dyson_preserve_density {A B : Nat → Prop} {n p q a0 : Nat}
    (hA0 : A 0) (hpq : p ≤ q) (ha0_le : a0 ≤ n)
    (hdens : ∀ m, 1 ≤ m → m ≤ n → p * m ≤ q * (countSet A m + countSet B m))
    (hmin : ∀ a, a < a0 → ¬ HasDysonPartner A B n a) :
    ∀ m, 1 ≤ m → m ≤ n →
      p * m ≤ q * (countSet (DysonA A B n a0) m + countSet (DysonB A B n a0) m) := by
  intro m hm1 hmn
  have hT_sub : ∀ x, 1 ≤ x → x ≤ m → DysonT A B n a0 x → B x :=
    fun _ _ _ hT => hT.1
  have hB_id : countSet (DysonB A B n a0) m + countSet (DysonT A B n a0) m = countSet B m :=
    countSet_diff_add m hT_sub
  have hdisj : ∀ k, 1 ≤ k → k ≤ m - a0 → DysonT A B n a0 k → ¬ A (a0 + k) := by
    intro k hk1 hk2 hTk
    have h1 := hTk.2.2.2 (by omega)
    have heq : k + a0 = a0 + k := by omega
    rw [heq] at h1
    exact h1
  have hA_id : countSet (DysonA A B n a0) m =
      countSet A m + countSet (DysonT A B n a0) (m - a0) :=
    countSet_union_shift a0 m hdisj
  have hT_le : countSet (DysonT A B n a0) (m - a0) ≤ countSet (DysonT A B n a0) m :=
    countSet_mono_le (DysonT A B n a0) (by omega)
  by_cases hTeq : countSet (DysonT A B n a0) m = countSet (DysonT A B n a0) (m - a0)
  · have hsum_eq : countSet (DysonA A B n a0) m + countSet (DysonB A B n a0) m =
        countSet A m + countSet B m := by omega
    rw [hsum_eq]
    exact hdens m hm1 hmn
  · have hsplit_m : m = (m - a0) + (m - (m - a0)) := by omega
    have hT_split := countSet_add (DysonT A B n a0) (m - a0) (m - (m - a0))
    rw [← hsplit_m] at hT_split
    have hB_split := countSet_add B (m - a0) (m - (m - a0))
    rw [← hsplit_m] at hB_split
    have hR_le : countRange (DysonT A B n a0) (m - a0) (m - (m - a0)) ≤
        countRange B (m - a0) (m - (m - a0)) :=
      countRange_mono_set (m - a0) (m - (m - a0)) (fun _ _ _ hT => hT.1)
    have hRB_pos : 1 ≤ countRange B (m - a0) (m - (m - a0)) := by omega
    rcases exists_least_mem_in_range (m - a0) (m - (m - a0)) hRB_pos with
      ⟨b, hb_gt, hb_le, hBb, hb_min⟩
    have hbm_split : b - 1 = (m - a0) + (b - 1 - (m - a0)) := by omega
    have hB_b := countSet_add B (m - a0) (b - 1 - (m - a0))
    rw [← hbm_split] at hB_b
    have hB_zero : countRange B (m - a0) (b - 1 - (m - a0)) = 0 :=
      countRange_zero_of_all_not_mem (fun k hk1 hk2 => hb_min k hk1 (by omega))
    have hB_eq : countSet B (b - 1) = countSet B (m - a0) := by omega
    have hmc := dyson_shift_lower_bound hA0 ha0_le hmin hBb (by omega) (by omega) hmn (by omega)
    have hcomb : countSet A (m - b) + 1 + (countSet A (b - 1) + countSet B (b - 1)) ≤
        countSet (DysonA A B n a0) m + countSet (DysonB A B n a0) m := by omega
    have hmul : q * (countSet A (m - b) + 1 + (countSet A (b - 1) + countSet B (b - 1))) ≤
        q * (countSet (DysonA A B n a0) m + countSet (DysonB A B n a0) m) :=
      Nat.mul_le_mul (Nat.le_refl q) hcomb
    rw [Nat.mul_add q (countSet A (m - b) + 1), Nat.mul_add q (countSet A (m - b)) 1,
        Nat.mul_one] at hmul
    have h1 : p * (m - b) ≤ q * countSet A (m - b) :=
      dyson_A_ge_below_a0 hA0 hpq ha0_le hdens hmin (m - b) (m - b) (Nat.le_refl _) (by omega)
    have h3 : p * (b - 1) ≤ q * (countSet A (b - 1) + countSet B (b - 1)) := by
      by_cases hb1 : b = 1
      · have hb0 : b - 1 = 0 := by omega
        rw [hb0, Nat.mul_zero]
        exact Nat.zero_le _
      · exact hdens (b - 1) (by omega) (by omega)
    have hm_split : m = (m - b) + 1 + (b - 1) := by omega
    have hpm : p * m = p * (m - b) + p + p * (b - 1) := by
      have h := Nat.mul_add p ((m - b) + 1) (b - 1)
      rw [Nat.mul_add p (m - b) 1, Nat.mul_one] at h
      rw [← hm_split] at h
      exact h
    omega

/-! ## Finite Mann–Dyson Theorem & Henry Mann's 1942 `α + β` Theorem -/

private theorem mann_finite_aux (n p q : Nat) (hpq : p ≤ q) :
    ∀ bound (A B : Nat → Prop),
      A 0 → B 0 → countSet B n ≤ bound →
      (∀ m, 1 ≤ m → m ≤ n → p * m ≤ q * (countSet A m + countSet B m)) →
      p * n ≤ q * countSet (Sumset A B) n
  | 0, A, B, hA0, hB0, hBn, hdens => by
    by_cases hn0 : n = 0
    · rw [hn0, Nat.mul_zero]; exact Nat.zero_le _
    · have hBn0 : countSet B n = 0 := by omega
      have h1 := hdens n (by omega) (Nat.le_refl n)
      rw [hBn0, Nat.add_zero] at h1
      have hsub : countSet A n ≤ countSet (Sumset A B) n :=
        countSet_mono_set n (fun x _ _ hAx => ⟨x, 0, hAx, hB0, by omega⟩)
      have hmul : q * countSet A n ≤ q * countSet (Sumset A B) n :=
        Nat.mul_le_mul (Nat.le_refl q) hsub
      omega
  | bound + 1, A, B, hA0, hB0, hBn, hdens => by
    by_cases hn0 : n = 0
    · rw [hn0, Nat.mul_zero]; exact Nat.zero_le _
    · by_cases hB0_cnt : countSet B n = 0
      · have h1 := hdens n (by omega) (Nat.le_refl n)
        rw [hB0_cnt, Nat.add_zero] at h1
        have hsub : countSet A n ≤ countSet (Sumset A B) n :=
          countSet_mono_set n (fun x _ _ hAx => ⟨x, 0, hAx, hB0, by omega⟩)
        have hmul : q * countSet A n ≤ q * countSet (Sumset A B) n :=
          Nat.mul_le_mul (Nat.le_refl q) hsub
        omega
      · rcases exists_minimal_dyson_a0 hA0 (by omega : 1 ≤ countSet B n) with
          ⟨a0, ha0_le, ⟨c0, hpair⟩, hmin⟩
        rcases hpair with ⟨hAa0, _, hBc0, hc0_1, hc0_n, hc0_not⟩
        have hAp0 : DysonA A B n a0 0 := Or.inl hA0
        have hBp0 : DysonB A B n a0 0 := ⟨hB0, fun hT => by have := hT.2.1; omega⟩
        have hT_pos : 1 ≤ countSet (DysonT A B n a0) n :=
          countSet_pos_of_mem hc0_1 hc0_n ⟨hBc0, hc0_1, hc0_n, hc0_not⟩
        have hB_diff : countSet (DysonB A B n a0) n + countSet (DysonT A B n a0) n =
            countSet B n :=
          countSet_diff_add n (fun _ _ _ hT => hT.1)
        have hBp_le : countSet (DysonB A B n a0) n ≤ bound := by omega
        have hdens' := dyson_preserve_density hA0 hpq ha0_le hdens hmin
        have ih := mann_finite_aux n p q hpq bound (DysonA A B n a0) (DysonB A B n a0)
          hAp0 hBp0 hBp_le hdens'
        have hsum_le : countSet (Sumset (DysonA A B n a0) (DysonB A B n a0)) n ≤
            countSet (Sumset A B) n :=
          countSet_mono_set n (fun x _ hxn hx => dyson_sumset_sub hAa0 hxn hx)
        have hmul : q * countSet (Sumset (DysonA A B n a0) (DysonB A B n a0)) n ≤
            q * countSet (Sumset A B) n :=
          Nat.mul_le_mul (Nat.le_refl q) hsum_le
        omega

/--
**Mann–Dyson Finite Theorem (1942 / 1945)**:
for arbitrary sets `A B : Nat → Prop` with `0 ∈ A` and `0 ∈ B`, if `p ≤ q` and
`p * m ≤ q * (A(m) + B(m))` holds for every `1 ≤ m ≤ n`, then
`p * n ≤ q * (A + B)(n)`.
-/
theorem mann_finite {A B : Nat → Prop} {n p q : Nat}
    (hA0 : A 0) (hB0 : B 0) (hpq : p ≤ q)
    (hdens : ∀ m, 1 ≤ m → m ≤ n → p * m ≤ q * (countSet A m + countSet B m)) :
    p * n ≤ q * countSet (Sumset A B) n :=
  mann_finite_aux n p q hpq (countSet B n) A B hA0 hB0 (Nat.le_refl _) hdens

/--
**Henry Mann's `α + β` Theorem (1942)** in exact rational form:
if `0 ∈ A`, `0 ∈ B`, `σ(A) ≥ pA / qA`, and `σ(B) ≥ pB / qB`, then
`σ(A + B) ≥ min(1, pA / qA + pB / qB)`.
-/
theorem mann_density_ineq {A B : Nat → Prop} {pA qA pB qB : Nat}
    (hA0 : A 0) (hB0 : B 0)
    (hA : HasSchnirelmannDensity A pA qA)
    (hB : HasSchnirelmannDensity B pB qB) :
    HasSchnirelmannDensity (Sumset A B) (min (qA * qB) (pA * qB + qA * pB)) (qA * qB) := by
  have hqA : 0 < qA := hA.1
  have hqB : 0 < qB := hB.1
  have hqAB : 0 < qA * qB := by
    have h1 : 1 * 1 ≤ qA * qB := Nat.mul_le_mul hqA hqB
    omega
  have hmin_le : min (qA * qB) (pA * qB + qA * pB) ≤ qA * qB :=
    Nat.min_le_left (qA * qB) (pA * qB + qA * pB)
  refine ⟨hqAB, hmin_le, ?_⟩
  intro n _
  apply mann_finite hA0 hB0 hmin_le
  intro m hm1 _
  have hAm : pA * m ≤ qA * countSet A m := hA.2.2 m hm1
  have hBm : pB * m ≤ qB * countSet B m := hB.2.2 m hm1
  have h1 : qB * (pA * m) ≤ qB * (qA * countSet A m) :=
    Nat.mul_le_mul (Nat.le_refl qB) hAm
  have h2 : qA * (pB * m) ≤ qA * (qB * countSet B m) :=
    Nat.mul_le_mul (Nat.le_refl qA) hBm
  have hl1 : qB * (pA * m) = pA * qB * m := by
    rw [← Nat.mul_assoc, Nat.mul_comm qB pA]
  have hl2 : qA * (pB * m) = qA * pB * m := by
    rw [← Nat.mul_assoc]
  have hr1 : qB * (qA * countSet A m) = qA * qB * countSet A m := by
    rw [← Nat.mul_assoc, Nat.mul_comm qB qA]
  have hr2 : qA * (qB * countSet B m) = qA * qB * countSet B m := by
    rw [← Nat.mul_assoc]
  rw [hl1, hr1] at h1
  rw [hl2, hr2] at h2
  have hsum : (pA * qB + qA * pB) * m ≤ qA * qB * (countSet A m + countSet B m) := by
    rw [Nat.add_mul, Nat.mul_add]
    omega
  have hmin_mul : min (qA * qB) (pA * qB + qA * pB) * m ≤ (pA * qB + qA * pB) * m :=
    Nat.mul_le_mul (Nat.min_le_right (qA * qB) (pA * qB + qA * pB)) (Nat.le_refl m)
  omega

/-- Equal-denominator form of Mann's `α + β` Theorem: `σ(A + B) ≥ min(q, p1 + p2) / q`. -/
theorem mann_density_same_denom {A B : Nat → Prop} {p1 p2 q : Nat}
    (hA0 : A 0) (hB0 : B 0)
    (hA : HasSchnirelmannDensity A p1 q)
    (hB : HasSchnirelmannDensity B p2 q) :
    HasSchnirelmannDensity (Sumset A B) (min q (p1 + p2)) q := by
  have hmin_le : min q (p1 + p2) ≤ q := Nat.min_le_left q (p1 + p2)
  refine ⟨hA.1, hmin_le, ?_⟩
  intro n _
  apply mann_finite hA0 hB0 hmin_le
  intro m hm1 _
  have hAm : p1 * m ≤ q * countSet A m := hA.2.2 m hm1
  have hBm : p2 * m ≤ q * countSet B m := hB.2.2 m hm1
  have hsum : (p1 + p2) * m ≤ q * (countSet A m + countSet B m) := by
    rw [Nat.add_mul, Nat.mul_add]
    omega
  have hmin_mul : min q (p1 + p2) * m ≤ (p1 + p2) * m :=
    Nat.mul_le_mul (Nat.min_le_right q (p1 + p2)) (Nat.le_refl m)
  omega

/-! ## Linear Density Amplification, Sharp Additive Basis & Goldbach–Mann Bridge -/

/--
Linear iterated density amplification (via Mann's Theorem):
if `0 ∈ A` and `σ(A) ≥ p / q`, then `σ(kA) ≥ min(1, k * p / q)` for all `k ≥ 1`.
-/
theorem mann_iterSumset_density {A : Nat → Prop} {p q : Nat}
    (hA0 : A 0) (hA : HasSchnirelmannDensity A p q) :
    ∀ k, 1 ≤ k → HasSchnirelmannDensity (IterSumset k A) (min q (k * p)) q
  | 0, hk => by omega
  | 1, _ => by
    have hmin_eq : min q (1 * p) = p := by
      rw [Nat.one_mul]
      exact Nat.min_eq_right hA.2.1
    rw [hmin_eq]
    refine ⟨hA.1, hA.2.1, ?_⟩
    intro m hm
    have hcnt : countSet A m ≤ countSet (IterSumset 1 A) m :=
      countSet_mono_set m (fun x _ _ hAx => ⟨x, 0, hAx, rfl, by omega⟩)
    have hAm := hA.2.2 m hm
    have hmul : q * countSet A m ≤ q * countSet (IterSumset 1 A) m :=
      Nat.mul_le_mul (Nat.le_refl q) hcnt
    omega
  | k + 2, _ => by
    have ih := mann_iterSumset_density hA0 hA (k + 1) (by omega)
    have hstep := mann_density_same_denom hA0 (iterSumset_zero hA0 (k + 1)) hA ih
    have hkp : (k + 2) * p = p + (k + 1) * p := by
      have h1 : (k + 2) * p = (k + 1 + 1) * p := rfl
      rw [h1, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hmin_eq : min q (p + min q ((k + 1) * p)) = min q ((k + 2) * p) := by
      by_cases hle : q ≤ (k + 1) * p
      · rw [Nat.min_eq_left hle]
        have h1 : q ≤ p + q := by omega
        have h2 : q ≤ (k + 2) * p := by omega
        rw [Nat.min_eq_left h1, Nat.min_eq_left h2]
      · have hlt : (k + 1) * p ≤ q := by omega
        rw [Nat.min_eq_right hlt, hkp]
    rw [hmin_eq] at hstep
    exact hstep

/-- Any set containing `0` with Schnirelmann density `1` contains every natural number. -/
theorem all_mem_of_density_one {S : Nat → Prop} {q : Nat}
    (hS0 : S 0) (hS : HasSchnirelmannDensity S q q) : ∀ n, S n := by
  intro n
  by_cases hn0 : n = 0
  · rw [hn0]; exact hS0
  · by_cases hSn : S n
    · exact hSn
    · exfalso
      have hq : 0 < q := hS.1
      have h1 : q * n ≤ q * countSet S n := hS.2.2 n (by omega)
      have hpred : n = (n - 1) + 1 := by omega
      have hnot : ¬ S ((n - 1) + 1) := by rw [← hpred]; exact hSn
      have hstep : countSet S n = countSet S (n - 1) := by
        have h := countSet_succ_of_not_mem hnot
        rw [← hpred] at h
        exact h
      have hle : countSet S (n - 1) ≤ n - 1 := countSet_le S (n - 1)
      have hlt : countSet S n + 1 ≤ n := by omega
      have hmul : q * (countSet S n + 1) ≤ q * n := Nat.mul_le_mul (Nat.le_refl q) hlt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega

/--
**Mann's Sharp Additive Basis Theorem (1942)**:
every set `A` with `0 ∈ A` and positive Schnirelmann density `σ(A) ≥ p / q > 0`
is an additive basis of order at most `⌈q / p⌉ = (q + p - 1) / p`.
-/
theorem mann_basis_theorem {A : Nat → Prop} {p q : Nat}
    (hA0 : A 0) (hp : 1 ≤ p) (hA : HasSchnirelmannDensity A p q) :
    ∀ n, IterSumset ((q + p - 1) / p) A n := by
  have hq : 0 < q := hA.1
  have hdm : p * ((q + p - 1) / p) + (q + p - 1) % p = q + p - 1 :=
    Nat.div_add_mod (q + p - 1) p
  have hmod : (q + p - 1) % p < p := Nat.mod_lt (q + p - 1) (by omega)
  have hkp_ge : q ≤ ((q + p - 1) / p) * p := by
    rw [Nat.mul_comm]
    omega
  have hk_pos : 1 ≤ (q + p - 1) / p := by
    by_cases hk0 : (q + p - 1) / p = 0
    · rw [hk0, Nat.zero_mul] at hkp_ge; omega
    · exact Nat.pos_of_ne_zero hk0
  have hd := mann_iterSumset_density hA0 hA ((q + p - 1) / p) hk_pos
  rw [Nat.min_eq_left hkp_ge] at hd
  exact all_mem_of_density_one (iterSumset_zero hA0 _) hd

/--
**Sharp Goldbach–Mann Bridge Theorem**:
if `TwoPrimeSet = {0, 1} ∪ P ∪ (P + P)` has positive Schnirelmann density `p / q > 0`,
then every integer `n ≥ 2` is a sum of at most `2 * ((q + p - 1) / p) + 1` primes.
-/
theorem mann_goldbach_bridge {p q : Nat}
    (hp : 1 ≤ p) (hdens : HasSchnirelmannDensity TwoPrimeSet p q) :
    ∀ n, 2 ≤ n → IsSumOfAtMostPrimes (2 * ((q + p - 1) / p) + 1) n :=
  goldbach_of_twoPrimeSet_basis (mann_basis_theorem twoPrimeSet_zero hp hdens)

/--
Unit-density corollary (`σ(TwoPrimeSet) ≥ 1 / q`):
every integer `n ≥ 2` is a sum of at most `2 * q + 1` primes,
cutting Schnirelmann's `4 * q + 1` bound in half.
-/
theorem mann_goldbach_bridge_unit {q : Nat}
    (hdens : HasSchnirelmannDensity TwoPrimeSet 1 q) :
    ∀ n, 2 ≤ n → IsSumOfAtMostPrimes (2 * q + 1) n := by
  have h := mann_goldbach_bridge (by omega : 1 ≤ 1) hdens
  have hdiv : (q + 1 - 1) / 1 = q := by omega
  rw [hdiv] at h
  exact h

end Goldbach
