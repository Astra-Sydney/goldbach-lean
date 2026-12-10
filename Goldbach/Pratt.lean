import Goldbach.PrimeTheory

/-!
# Euclid's Lemma, Lucas's Primality Theorem & Formal Pratt Certificates

Proves from first principles in pure Lean 4 (zero external dependencies):
1. `prime_dvd_mul` — Euclid's Lemma (`IsPrime p → p ∣ a * b → p ∣ a ∨ p ∣ b`)
   via pure `Nat` well-ordering without integers or Bézout's identity.
2. `pigeonhole` — Finite Pigeonhole Principle.
3. `lucas_primality` — Lucas's Converse of Fermat's Little Theorem (1876).
4. `powMod` — Fast `O(log e)` binary modular exponentiation with soundness `powMod_eq`.
5. `PrattCert` / `PrattCert.sound` — Recursive Pratt Primality Certificates (1975),
   enabling Lean 4's kernel to certify 18–20+ digit primes in milliseconds.
-/

namespace Goldbach

/-! ## Divisibility & Euclid's Lemma -/

theorem dvd_of_dvd_add_left {d a b : Nat} (h1 : d ∣ a) (h2 : d ∣ a + b) : d ∣ b := by
  rcases h1 with ⟨x, hx⟩
  rcases h2 with ⟨y, hy⟩
  by_cases hd0 : d = 0
  · rw [hd0, Nat.zero_mul] at hx hy
    exact ⟨0, by omega⟩
  · have hxy : x ≤ y := by
      by_cases hle : x ≤ y
      · exact hle
      · exfalso
        have hstep : d * (y + 1) ≤ d * x := Nat.mul_le_mul (Nat.le_refl d) (by omega)
        rw [Nat.mul_succ] at hstep
        omega
    refine ⟨y - x, ?_⟩
    have hsplit : y = x + (y - x) := by omega
    have hmul : d * y = d * x + d * (y - x) := by
      have h3 : d * (x + (y - x)) = d * x + d * (y - x) := Nat.mul_add d x (y - x)
      rw [← hsplit] at h3
      exact h3
    omega

private theorem prime_dvd_mul_aux {p b : Nat} (hp : IsPrime p) (hnb : ¬ (p ∣ b)) :
    ∀ bound a, a ≤ bound → p ∣ a * b → p ∣ a
  | 0, a, hle, _ => by
    have ha0 : a = 0 := by omega
    rw [ha0]
    exact ⟨0, rfl⟩
  | bound + 1, a, hle, hdvd => by
    by_cases ha0 : a = 0
    · rw [ha0]
      exact ⟨0, rfl⟩
    · by_cases hap : p ≤ a
      · have hsplit : a * b = p * b + (a - p) * b := by
          have h1 : (p + (a - p)) * b = p * b + (a - p) * b := Nat.add_mul p (a - p) b
          have h2 : p + (a - p) = a := by omega
          rw [h2] at h1
          exact h1
        have hpb : p ∣ p * b := ⟨b, rfl⟩
        have hdvd' : p ∣ (a - p) * b := by
          rw [hsplit] at hdvd
          exact dvd_of_dvd_add_left hpb hdvd
        have hp2 : 2 ≤ p := hp.1
        have hrec : p ∣ (a - p) := prime_dvd_mul_aux hp hnb bound (a - p) (by omega) hdvd'
        have hsum : a = p + (a - p) := by omega
        rw [hsum]
        exact Nat.dvd_add ⟨1, (Nat.mul_one p).symm⟩ hrec
      · have ha_pos : 0 < a := by omega
        have hrem_lt : p % a < a := Nat.mod_lt p ha_pos
        have hdiv : a * (p / a) + p % a = p := Nat.div_add_mod p a
        have hpb : p ∣ p * b := ⟨b, rfl⟩
        have hmul_eq : (a * b) * (p / a) + (p % a) * b = p * b := by
          have h1 : (a * (p / a) + p % a) * b = p * b := by rw [hdiv]
          rw [Nat.add_mul] at h1
          have h2 : a * (p / a) * b = (a * b) * (p / a) := by
            rw [Nat.mul_assoc, Nat.mul_comm (p / a) b, ← Nat.mul_assoc]
          rw [h2] at h1
          exact h1
        have hdvd_left : p ∣ (a * b) * (p / a) := Nat.dvd_trans hdvd ⟨p / a, rfl⟩
        have hdvd_rem : p ∣ (p % a) * b := by
          rw [← hmul_eq] at hpb
          exact dvd_of_dvd_add_left hdvd_left hpb
        have hp_dvd_rem : p ∣ p % a :=
          prime_dvd_mul_aux hp hnb bound (p % a) (by omega) hdvd_rem
        have hrem0 : p % a = 0 := by
          by_cases hz : p % a = 0
          · exact hz
          · exfalso
            have hle_rem : p ≤ p % a := Nat.le_of_dvd (by omega) hp_dvd_rem
            omega
        have ha_dvd_p : a ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hrem0
        rcases hp.2 a ha_dvd_p with ha1 | hap_eq
        · rw [ha1, Nat.one_mul] at hdvd
          exact absurd hdvd hnb
        · omega

/-- Euclid's Lemma: if a prime divides a product, it divides one of the factors. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hb : p ∣ b
  · exact Or.inr hb
  · exact Or.inl (prime_dvd_mul_aux hp hb a a (Nat.le_refl a) hdvd)

/-- If prime `p` divides `q ^ e` where `q` is prime, then `p = q`. -/
theorem prime_dvd_pow {p q e : Nat} (hp : IsPrime p) (hq : IsPrime q) (hdvd : p ∣ q ^ e) :
    p = q := by
  induction e with
  | zero =>
    rw [Nat.pow_zero] at hdvd
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hdvd
    have hp2 := hp.1
    omega
  | succ e ih =>
    rw [Nat.pow_succ] at hdvd
    rcases prime_dvd_mul hp hdvd with h1 | h2
    · exact ih h1
    · rcases hq.2 p h2 with h | h
      · have hp2 := hp.1
        omega
      · exact h

/-! ## Finite Pigeonhole Principle -/

/-- Finite Pigeonhole Principle: any map from `{0, ..., k}` into `{0, ..., k - 1}` has a collision. -/
theorem pigeonhole :
    ∀ k (f : Nat → Nat), (∀ i, i < k + 1 → f i < k) →
      ∃ i j, i < j ∧ j < k + 1 ∧ f i = f j
  | 0, f, hf => by
    have := hf 0 (by omega)
    omega
  | k + 1, f, hf => by
    by_cases hex : ∃ i, i < k + 1 ∧ f i = f (k + 1)
    · rcases hex with ⟨i, hilt, heq⟩
      exact ⟨i, k + 1, hilt, by omega, heq⟩
    · let g : Nat → Nat := fun i => if f i < f (k + 1) then f i else f i - 1
      have hg : ∀ i, i < k + 1 → g i < k := by
        intro i hi
        have hfi : f i < k + 1 := hf i (by omega)
        have hne : f i ≠ f (k + 1) := fun h => hex ⟨i, hi, h⟩
        have hfk : f (k + 1) < k + 1 := hf (k + 1) (by omega)
        show (if f i < f (k + 1) then f i else f i - 1) < k
        by_cases hlt : f i < f (k + 1)
        · rw [if_pos hlt]; omega
        · rw [if_neg hlt]; omega
      rcases pigeonhole k g hg with ⟨i, j, hij, hjk, hgeq⟩
      refine ⟨i, j, hij, by omega, ?_⟩
      have hnei : f i ≠ f (k + 1) := fun h => hex ⟨i, by omega, h⟩
      have hnej : f j ≠ f (k + 1) := fun h => hex ⟨j, hjk, h⟩
      change (if f i < f (k + 1) then f i else f i - 1) =
             (if f j < f (k + 1) then f j else f j - 1) at hgeq
      by_cases hi_lt : f i < f (k + 1) <;> by_cases hj_lt : f j < f (k + 1)
      · rw [if_pos hi_lt, if_pos hj_lt] at hgeq; exact hgeq
      · rw [if_pos hi_lt, if_neg hj_lt] at hgeq; omega
      · rw [if_neg hi_lt, if_pos hj_lt] at hgeq; omega
      · rw [if_neg hi_lt, if_neg hj_lt] at hgeq; omega

/-! ## Lucas's Primality Theorem (1876) -/

private theorem pow_mul_mod_eq_one {a d k n : Nat} (hn : 2 ≤ n) (h : a ^ d % n = 1) :
    a ^ (d * k) % n = 1 := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, Nat.pow_zero]
    exact Nat.mod_eq_of_lt (by omega)
  | succ k ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, h, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)

private theorem exists_min_pos_prop (P : Nat → Prop) :
    ∀ bound n, n ≤ bound → 0 < n → P n →
      ∃ d, 0 < d ∧ d ≤ n ∧ P d ∧ ∀ r, 0 < r → r < d → ¬ P r
  | 0, n, hle, hpos, _ => by omega
  | bound + 1, n, hle, hpos, hPn => by
    by_cases hex : ∃ r, 0 < r ∧ r < n ∧ P r
    · rcases hex with ⟨r, hrpos, hrlt, hPr⟩
      rcases exists_min_pos_prop P bound r (by omega) hrpos hPr with ⟨d, hdpos, hdle, hPd, hmin⟩
      exact ⟨d, hdpos, by omega, hPd, hmin⟩
    · refine ⟨n, hpos, Nat.le_refl n, hPn, ?_⟩
      intro r hrpos hrlt hPr
      exact hex ⟨r, hrpos, hrlt, hPr⟩

private theorem order_dvd_of_pow_mod_one {a d k n : Nat} (hn : 2 ≤ n)
    (hd_pos : 0 < d) (hd : a ^ d % n = 1)
    (hmin : ∀ r, 0 < r → r < d → a ^ r % n ≠ 1)
    (hk : a ^ k % n = 1) : d ∣ k := by
  have hdiv : d * (k / d) + k % d = k := Nat.div_add_mod k d
  have hrem_one : a ^ (k % d) % n = 1 := by
    have h1 : a ^ (d * (k / d) + k % d) % n = 1 := by
      rw [hdiv]
      exact hk
    rw [Nat.pow_add, Nat.mul_mod, pow_mul_mod_eq_one hn hd, Nat.one_mul, Nat.mod_mod] at h1
    exact h1
  have hrem_lt : k % d < d := Nat.mod_lt k hd_pos
  have hrem0 : k % d = 0 := by
    by_cases hz : k % d = 0
    · exact hz
    · exact absurd hrem_one (hmin (k % d) (by omega) hrem_lt)
  exact Nat.dvd_iff_mod_eq_zero.mpr hrem0

/--
Lucas's Converse of Fermat's Little Theorem (1876):
if `n ≥ 2`, `a ^ (n - 1) ≡ 1 (mod n)`, and for every prime `q ∣ (n - 1)` we have
`a ^ ((n - 1) / q) ≢ 1 (mod n)`, then `n` is prime.
-/
theorem lucas_primality {n a : Nat} (hn : 2 ≤ n)
    (hfermat : a ^ (n - 1) % n = 1)
    (hprim : ∀ q, IsPrime q → q ∣ (n - 1) → a ^ ((n - 1) / q) % n ≠ 1) :
    IsPrime n := by
  -- Step 1: find the multiplicative order d of a mod n
  rcases exists_min_pos_prop (fun r => a ^ r % n = 1) (n - 1) (n - 1)
      (Nat.le_refl (n - 1)) (by omega) hfermat with
    ⟨d, hd_pos, hd_le, hd_one, hd_min⟩
  -- Step 2: prove d = n - 1
  have hd_eq : d = n - 1 := by
    have hd_dvd : d ∣ (n - 1) := order_dvd_of_pow_mod_one hn hd_pos hd_one hd_min hfermat
    rcases hd_dvd with ⟨m, hm⟩
    have hm_pos : 0 < m := by
      by_cases hm0 : m = 0
      · rw [hm0, Nat.mul_zero] at hm
        omega
      · omega
    by_cases hm1 : m = 1
    · rw [hm1, Nat.mul_one] at hm
      exact hm.symm
    · exfalso
      rcases exists_prime_dvd (n := m) (by omega) with ⟨q, hq_prime, ⟨t, ht⟩⟩
      have hq_dvd : q ∣ (n - 1) := by
        refine ⟨d * t, ?_⟩
        rw [hm, ht]
        rw [← Nat.mul_assoc, Nat.mul_comm d q, Nat.mul_assoc]
      have hquot : (n - 1) / q = d * t := by
        have hq_pos : 0 < q := by
          have := hq_prime.1
          omega
        have hmul_eq : q * (d * t) = n - 1 := by
          rw [hm, ht, ← Nat.mul_assoc, Nat.mul_comm q d, Nat.mul_assoc]
        have hdiv_mod : q * ((n - 1) / q) + (n - 1) % q = n - 1 := Nat.div_add_mod (n - 1) q
        have hrem0 : (n - 1) % q = 0 := Nat.dvd_iff_mod_eq_zero.mp hq_dvd
        rw [hrem0, Nat.add_zero] at hdiv_mod
        have heq_mul : q * ((n - 1) / q) = q * (d * t) := by omega
        by_cases hlt : (n - 1) / q < d * t
        · have hstep : q * ((n - 1) / q + 1) ≤ q * (d * t) :=
            Nat.mul_le_mul (Nat.le_refl q) (by omega)
          rw [Nat.mul_succ] at hstep
          omega
        · by_cases hgt : d * t < (n - 1) / q
          · have hstep : q * (d * t + 1) ≤ q * ((n - 1) / q) :=
              Nat.mul_le_mul (Nat.le_refl q) (by omega)
            rw [Nat.mul_succ] at hstep
            omega
          · omega
      have hcontra : a ^ ((n - 1) / q) % n = 1 := by
        rw [hquot]
        exact pow_mul_mod_eq_one hn hd_one
      exact hprim q hq_prime hq_dvd hcontra
  -- Step 3: powers a^0, a^1, ..., a^(n-2) are pairwise distinct mod n
  have hinj : ∀ i j, i < j → j < n - 1 → a ^ i % n ≠ a ^ j % n := by
    intro i j hij hj heq
    have h1 : a ^ (i + (n - 1 - i)) % n = a ^ (j + (n - 1 - i)) % n := by
      rw [Nat.pow_add, Nat.pow_add]
      rw [Nat.mul_mod (a ^ i) (a ^ (n - 1 - i)) n, Nat.mul_mod (a ^ j) (a ^ (n - 1 - i)) n, heq]
    have hL : i + (n - 1 - i) = n - 1 := by omega
    have hR : j + (n - 1 - i) = (n - 1) + (j - i) := by omega
    rw [hL, hR, hfermat, Nat.pow_add, Nat.mul_mod, hfermat, Nat.one_mul, Nat.mod_mod] at h1
    have hji_one : a ^ (j - i) % n = 1 := h1.symm
    have hji_lt : j - i < d := by omega
    exact hd_min (j - i) (by omega) hji_lt hji_one
  -- Step 4: no nontrivial divisor m ∣ n can divide any residue a^k % n
  have hnot_dvd : ∀ m, 2 ≤ m → m ∣ n → ∀ k, k < n - 1 → ¬ (m ∣ a ^ k % n) := by
    intro m hm2 hmn k hk hmk
    have hak_dvd : m ∣ a ^ k := by
      have hdiv : n * (a ^ k / n) + a ^ k % n = a ^ k := Nat.div_add_mod (a ^ k) n
      rw [← hdiv]
      exact Nat.dvd_add (Nat.dvd_trans hmn ⟨a ^ k / n, rfl⟩) hmk
    have hferm_dvd : m ∣ a ^ (n - 1) := by
      have hadd : k + (n - 1 - k) = n - 1 := by omega
      rw [← hadd, Nat.pow_add]
      exact Nat.dvd_trans hak_dvd ⟨a ^ (n - 1 - k), rfl⟩
    have hdiv_f : n * (a ^ (n - 1) / n) + 1 = a ^ (n - 1) := by
      have h := Nat.div_add_mod (a ^ (n - 1)) n
      rw [hfermat] at h
      exact h
    rw [← hdiv_f] at hferm_dvd
    have hnc : m ∣ n * (a ^ (n - 1) / n) := Nat.dvd_trans hmn ⟨a ^ (n - 1) / n, rfl⟩
    exact not_dvd_add_one hm2 hnc hferm_dvd
  -- Step 5: assume n is composite and derive a contradiction via Pigeonhole Principle
  by_cases hp : IsPrime n
  · exact hp
  · exfalso
    rcases exists_dvd_sq_le_of_not_isPrime hn hp with ⟨m, hm2, hmsq, hmn⟩
    have hm_lt : m < n := by
      have hmul : 2 * m ≤ m * m := Nat.mul_le_mul hm2 (Nat.le_refl m)
      omega
    have hn3 : 3 ≤ n := by omega
    let f : Nat → Nat := fun k => a ^ k % n
    let h : Nat → Nat := fun k => if f k < m then f k - 1 else f k - 2
    have hrange : ∀ k, k < (n - 2) + 1 → h k < n - 2 := by
      intro k hk
      have hk' : k < n - 1 := by omega
      have hfk_lt : f k < n := Nat.mod_lt (a ^ k) (by omega)
      have hfk_ne0 : f k ≠ 0 := by
        intro h0
        have hmd : m ∣ f k := by rw [h0]; exact ⟨0, rfl⟩
        exact hnot_dvd m hm2 hmn k hk' hmd
      have hfk_nem : f k ≠ m := by
        intro hm_eq
        have hmd : m ∣ f k := by rw [hm_eq]; exact ⟨1, (Nat.mul_one m).symm⟩
        exact hnot_dvd m hm2 hmn k hk' hmd
      show (if f k < m then f k - 1 else f k - 2) < n - 2
      by_cases hlt : f k < m
      · rw [if_pos hlt]; omega
      · rw [if_neg hlt]; omega
    rcases pigeonhole (n - 2) h hrange with ⟨i, j, hij, hj, hheq⟩
    have hi' : i < n - 1 := by omega
    have hj' : j < n - 1 := by omega
    have hfi_ne0 : f i ≠ 0 := fun h0 =>
      hnot_dvd m hm2 hmn i hi' (by show m ∣ f i; rw [h0]; exact ⟨0, rfl⟩)
    have hfj_ne0 : f j ≠ 0 := fun h0 =>
      hnot_dvd m hm2 hmn j hj' (by show m ∣ f j; rw [h0]; exact ⟨0, rfl⟩)
    have hfi_nem : f i ≠ m := fun hm_eq =>
      hnot_dvd m hm2 hmn i hi' (by show m ∣ f i; rw [hm_eq]; exact ⟨1, (Nat.mul_one m).symm⟩)
    have hfj_nem : f j ≠ m := fun hm_eq =>
      hnot_dvd m hm2 hmn j hj' (by show m ∣ f j; rw [hm_eq]; exact ⟨1, (Nat.mul_one m).symm⟩)
    change (if f i < m then f i - 1 else f i - 2) =
           (if f j < m then f j - 1 else f j - 2) at hheq
    have hfeq : f i = f j := by
      by_cases hi_lt : f i < m <;> by_cases hj_lt : f j < m
      · rw [if_pos hi_lt, if_pos hj_lt] at hheq; omega
      · rw [if_pos hi_lt, if_neg hj_lt] at hheq; omega
      · rw [if_neg hi_lt, if_pos hj_lt] at hheq; omega
      · rw [if_neg hi_lt, if_neg hj_lt] at hheq; omega
    exact hinj i j hij hj' hfeq

/-! ## Fast Binary Modular Exponentiation -/

/-- Structurally recursive binary modular exponentiation (`O(log e)` kernel steps). -/
def powModAux (a e m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
    if e = 0 then 1 % m
    else
      let half := powModAux a (e / 2) m fuel
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

/-- Binary modular exponentiation supporting exponents up to `2 ^ 128 - 1`. -/
def powMod (a e m : Nat) : Nat :=
  powModAux a e m 128

theorem powModAux_eq (a e m fuel : Nat) (h : e < 2 ^ fuel) :
    powModAux a e m fuel = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    rw [Nat.pow_zero] at h
    have he0 : e = 0 := by omega
    rw [he0, Nat.pow_zero]
    rfl
  | succ fuel ih =>
    simp only [powModAux]
    by_cases he0 : e = 0
    · rw [if_pos he0, he0, Nat.pow_zero]
    · rw [if_neg he0]
      have hhalf_lt : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at h
        omega
      have hhalf : powModAux a (e / 2) m fuel = a ^ (e / 2) % m := ih (e / 2) hhalf_lt
      have hsq : (powModAux a (e / 2) m fuel * powModAux a (e / 2) m fuel) % m =
          a ^ (e / 2 + e / 2) % m := by
        rw [hhalf, ← Nat.mul_mod, ← Nat.pow_add]
      by_cases heven : e % 2 = 0
      · rw [if_pos heven]
        have he_eq : e / 2 + e / 2 = e := by omega
        rw [hsq, he_eq]
      · rw [if_neg heven]
        have he_eq : (e / 2 + e / 2).succ = e := by omega
        rw [hsq, ← Nat.mul_mod, ← Nat.pow_succ, he_eq]

theorem powMod_eq {a e m : Nat} (h : e < 2 ^ 128) : powMod a e m = a ^ e % m :=
  powModAux_eq a e m 128 h

/-! ## Recursive Pratt Primality Certificates (1975) -/

mutual
  /-- A Pratt primality certificate tree for proving `IsPrime p` in `O(log p)` kernel steps. -/
  inductive PrattCert where
    /-- Base leaf verified directly by the `6k ± 1` wheel checker `isPrimeWheel`. -/
    | small (p : Nat) : PrattCert
    /-- Lucas witness `a` together with a certified prime factorization of `p - 1`. -/
    | lucas (p a : Nat) (factors : PrattFactors) : PrattCert

  /-- List of certified `(prime_cert, exponent)` pairs factoring `p - 1`. -/
  inductive PrattFactors where
    | nil : PrattFactors
    | cons (cert : PrattCert) (exp : Nat) (rest : PrattFactors) : PrattFactors
end

/-- Extract the claimed prime from a Pratt certificate. -/
def PrattCert.prime : PrattCert → Nat
  | .small p => p
  | .lucas p _ _ => p

/-- Compute the product `∏ q_i ^ e_i` represented by a `PrattFactors` list. -/
def PrattFactors.prod : PrattFactors → Nat
  | .nil => 1
  | .cons c e rest => c.prime ^ e * rest.prod

mutual
  /-- Computable Pratt certificate verifier (structurally recursive, kernel-fast). -/
  def PrattCert.check : PrattCert → Bool
    | .small p => isPrimeWheel p
    | .lucas p a fs =>
      if 2 ≤ p then
        if p < 2 ^ 128 then
          if powMod a (p - 1) p = 1 then
            if fs.prod = p - 1 then
              fs.check p a
            else false
          else false
        else false
      else false

  /-- Check each recursive prime-factor certificate and its Lucas non-triviality condition. -/
  def PrattFactors.check : PrattFactors → Nat → Nat → Bool
    | .nil, _, _ => true
    | .cons c _ rest, p, a =>
      if c.check = true then
        if powMod a ((p - 1) / c.prime) p = 1 then false
        else rest.check p a
      else false
end

private theorem div_le_self_nat (n q : Nat) : n / q ≤ n := by
  by_cases hq : q = 0
  · rw [hq, Nat.div_zero]; omega
  · have hdiv := Nat.div_add_mod n q
    have hmul : 1 * (n / q) ≤ q * (n / q) := Nat.mul_le_mul (by omega) (Nat.le_refl (n / q))
    rw [Nat.one_mul] at hmul
    omega

mutual
  /-- Soundness of Pratt Primality Certificates: `c.check = true` implies `IsPrime c.prime`. -/
  theorem PrattCert.sound : ∀ (c : PrattCert), c.check = true → IsPrime c.prime
    | .small p, h => isPrime_of_isPrimeWheel h
    | .lucas p a fs, h => by
      simp only [PrattCert.check] at h
      by_cases hp2 : 2 ≤ p
      · rw [if_pos hp2] at h
        by_cases hp128 : p < 2 ^ 128
        · rw [if_pos hp128] at h
          by_cases hferm : powMod a (p - 1) p = 1
          · rw [if_pos hferm] at h
            by_cases hprod : fs.prod = p - 1
            · rw [if_pos hprod] at h
              have hferm' : a ^ (p - 1) % p = 1 := by
                rw [← powMod_eq (by omega)]
                exact hferm
              have hprim : ∀ q, IsPrime q → q ∣ (p - 1) → a ^ ((p - 1) / q) % p ≠ 1 := by
                intro q hq hdvd
                rw [← hprod] at hdvd
                exact PrattFactors.sound fs p a hp128 h q hq hdvd
              exact lucas_primality hp2 hferm' hprim
            · rw [if_neg hprod] at h
              exact Bool.noConfusion h
          · rw [if_neg hferm] at h
            exact Bool.noConfusion h
        · rw [if_neg hp128] at h
          exact Bool.noConfusion h
      · rw [if_neg hp2] at h
        exact Bool.noConfusion h

  theorem PrattFactors.sound :
      ∀ (fs : PrattFactors) (p a : Nat), p < 2 ^ 128 → fs.check p a = true →
        ∀ q, IsPrime q → q ∣ fs.prod → a ^ ((p - 1) / q) % p ≠ 1
    | .nil, _, _, _, _, q, hq, hdvd => by
      simp only [PrattFactors.prod] at hdvd
      have hle : q ≤ 1 := Nat.le_of_dvd (by omega) hdvd
      have hq2 := hq.1
      omega
    | .cons c e rest, p, a, hp128, h, q, hq, hdvd => by
      simp only [PrattFactors.check] at h
      by_cases hc : c.check = true
      · rw [if_pos hc] at h
        by_cases hbad : powMod a ((p - 1) / c.prime) p = 1
        · rw [if_pos hbad] at h
          exact Bool.noConfusion h
        · rw [if_neg hbad] at h
          simp only [PrattFactors.prod] at hdvd
          rcases prime_dvd_mul hq hdvd with hleft | hright
          · have hc_prime : IsPrime c.prime := PrattCert.sound c hc
            have hq_eq : q = c.prime := prime_dvd_pow hq hc_prime hleft
            rw [hq_eq]
            have hle : (p - 1) / c.prime ≤ p - 1 := div_le_self_nat (p - 1) c.prime
            rw [← powMod_eq (by omega)]
            exact hbad
          · exact PrattFactors.sound rest p a hp128 h q hq hright
      · rw [if_neg hc] at h
        exact Bool.noConfusion h
end

end Goldbach
