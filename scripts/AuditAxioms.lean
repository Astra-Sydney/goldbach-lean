import Goldbach

/-!
# Axiom Audit Script

Executed in CI via `lake env lean scripts/AuditAxioms.lean`.
Verifies that every headline theorem depends only on Lean's standard core axioms
(never `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`).
-/

#print axioms Goldbach.isPrimeCheck_iff
#print axioms Goldbach.isPrime_of_isPrimeWheel
#print axioms Goldbach.exists_prime_dvd
#print axioms Goldbach.exists_prime_gt
#print axioms Goldbach.exists_goldbach_gt
#print axioms Goldbach.exists_weakGoldbach_gt
#print axioms Goldbach.prime_mod_six
#print axioms Goldbach.goldbach_mod_six_zero
#print axioms Goldbach.strong_implies_weak
#print axioms Goldbach.strong_implies_all_ge_six_weak
#print axioms Goldbach.weak_implies_four_primes
#print axioms Goldbach.goldbach_parts_odd
#print axioms Goldbach.goldbachCount_pos_iff
#print axioms Goldbach.strongGoldbach_iff_count_pos
#print axioms Goldbach.verifyWitnesses_sound
#print axioms Goldbach.findGoldbachPrime_sound
#print axioms Goldbach.findGoldbachPrime_minimal
#print axioms Goldbach.verifyPrimeLadder_sound
#print axioms Goldbach.goldbach_up_to_4000
#print axioms Goldbach.weak_goldbach_up_to_1000000
#print axioms Goldbach.four_primes_up_to_1000000
#print axioms Goldbach.all_ge_6_up_to_4002_weak_goldbach
#print axioms Goldbach.minimal_prime_2642_is_minimal
