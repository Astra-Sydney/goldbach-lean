import Goldbach

/-!
# Axiom Audit Script

Executed in CI via `lake env lean scripts/AuditAxioms.lean`.
Verifies that every headline theorem depends only on Lean's standard core axioms
(never `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`).
-/

#print axioms Goldbach.isPrimeCheck_iff
#print axioms Goldbach.strong_implies_weak
#print axioms Goldbach.strongUpTo_implies_weakUpTo
#print axioms Goldbach.goldbach_parts_odd
#print axioms Goldbach.verifyWitnesses_sound
#print axioms Goldbach.findGoldbachPrime_sound
#print axioms Goldbach.findGoldbachPrime_minimal
#print axioms Goldbach.goldbach_up_to_2000
#print axioms Goldbach.weak_goldbach_up_to_2003
#print axioms Goldbach.goldbach_search_up_to_200
#print axioms Goldbach.minimal_prime_992_is_minimal
