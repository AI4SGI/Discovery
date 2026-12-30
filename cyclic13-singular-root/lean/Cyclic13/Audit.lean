import Cyclic13

/-!
# Foundational Axiom Audit for `Cyclic13`

Audits all 40 main theorems of Paper 1 (including the 12-variable local algebra
isomorphism, local multiplicity 4, and topological isolation in `ℂ¹²`).
Every audited theorem must depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms Cyclic13.Irreducibility.f13Rat_natDegree
#print axioms Cyclic13.Irreducibility.f13_palindromic
#print axioms Cyclic13.Irreducibility.f13Mod7_irreducible
#print axioms Cyclic13.Irreducibility.f13Int_irreducible
#print axioms Cyclic13.Irreducibility.f13_irreducible_rat
#print axioms Cyclic13.Irreducibility.f13_twelve_distinct_roots
#print axioms Cyclic13.SingularRoot.hasFDerivAt_cyclicSystem
#print axioms Cyclic13.SingularRoot.reduced_cyclic_symmetry
#print axioms Cyclic13.SingularRoot.symPoint_equations_collapse
#print axioms Cyclic13.SingularRoot.galois_order6_orbit
#print axioms Cyclic13.SingularRoot.cyclicSystem_pointZ_eq_zero
#print axioms Cyclic13.SingularRoot.e1_e2_in_ker_logJacobian
#print axioms Cyclic13.SingularRoot.l1_l2_in_left_ker_logJacobian
#print axioms Cyclic13.SingularRoot.exact_rank10_corank2
#print axioms Cyclic13.SingularRoot.reduced_jacobian3_rank2_corank1
#print axioms Cyclic13.SingularRoot.lyapunov_schmidt_resultant_ne_zero
#print axioms Cyclic13.Multiplicity.finrank_mvPolynomial_quotient_eq_four
#print axioms Cyclic13.Multiplicity.finrank_mvPowerSeries_quotient_eq_four
#print axioms Cyclic13.SingularRoot.exact_local_multiplicity_four
#print axioms Cyclic13.SingularRoot.exists_singular_cyclic_13_root
#print axioms Cyclic13.SingularRoot.prime_cyclic_simple_disproved_fderiv
#print axioms Cyclic13.LocalElimination.eval_shiftedCoordPoly
#print axioms Cyclic13.LocalElimination.eval_shiftedCyclicPoly
#print axioms Cyclic13.LocalElimination.eval_shiftedCyclicPoly_eq_zero_iff
#print axioms Cyclic13.LocalElimination.denomPS_mul_shiftedCyclicPS
#print axioms Cyclic13.LocalElimination.ideal_shiftedCyclicPoly_eq_shiftedCyclicPS
#print axioms Cyclic13.LocalElimination.constantCoeff_and_linear_shiftedCyclicPS
#print axioms Cyclic13.LocalElimination.constantCoeff_and_linear_shiftedCyclicPoly
#print axioms Cyclic13.LocalElimination.reducedLSSeries_hasOrderAtLeast_three
#print axioms Cyclic13.LocalElimination.cyclic13_local_algebra_iso
#print axioms Cyclic13.LocalElimination.cyclic13_local_multiplicity_four
#print axioms Cyclic13.LocalElimination.cyclic13_local_multiplicity_four_ps
#print axioms Cyclic13.LocalElimination.cyclic13_root_isolated
#print axioms Cyclic13.LocalElimination.exists_isolated_singular_cyclic_13_root_mult4
#print axioms Cyclic13.Hadamard.f13_eq_pow_mul_g
#print axioms Cyclic13.Hadamard.exists_six_real_roots_g
#print axioms Cyclic13.Hadamard.f13_root_classification
#print axioms Cyclic13.Hadamard.unit_torus_coordinates
#print axioms Cyclic13.Hadamard.circulantH_is_complex_hadamard
#print axioms Cyclic13.Hadamard.circulantH_non_butson
