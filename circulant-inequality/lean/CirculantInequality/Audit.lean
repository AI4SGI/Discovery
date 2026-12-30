import CirculantInequality

/-!
# Axiom Audit for the Circulant Second-Variation Inequality Formalization

Every theorem must depend ONLY on Lean's standard foundational axioms:
`[propext, Classical.choice, Quot.sound]` — ZERO `sorryAx`, ZERO `Lean.ofReduceBool`
(`native_decide`), ZERO custom axioms.
-/

-- Sections 1–2: Fourier & Second-Variation Bridge
#print axioms CirculantInequality.L1Norm_eq_matrix_sum
#print axioms CirculantInequality.deriv_L1Norm_zero
#print axioms CirculantInequality.second_deriv_L1Norm_zero
#print axioms CirculantInequality.phiFunctional_eq
#print axioms CirculantInequality.avgSym_scaled_v_sq
#print axioms CirculantInequality.avgPhi_exact_reduction
#print axioms CirculantInequality.avgPhi_eq_G

-- Section 3: Lemma 3 (Autocorrelation Congruence & Variance Bounds)
#print axioms CirculantInequality.autocorr_sub_dvd_four
#print axioms CirculantInequality.autocorr_mod4
#print axioms CirculantInequality.wiener_khinchin_real
#print axioms CirculantInequality.dftW_parseval
#print axioms CirculantInequality.spectralVariance_eq_autocorr
#print axioms CirculantInequality.spectralVariance_ge_of_mod4_eq_two
#print axioms CirculantInequality.spectralVariance_ge_four_max_of_dvd_four
#print axioms CirculantInequality.spectralVariance_ge_two_sum_of_dvd_four

-- Section 4: Lemma 4 & Proposition 5 (Odd Orders n ≥ 5)
#print axioms CirculantInequality.no_nontrivial_sym_autocorr_one_odd
#print axioms CirculantInequality.odd_orders_ge_five
#print axioms CirculantInequality.odd_orders_ge_seven_strict

-- Section 5: Lemmas 6–7 & Propositions 8–9 (Even Orders)
#print axioms CirculantInequality.surrogate_identity
#print axioms CirculantInequality.G_split_even
#print axioms CirculantInequality.h_four_fifths_le_three_quarters
#print axioms CirculantInequality.h_three_quarters_lt
#print axioms CirculantInequality.h_three_quarters_le_of_ge
#print axioms CirculantInequality.h_four_fifths_le_of_ge
#print axioms CirculantInequality.even_div_four_ge_eight
#print axioms CirculantInequality.even_mod_four_eq_two_ge_ten

-- Section 6: Small Orders n ∈ {1, 2, 3, 4, 6}
#print axioms CirculantInequality.small_order_one
#print axioms CirculantInequality.small_order_two_not_admissible
#print axioms CirculantInequality.small_order_three
#print axioms CirculantInequality.small_order_four
#print axioms CirculantInequality.small_order_six

-- Matrix–Fourier Parameterization & Matrix Exponential Interface
#print axioms CirculantInequality.isRealSymOrthCirculant_iff_exists_unique_symSignVec
#print axioms CirculantInequality.avgRealSymOrthCirculant_eq_avgSym
#print axioms CirculantInequality.exp_I_smul_realSymOrthCirculant
#print axioms CirculantInequality.realCirculantMat_mul_exp_eq_circulantCurve
#print axioms CirculantInequality.phiBN_eq_n_mul_phiFunctional
#print axioms CirculantInequality.avgRealSymOrthCirculant_phiBN_eq

-- Main Theorems, U(n)-Topology Non-Maximality, and Matrix-Level End-to-End Theorems
#print axioms CirculantInequality.circulant_second_variation_main
#print axioms CirculantInequality.non_maximality_Un
#print axioms CirculantInequality.isUnitaryMat_circulantCurve
#print axioms CirculantInequality.non_admissible_not_local_max
#print axioms CirculantInequality.five_exceptional_not_local_max_U5
#print axioms CirculantInequality.banica_nechita_circulant_complete
#print axioms CirculantInequality.banica_nechita_circulant_not_local_max_Un
#print axioms CirculantInequality.banica_nechita_matrix_second_variation_main
#print axioms CirculantInequality.banica_nechita_matrix_not_local_max_Un
