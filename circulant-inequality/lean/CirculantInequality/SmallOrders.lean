import CirculantInequality.Basic

/-!
# Small Orders `n ∈ {1, 2, 3, 4, 6}`

This file formalizes Section 6 (Table 1) of the paper via exact elementary case analysis
(using ZERO `native_decide`):
- `n = 1`: `avgPhi x = 0` and `IsFlatHadamard x`.
- `n = 2`: no symmetric sign vector is admissible.
- `n = 3`: every admissible `x` satisfies `avgPhi x = -2 / 3 < 0`.
- `n = 4`: every admissible `x` is flat Hadamard (`IsFlatHadamard x`) and satisfies `avgPhi x = 0`.
- `n = 6`: every admissible `x` satisfies `avgPhi x = -1 / 4 < 0`.
-/

namespace CirculantInequality

open scoped BigOperators

section Helpers

private lemma sum_zmod_one (f : ZMod 1 → ℝ) :
    ∑ k : ZMod 1, f k = f 0 := Fin.sum_univ_one f

private lemma sum_zmod_two (f : ZMod 2 → ℝ) :
    ∑ k : ZMod 2, f k = f 0 + f 1 := Fin.sum_univ_two f

private lemma sum_zmod_three (f : ZMod 3 → ℝ) :
    ∑ k : ZMod 3, f k = f 0 + f 1 + f 2 := Fin.sum_univ_three f

private lemma sum_zmod_four (f : ZMod 4 → ℝ) :
    ∑ k : ZMod 4, f k = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

private lemma sum_zmod_six (f : ZMod 6 → ℝ) :
    ∑ k : ZMod 6, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := Fin.sum_univ_six f

private lemma cos_pi_mul_one_third : Real.cos (Real.pi * (1 / 3)) = 1 / 2 := by
  rw [show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.cos_pi_div_three]

private lemma cos_pi_mul_half : Real.cos (Real.pi * (1 / 2)) = 0 := by
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]

private lemma cos_pi_mul_two_thirds : Real.cos (Real.pi * (2 / 3)) = -1 / 2 := by
  rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  norm_num

private lemma cos_pi_mul_four_thirds : Real.cos (Real.pi * (4 / 3)) = -1 / 2 := by
  rw [show Real.pi * (4 / 3) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]
  norm_num

private lemma cos_pi_mul_three_halves : Real.cos (Real.pi * (3 / 2)) = 0 := by
  rw [show Real.pi * (3 / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_two]
  norm_num

private lemma cos_pi_mul_five_thirds : Real.cos (Real.pi * (5 / 3)) = 1 / 2 := by
  rw [show Real.pi * (5 / 3) = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
    Real.cos_pi_div_three]

private lemma cos_pi_mul_two : Real.cos (Real.pi * 2) = 1 := by
  rw [mul_comm, Real.cos_two_pi]

private lemma cos_pi_mul_eight_thirds : Real.cos (Real.pi * (8 / 3)) = -1 / 2 := by
  rw [show Real.pi * (8 / 3) = Real.pi * (2 / 3) + 2 * Real.pi by ring,
    Real.cos_add_two_pi, cos_pi_mul_two_thirds]

private lemma cos_pi_mul_three : Real.cos (Real.pi * 3) = -1 := by
  rw [show Real.pi * 3 = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]

private lemma cos_pi_mul_ten_thirds : Real.cos (Real.pi * (10 / 3)) = -1 / 2 := by
  rw [show Real.pi * (10 / 3) = Real.pi * (4 / 3) + 2 * Real.pi by ring,
    Real.cos_add_two_pi, cos_pi_mul_four_thirds]

private lemma cos_pi_mul_four : Real.cos (Real.pi * 4) = 1 := by
  rw [show Real.pi * 4 = 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_two_pi]

private lemma cos_pi_mul_five : Real.cos (Real.pi * 5) = -1 := by
  rw [show Real.pi * 5 = Real.pi * 3 + 2 * Real.pi by ring, Real.cos_add_two_pi, cos_pi_mul_three]

end Helpers

section SmallOrders

/-- Order `n = 1`: every admissible `x` satisfies `avgPhi x = 0` and `IsFlatHadamard x`. -/
theorem small_order_one {x : ZMod 1 → ℤ} (hx : IsAdmissible x) :
    avgPhi x = 0 ∧ IsFlatHadamard x := by
  have hodd1 : Odd (1 : ℕ) := ⟨0, by omega⟩
  have hw0 : dftW x 0 = (x 0 : ℝ) := by
    unfold dftW
    rw [sum_zmod_one]
    simp
  have hq0 : qWeight 1 0 = 1 := by
    unfold qWeight
    rw [specialCard_odd hodd1]
    simp
    norm_num
  have hx0sq : (dftW x 0) ^ 2 = 1 := by
    rw [hw0]
    rcases hx.1.1 0 with h | h <;> simp [h]
  constructor
  · rw [avgPhi_exact_reduction hx, sum_zmod_one]
    rw [hq0, hx0sq]
    norm_num
  · rw [isFlatHadamard_iff_dftW_sq]
    intro r
    have hr : r = 0 := Subsingleton.elim r 0
    rw [hr, hx0sq]
    norm_num

/-- Order `n = 2`: no symmetric sign vector is admissible (every pattern has a zero DFT entry). -/
theorem small_order_two_not_admissible {x : ZMod 2 → ℤ} : ¬ IsAdmissible x := by
  intro hx
  have hw0 : dftW x 0 = (x 0 : ℝ) + (x 1 : ℝ) := by
    unfold dftW
    rw [sum_zmod_two]
    simp
  have hw1 : dftW x 1 = (x 0 : ℝ) - (x 1 : ℝ) := by
    unfold dftW
    rw [sum_zmod_two]
    have hv0 : ((0 : ZMod 2).val : ℝ) = 0 := by exact_mod_cast (by decide : (0 : ZMod 2).val = 0)
    have hv1 : ((1 : ZMod 2).val : ℝ) = 1 := by exact_mod_cast (by decide : (1 : ZMod 2).val = 1)
    simp only [hv0, hv1, Nat.cast_ofNat]
    ring_nf
    rw [Real.cos_zero, Real.cos_pi]
    ring
  rcases hx.1.1 0 with h0 | h0 <;> rcases hx.1.1 1 with h1 | h1
  · exact hx.2 1 (by rw [hw1, h0, h1]; norm_num)
  · exact hx.2 0 (by rw [hw0, h0, h1]; norm_num)
  · exact hx.2 0 (by rw [hw0, h0, h1]; norm_num)
  · exact hx.2 1 (by rw [hw1, h0, h1]; norm_num)

/-- Order `n = 3`: every admissible `x` has `avgPhi x = -2 / 3`. -/
theorem small_order_three {x : ZMod 3 → ℤ} (hx : IsAdmissible x) :
    avgPhi x = -2 / 3 := by
  have hodd3 : Odd (3 : ℕ) := ⟨1, by omega⟩
  have hsym2 : x 2 = x 1 := by
    have hneg : -(1 : ZMod 3) = 2 := by decide
    simpa [hneg] using hx.1.2 1
  have hv0 : ((0 : ZMod 3).val : ℝ) = 0 := by exact_mod_cast (by decide : (0 : ZMod 3).val = 0)
  have hv1 : ((1 : ZMod 3).val : ℝ) = 1 := by exact_mod_cast (by decide : (1 : ZMod 3).val = 1)
  have hv2 : ((2 : ZMod 3).val : ℝ) = 2 := by exact_mod_cast (by decide : (2 : ZMod 3).val = 2)
  have hw0 : dftW x 0 = (x 0 : ℝ) + 2 * (x 1 : ℝ) := by
    unfold dftW
    rw [sum_zmod_three]
    simp [hsym2]
    ring
  have hw1 : dftW x 1 = (x 0 : ℝ) - (x 1 : ℝ) := by
    unfold dftW
    rw [sum_zmod_three]
    simp only [hv0, hv1, hv2, hsym2, Nat.cast_ofNat]
    ring_nf
    rw [Real.cos_zero, cos_pi_mul_two_thirds, cos_pi_mul_four_thirds]
    ring
  have hw2 : dftW x 2 = dftW x 1 := by
    have hneg : -(1 : ZMod 3) = 2 := by decide
    simpa [hneg] using dftW_neg x 1
  have hq0 : qWeight 3 0 = 5 := by
    unfold qWeight; rw [specialCard_odd hodd3]; simp only [mul_zero, ↓reduceIte]; norm_num
  have hq1 : qWeight 3 1 = 2 := by
    unfold qWeight; rw [specialCard_odd hodd3]
    simp only [show 2 * (1 : ZMod 3) ≠ 0 by decide, ↓reduceIte]; norm_num
  have hq2 : qWeight 3 2 = 2 := by
    unfold qWeight; rw [specialCard_odd hodd3]
    simp only [show 2 * (2 : ZMod 3) ≠ 0 by decide, ↓reduceIte]; norm_num
  rw [avgPhi_exact_reduction hx, sum_zmod_three]
  rw [hw2, hw0, hw1, hq0, hq1, hq2]
  rcases hx.1.1 0 with h0 | h0 <;> rcases hx.1.1 1 with h1 | h1
  · exfalso; exact hx.2 1 (by rw [hw1, h0, h1]; norm_num)
  · rw [h0, h1]; norm_num
  · rw [h0, h1]; norm_num
  · exfalso; exact hx.2 1 (by rw [hw1, h0, h1]; norm_num)

/-- Order `n = 4`: every admissible `x` is flat Hadamard and satisfies `avgPhi x = 0`. -/
theorem small_order_four {x : ZMod 4 → ℤ} (hx : IsAdmissible x) :
    avgPhi x = 0 ∧ IsFlatHadamard x := by
  have heven4 : Even (4 : ℕ) := ⟨2, by omega⟩
  have hsym3 : x 3 = x 1 := by
    have hneg : -(1 : ZMod 4) = 3 := by decide
    simpa [hneg] using hx.1.2 1
  have hv0 : ((0 : ZMod 4).val : ℝ) = 0 := by exact_mod_cast (by decide : (0 : ZMod 4).val = 0)
  have hv1 : ((1 : ZMod 4).val : ℝ) = 1 := by exact_mod_cast (by decide : (1 : ZMod 4).val = 1)
  have hv2 : ((2 : ZMod 4).val : ℝ) = 2 := by exact_mod_cast (by decide : (2 : ZMod 4).val = 2)
  have hv3 : ((3 : ZMod 4).val : ℝ) = 3 := by exact_mod_cast (by decide : (3 : ZMod 4).val = 3)
  have hw0 : dftW x 0 = (x 0 : ℝ) + 2 * (x 1 : ℝ) + (x 2 : ℝ) := by
    unfold dftW
    rw [sum_zmod_four]
    simp [hsym3]; ring
  have hw1 : dftW x 1 = (x 0 : ℝ) - (x 2 : ℝ) := by
    unfold dftW
    rw [sum_zmod_four]
    simp only [hv0, hv1, hv2, hv3, hsym3, Nat.cast_ofNat]
    ring_nf
    rw [Real.cos_zero, cos_pi_mul_half, Real.cos_pi, cos_pi_mul_three_halves]
    ring
  have hw2 : dftW x 2 = (x 0 : ℝ) - 2 * (x 1 : ℝ) + (x 2 : ℝ) := by
    unfold dftW
    rw [sum_zmod_four]
    simp only [hv0, hv1, hv2, hv3, hsym3, Nat.cast_ofNat]
    ring_nf
    rw [Real.cos_zero, Real.cos_pi, cos_pi_mul_two, cos_pi_mul_three]
    ring
  have hw3 : dftW x 3 = dftW x 1 := by
    have hneg : -(1 : ZMod 4) = 3 := by decide
    simpa [hneg] using dftW_neg x 1
  have hq0 : qWeight 4 0 = 6 := by
    unfold qWeight; rw [specialCard_even heven4]; simp only [mul_zero, ↓reduceIte]; norm_num
  have hq1 : qWeight 4 1 = 2 := by
    unfold qWeight; rw [specialCard_even heven4]
    simp only [show 2 * (1 : ZMod 4) ≠ 0 by decide, ↓reduceIte]; norm_num
  have hq2 : qWeight 4 2 = 6 := by
    unfold qWeight; rw [specialCard_even heven4]
    simp only [show 2 * (2 : ZMod 4) = 0 by decide, ↓reduceIte]; norm_num
  have hq3 : qWeight 4 3 = 2 := by
    unfold qWeight; rw [specialCard_even heven4]
    simp only [show 2 * (3 : ZMod 4) ≠ 0 by decide, ↓reduceIte]; norm_num
  have hx2_neg : x 2 = -x 0 := by
    rcases hx.1.1 0 with h0 | h0 <;> rcases hx.1.1 2 with h2 | h2
    · exfalso; exact hx.2 1 (by rw [hw1, h0, h2]; norm_num)
    · rw [h0, h2]
    · rw [h0, h2]; norm_num
    · exfalso; exact hx.2 1 (by rw [hw1, h0, h2]; norm_num)
  have hsq_all : ∀ r : ZMod 4, (dftW x r) ^ 2 = 4 := by
    intro r
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
      have hlt := r.val_lt
      have hval : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
      rcases hval with hv | hv | hv | hv
      · left; exact (ZMod.val_eq_zero r).mp hv
      · right; left; rw [← ZMod.natCast_zmod_val r, hv]; rfl
      · right; right; left; rw [← ZMod.natCast_zmod_val r, hv]; rfl
      · right; right; right; rw [← ZMod.natCast_zmod_val r, hv]; rfl
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hw0, hx2_neg]; rcases hx.1.1 1 with h1 | h1 <;> simp [h1] <;> ring_nf
    · rw [hw1, hx2_neg]; rcases hx.1.1 0 with h0 | h0 <;> simp [h0] <;> norm_num
    · rw [hw2, hx2_neg]; rcases hx.1.1 1 with h1 | h1 <;> simp [h1] <;> ring_nf
    · rw [hw3, hw1, hx2_neg]; rcases hx.1.1 0 with h0 | h0 <;> simp [h0] <;> norm_num
  constructor
  · rw [avgPhi_exact_reduction hx, sum_zmod_four]
    have habs : ∀ r : ZMod 4, |dftW x r| = 2 := by
      intro r
      have h := hsq_all r
      have hsq : |dftW x r| ^ 2 = 2 ^ 2 := by rw [sq_abs, h]; norm_num
      nlinarith [abs_nonneg (dftW x r)]
    rw [hsq_all 0, hsq_all 1, hsq_all 2, hsq_all 3,
        habs 0, habs 1, habs 2, habs 3, hq0, hq1, hq2, hq3]
    norm_num
  · rw [isFlatHadamard_iff_dftW_sq]
    intro r
    simpa using hsq_all r

/-- Order `n = 6`: every admissible `x` satisfies `avgPhi x = -1 / 4`. -/
theorem small_order_six {x : ZMod 6 → ℤ} (hx : IsAdmissible x) :
    avgPhi x = -1 / 4 := by
  have heven6 : Even (6 : ℕ) := ⟨3, by omega⟩
  have hsym5 : x 5 = x 1 := by
    have hneg : -(1 : ZMod 6) = 5 := by decide
    simpa [hneg] using hx.1.2 1
  have hsym4 : x 4 = x 2 := by
    have hneg : -(2 : ZMod 6) = 4 := by decide
    simpa [hneg] using hx.1.2 2
  have hv0 : ((0 : ZMod 6).val : ℝ) = 0 := by exact_mod_cast (by decide : (0 : ZMod 6).val = 0)
  have hv1 : ((1 : ZMod 6).val : ℝ) = 1 := by exact_mod_cast (by decide : (1 : ZMod 6).val = 1)
  have hv2 : ((2 : ZMod 6).val : ℝ) = 2 := by exact_mod_cast (by decide : (2 : ZMod 6).val = 2)
  have hv3 : ((3 : ZMod 6).val : ℝ) = 3 := by exact_mod_cast (by decide : (3 : ZMod 6).val = 3)
  have hv4 : ((4 : ZMod 6).val : ℝ) = 4 := by exact_mod_cast (by decide : (4 : ZMod 6).val = 4)
  have hv5 : ((5 : ZMod 6).val : ℝ) = 5 := by exact_mod_cast (by decide : (5 : ZMod 6).val = 5)
  have hw0 : dftW x 0 = (x 0 : ℝ) + 2 * (x 1 : ℝ) + 2 * (x 2 : ℝ) + (x 3 : ℝ) := by
    unfold dftW
    rw [sum_zmod_six]
    simp [hsym5, hsym4]; ring
  have hw1 : dftW x 1 = (x 0 : ℝ) + (x 1 : ℝ) - (x 2 : ℝ) - (x 3 : ℝ) := by
    unfold dftW
    rw [sum_zmod_six]
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hsym5, hsym4, Nat.cast_ofNat]
    ring_nf
    rw [Real.cos_zero, cos_pi_mul_one_third, cos_pi_mul_two_thirds, Real.cos_pi,
      cos_pi_mul_four_thirds, cos_pi_mul_five_thirds]
    ring
  have hw2 : dftW x 2 = (x 0 : ℝ) - (x 1 : ℝ) - (x 2 : ℝ) + (x 3 : ℝ) := by
    unfold dftW
    rw [sum_zmod_six]
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hsym5, hsym4, Nat.cast_ofNat]
    ring_nf
    rw [Real.cos_zero, cos_pi_mul_two_thirds, cos_pi_mul_four_thirds, cos_pi_mul_two,
      cos_pi_mul_eight_thirds, cos_pi_mul_ten_thirds]
    ring
  have hw3 : dftW x 3 = (x 0 : ℝ) - 2 * (x 1 : ℝ) + 2 * (x 2 : ℝ) - (x 3 : ℝ) := by
    unfold dftW
    rw [sum_zmod_six]
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hsym5, hsym4, Nat.cast_ofNat]
    ring_nf
    rw [Real.cos_zero, Real.cos_pi, cos_pi_mul_two, cos_pi_mul_three,
      cos_pi_mul_four, cos_pi_mul_five]
    ring
  have hw4 : dftW x 4 = dftW x 2 := by
    have hneg : -(2 : ZMod 6) = 4 := by decide
    simpa [hneg] using dftW_neg x 2
  have hw5 : dftW x 5 = dftW x 1 := by
    have hneg : -(1 : ZMod 6) = 5 := by decide
    simpa [hneg] using dftW_neg x 1
  have hq0 : qWeight 6 0 = 10 := by
    unfold qWeight; rw [specialCard_even heven6]; simp only [mul_zero, ↓reduceIte]; norm_num
  have hq1 : qWeight 6 1 = 4 := by
    unfold qWeight; rw [specialCard_even heven6]
    simp only [show 2 * (1 : ZMod 6) ≠ 0 by decide, ↓reduceIte]; norm_num
  have hq2 : qWeight 6 2 = 4 := by
    unfold qWeight; rw [specialCard_even heven6]
    simp only [show 2 * (2 : ZMod 6) ≠ 0 by decide, ↓reduceIte]; norm_num
  have hq3 : qWeight 6 3 = 10 := by
    unfold qWeight; rw [specialCard_even heven6]
    simp only [show 2 * (3 : ZMod 6) = 0 by decide, ↓reduceIte]; norm_num
  have hq4 : qWeight 6 4 = 4 := by
    unfold qWeight; rw [specialCard_even heven6]
    simp only [show 2 * (4 : ZMod 6) ≠ 0 by decide, ↓reduceIte]; norm_num
  have hq5 : qWeight 6 5 = 4 := by
    unfold qWeight; rw [specialCard_even heven6]
    simp only [show 2 * (5 : ZMod 6) ≠ 0 by decide, ↓reduceIte]; norm_num
  rw [avgPhi_exact_reduction hx, sum_zmod_six]
  rw [hw4, hw5, hw0, hw1, hw2, hw3, hq0, hq1, hq2, hq3, hq4, hq5]
  have hne0 := hx.2 0; rw [hw0] at hne0
  have hne1 := hx.2 1; rw [hw1] at hne1
  have hne2 := hx.2 2; rw [hw2] at hne2
  have hne3 := hx.2 3; rw [hw3] at hne3
  rcases hx.1.1 0 with h0 | h0 <;> rcases hx.1.1 1 with h1 | h1 <;>
    rcases hx.1.1 2 with h2 | h2 <;> rcases hx.1.1 3 with h3 | h3 <;>
    simp only [h0, h1, h2, h3, Int.cast_one, Int.cast_neg] at hne0 hne1 hne2 hne3 ⊢ <;>
    first | (exfalso; apply hne0; norm_num; done) |
            (exfalso; apply hne1; norm_num; done) |
            (exfalso; apply hne2; norm_num; done) |
            (exfalso; apply hne3; norm_num; done) |
            norm_num

end SmallOrders

end CirculantInequality
