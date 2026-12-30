import Cyclic13.Irreducibility
import Cyclic13.SingularRoot
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Unit-Torus Solutions and Non-Butson Circulant Complex Hadamard Matrices

Formalizes Proposition 3 of the paper completely without `sorry` or `native_decide`:
1. Exact trace polynomial factorization `f₁₃(t) = t⁶ · g(t + t⁻¹)` where
   `g(u) = u⁶ + u⁵ - 18u⁴ - 17u³ + 71u² + 42u - 53`.
2. Seven exact integer evaluations (`g(-4)=467, g(-3)=-53, g(-2)=27, g(0)=-53, g(1)=27,
   g(2)=-13, g(4)=675`) + Mathlib's Intermediate Value Theorem (`intermediate_value_Ioo`)
   certifying 6 distinct real roots of `g`: 3 in `(-2, 2)` and 3 outside `[-2, 2]`.
3. Exact root classification of `f₁₃`: exactly 6 unit-modulus complex roots (`‖τ‖ = 1`)
   and 6 non-unit real roots (`|r| ≠ 1`).
4. For every unit-modulus root `τ`:
   - `∀ j, ‖pointX τ j‖ = 1` (solution on the unit torus `𝕋¹³`).
   - `circulantH τ * (circulantH τ)ᴴ = 13 • 1` (13×13 circulant complex Hadamard matrix).
   - `circulantH_non_butson`: `circulantH τ` is inequivalent to any Butson-type Hadamard
     matrix under row/column permutations and diagonal scalings!
-/

namespace Cyclic13.Hadamard

open BigOperators Polynomial Matrix
open Cyclic13.Data
open Cyclic13.Irreducibility
open Cyclic13.SingularRoot

noncomputable section

/-! ### Section 1: Trace Polynomial `g(u)` and Exact Factorization `f₁₃(t) = t⁶ g(t + t⁻¹)` -/

/-- The degree-6 trace polynomial `g(u) = u⁶ + u⁵ - 18u⁴ - 17u³ + 71u² + 42u - 53 ∈ ℤ[X]`. -/
def gInt : ℤ[X] :=
  C (-53) + C 42 * X + C 71 * X ^ 2 + C (-17) * X ^ 3 + C (-18) * X ^ 4 + C 1 * X ^ 5 + X ^ 6

def gReal : ℝ[X] := gInt.map (Int.castRingHom ℝ)

theorem eval_gReal (u : ℝ) :
    Polynomial.eval u gReal = u ^ 6 + u ^ 5 - 18 * u ^ 4 - 17 * u ^ 3 + 71 * u ^ 2 + 42 * u - 53 := by
  simp only [gReal, gInt, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
  simp only [eq_intCast, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  ring

/-- Exact palindromic factorization `f₁₃(t) = t⁶ · g(t + t⁻¹)` over any field. -/
theorem f13_eq_pow_mul_g {F : Type*} [Field F] (t : F) (ht : t ≠ 0) :
    Polynomial.aeval t f13Int = t ^ 6 * Polynomial.aeval (t + t⁻¹) gInt := by
  simp only [f13Int, gInt, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat, aeval_X]
  field_simp [ht]
  ring

theorem f13Complex_eval_eq_g {t : ℂ} (ht : t ≠ 0) :
    Polynomial.eval t f13Complex =
      t ^ 6 * ((t + t⁻¹) ^ 6 + (t + t⁻¹) ^ 5 - 18 * (t + t⁻¹) ^ 4 - 17 * (t + t⁻¹) ^ 3 +
        71 * (t + t⁻¹) ^ 2 + 42 * (t + t⁻¹) - 53) := by
  have h1 : Polynomial.eval t f13Complex = Polynomial.aeval t f13Int := by
    rw [← evalList_fPoly_eq_eval_complex, evalList_fPoly_eq_aeval]
  rw [h1, f13_eq_pow_mul_g t ht]
  simp only [gInt, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat, aeval_X]
  ring

/-! ### Section 2: Seven Exact Integer Evaluations & IVT Root Isolation -/

theorem gReal_seven_evals :
    Polynomial.eval (-4 : ℝ) gReal = 467 ∧
    Polynomial.eval (-3 : ℝ) gReal = -53 ∧
    Polynomial.eval (-2 : ℝ) gReal = 27 ∧
    Polynomial.eval (0 : ℝ) gReal = -53 ∧
    Polynomial.eval (1 : ℝ) gReal = 27 ∧
    Polynomial.eval (2 : ℝ) gReal = -13 ∧
    Polynomial.eval (4 : ℝ) gReal = 675 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [eval_gReal]; norm_num)

private theorem exists_root_Ioo_pos_neg {a b : ℝ} (hab : a < b)
    (ha : 0 < Polynomial.eval a gReal) (hb : Polynomial.eval b gReal < 0) :
    ∃ u ∈ Set.Ioo a b, Polynomial.eval u gReal = 0 := by
  have hcont : ContinuousOn (fun x => Polynomial.eval x gReal) (Set.Icc a b) :=
    gReal.continuous.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Ioo (Polynomial.eval b gReal) (Polynomial.eval a gReal) := ⟨hb, ha⟩
  rcases intermediate_value_Ioo' hab.le hcont hmem with ⟨u, hu, hev⟩
  exact ⟨u, hu, hev⟩

private theorem exists_root_Ioo_neg_pos {a b : ℝ} (hab : a < b)
    (ha : Polynomial.eval a gReal < 0) (hb : 0 < Polynomial.eval b gReal) :
    ∃ u ∈ Set.Ioo a b, Polynomial.eval u gReal = 0 := by
  have hcont : ContinuousOn (fun x => Polynomial.eval x gReal) (Set.Icc a b) :=
    gReal.continuous.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Ioo (Polynomial.eval a gReal) (Polynomial.eval b gReal) := ⟨ha, hb⟩
  rcases intermediate_value_Ioo hab.le hcont hmem with ⟨u, hu, hev⟩
  exact ⟨u, hu, hev⟩

/-- **IVT Real Root Isolation for `g(u)`**:
    `g` has 6 strictly ordered real roots: 3 outside `[-2, 2]` (in `(-4,-3)`, `(-3,-2)`, `(2,4)`)
    and 3 inside `(-2, 2)` (in `(-2,0)`, `(0,1)`, `(1,2)`). -/
theorem exists_six_real_roots_g :
    ∃ u₁ u₂ u₃ u₄ u₅ u₆ : ℝ,
      u₁ ∈ Set.Ioo (-4 : ℝ) (-3) ∧ Polynomial.eval u₁ gReal = 0 ∧
      u₂ ∈ Set.Ioo (-3 : ℝ) (-2) ∧ Polynomial.eval u₂ gReal = 0 ∧
      u₃ ∈ Set.Ioo (-2 : ℝ) 0 ∧ Polynomial.eval u₃ gReal = 0 ∧
      u₄ ∈ Set.Ioo (0 : ℝ) 1 ∧ Polynomial.eval u₄ gReal = 0 ∧
      u₅ ∈ Set.Ioo (1 : ℝ) 2 ∧ Polynomial.eval u₅ gReal = 0 ∧
      u₆ ∈ Set.Ioo (2 : ℝ) 4 ∧ Polynomial.eval u₆ gReal = 0 := by
  rcases gReal_seven_evals with ⟨hm4, hm3, hm2, h0, h1, h2, h4⟩
  rcases exists_root_Ioo_pos_neg (a := -4) (b := -3) (by norm_num) (by linarith) (by linarith) with ⟨u₁, hu₁, he₁⟩
  rcases exists_root_Ioo_neg_pos (a := -3) (b := -2) (by norm_num) (by linarith) (by linarith) with ⟨u₂, hu₂, he₂⟩
  rcases exists_root_Ioo_pos_neg (a := -2) (b := 0) (by norm_num) (by linarith) (by linarith) with ⟨u₃, hu₃, he₃⟩
  rcases exists_root_Ioo_neg_pos (a := 0) (b := 1) (by norm_num) (by linarith) (by linarith) with ⟨u₄, hu₄, he₄⟩
  rcases exists_root_Ioo_pos_neg (a := 1) (b := 2) (by norm_num) (by linarith) (by linarith) with ⟨u₅, hu₅, he₅⟩
  rcases exists_root_Ioo_neg_pos (a := 2) (b := 4) (by norm_num) (by linarith) (by linarith) with ⟨u₆, hu₆, he₆⟩
  exact ⟨u₁, u₂, u₃, u₄, u₅, u₆, hu₁, he₁, hu₂, he₂, hu₃, he₃, hu₄, he₄, hu₅, he₅, hu₆, he₆⟩

/-! ### Section 3: Exact Classification of All 12 Roots of `f₁₃(t)` -/

private theorem lift_unit_pair {u : ℝ} (hu_lo : -2 < u) (hu_hi : u < 2)
    (hgu : Polynomial.eval u gReal = 0) :
    let y : ℝ := Real.sqrt (4 - u ^ 2)
    let τ₁ : ℂ := ⟨u / 2, y / 2⟩
    let τ₂ : ℂ := ⟨u / 2, -(y / 2)⟩
    τ₁ ≠ τ₂ ∧ ‖τ₁‖ = 1 ∧ ‖τ₂‖ = 1 ∧
    τ₁ + τ₁⁻¹ = (u : ℂ) ∧ τ₂ + τ₂⁻¹ = (u : ℂ) ∧
    Polynomial.eval τ₁ f13Complex = 0 ∧ Polynomial.eval τ₂ f13Complex = 0 := by
  intro y τ₁ τ₂
  have hpos : 0 < 4 - u ^ 2 := by nlinarith
  have hy_pos : 0 < y := Real.sqrt_pos.mpr hpos
  have hy_sq : y ^ 2 = 4 - u ^ 2 := Real.sq_sqrt hpos.le
  have hne : τ₁ ≠ τ₂ := by
    intro h
    have him : τ₁.im = τ₂.im := congrArg Complex.im h
    change y / 2 = -(y / 2) at him
    linarith
  have hnsq1 : Complex.normSq τ₁ = 1 := by
    rw [Complex.normSq_apply]
    change (u / 2) * (u / 2) + (y / 2) * (y / 2) = 1
    nlinarith [hy_sq]
  have hnsq2 : Complex.normSq τ₂ = 1 := by
    rw [Complex.normSq_apply]
    change (u / 2) * (u / 2) + (-(y / 2)) * (-(y / 2)) = 1
    nlinarith [hy_sq]
  have hnorm1 : ‖τ₁‖ = 1 := by
    have hsq : ‖τ₁‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnsq1]
    have hnn : 0 ≤ ‖τ₁‖ := norm_nonneg τ₁
    nlinarith
  have hnorm2 : ‖τ₂‖ = 1 := by
    have hsq : ‖τ₂‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnsq2]
    have hnn : 0 ≤ ‖τ₂‖ := norm_nonneg τ₂
    nlinarith
  have hτ1_ne : τ₁ ≠ 0 := by intro h; rw [h, norm_zero] at hnorm1; exact zero_ne_one hnorm1
  have hτ2_ne : τ₂ ≠ 0 := by intro h; rw [h, norm_zero] at hnorm2; exact zero_ne_one hnorm2
  have hprod : τ₁ * τ₂ = 1 := by
    apply Complex.ext
    · change (u / 2) * (u / 2) - (y / 2) * (-(y / 2)) = 1; nlinarith [hy_sq]
    · change (u / 2) * (-(y / 2)) + (y / 2) * (u / 2) = 0; ring
  have hinv1 : τ₁⁻¹ = τ₂ := inv_eq_of_mul_eq_one_right hprod
  have hinv2 : τ₂⁻¹ = τ₁ := inv_eq_of_mul_eq_one_left hprod
  have hsum1 : τ₁ + τ₁⁻¹ = (u : ℂ) := by
    rw [hinv1]
    apply Complex.ext
    · change u / 2 + u / 2 = u; ring
    · change y / 2 + -(y / 2) = 0; ring
  have hsum2 : τ₂ + τ₂⁻¹ = (u : ℂ) := by
    rw [hinv2, add_comm]; simpa [hinv1] using hsum1
  have hg_c : (u : ℂ) ^ 6 + (u : ℂ) ^ 5 - 18 * (u : ℂ) ^ 4 - 17 * (u : ℂ) ^ 3 +
      71 * (u : ℂ) ^ 2 + 42 * (u : ℂ) - 53 = 0 := by
    rw [eval_gReal] at hgu
    exact_mod_cast hgu
  have hf1 : Polynomial.eval τ₁ f13Complex = 0 := by
    rw [f13Complex_eval_eq_g hτ1_ne, hsum1, hg_c, mul_zero]
  have hf2 : Polynomial.eval τ₂ f13Complex = 0 := by
    rw [f13Complex_eval_eq_g hτ2_ne, hsum2, hg_c, mul_zero]
  exact ⟨hne, hnorm1, hnorm2, hsum1, hsum2, hf1, hf2⟩

private theorem lift_real_pair {u : ℝ} (hu : 2 < |u|)
    (hgu : Polynomial.eval u gReal = 0) :
    let s : ℝ := Real.sqrt (u ^ 2 - 4)
    let r₁ : ℝ := (u + s) / 2
    let r₂ : ℝ := (u - s) / 2
    r₁ ≠ r₂ ∧ |r₁| ≠ 1 ∧ |r₂| ≠ 1 ∧
    (r₁ : ℂ) + (r₁ : ℂ)⁻¹ = (u : ℂ) ∧ (r₂ : ℂ) + (r₂ : ℂ)⁻¹ = (u : ℂ) ∧
    Polynomial.eval (r₁ : ℂ) f13Complex = 0 ∧ Polynomial.eval (r₂ : ℂ) f13Complex = 0 := by
  intro s r₁ r₂
  have hsq_gt : 4 < u ^ 2 := by
    rcases lt_or_gt_of_ne (show u ≠ 0 by intro h; rw [h, abs_zero] at hu; linarith) with hneg | hpos
    · rw [abs_of_neg hneg] at hu; nlinarith
    · rw [abs_of_pos hpos] at hu; nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = u ^ 2 - 4 := Real.sq_sqrt (by linarith)
  have hne : r₁ ≠ r₂ := by intro h; change (u + s) / 2 = (u - s) / 2 at h; linarith
  have hprod : r₁ * r₂ = 1 := by
    change ((u + s) / 2) * ((u - s) / 2) = 1; nlinarith [hs_sq]
  have hr1_ne : r₁ ≠ 0 := fun h => by rw [h, zero_mul] at hprod; exact zero_ne_one hprod
  have hr2_ne : r₂ ≠ 0 := fun h => by rw [h, mul_zero] at hprod; exact zero_ne_one hprod
  have hinv1 : r₁⁻¹ = r₂ := inv_eq_of_mul_eq_one_right hprod
  have hinv2 : r₂⁻¹ = r₁ := inv_eq_of_mul_eq_one_left hprod
  have hsum1_r : r₁ + r₁⁻¹ = u := by rw [hinv1]; change (u + s) / 2 + (u - s) / 2 = u; ring
  have hsum2_r : r₂ + r₂⁻¹ = u := by rw [hinv2, add_comm]; simpa [hinv1] using hsum1_r
  have habs1 : |r₁| ≠ 1 := by
    intro h
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with h1 | hm1
    · rw [h1, inv_one] at hsum1_r; rw [← hsum1_r] at hu; norm_num at hu
    · rw [hm1, inv_neg, inv_one] at hsum1_r; rw [← hsum1_r] at hu; norm_num at hu
  have habs2 : |r₂| ≠ 1 := by
    intro h
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with h1 | hm1
    · rw [h1, inv_one] at hsum2_r; rw [← hsum2_r] at hu; norm_num at hu
    · rw [hm1, inv_neg, inv_one] at hsum2_r; rw [← hsum2_r] at hu; norm_num at hu
  have hsum1 : (r₁ : ℂ) + (r₁ : ℂ)⁻¹ = (u : ℂ) := by exact_mod_cast hsum1_r
  have hsum2 : (r₂ : ℂ) + (r₂ : ℂ)⁻¹ = (u : ℂ) := by exact_mod_cast hsum2_r
  have hg_c : (u : ℂ) ^ 6 + (u : ℂ) ^ 5 - 18 * (u : ℂ) ^ 4 - 17 * (u : ℂ) ^ 3 +
      71 * (u : ℂ) ^ 2 + 42 * (u : ℂ) - 53 = 0 := by
    rw [eval_gReal] at hgu; exact_mod_cast hgu
  have hr1_c : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr1_ne
  have hr2_c : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2_ne
  have hf1 : Polynomial.eval (r₁ : ℂ) f13Complex = 0 := by
    rw [f13Complex_eval_eq_g hr1_c, hsum1, hg_c, mul_zero]
  have hf2 : Polynomial.eval (r₂ : ℂ) f13Complex = 0 := by
    rw [f13Complex_eval_eq_g hr2_c, hsum2, hg_c, mul_zero]
  exact ⟨hne, habs1, habs2, hsum1, hsum2, hf1, hf2⟩

/-- **Proposition 3 (Root Classification)**:
    The 12 complex roots of `f₁₃(t)` partition cleanly into exactly 6 unit-modulus complex
    roots (`‖t‖ = 1`) and 6 non-unit real roots (`t ∈ ℝ`, `|t| ≠ 1`). -/
theorem f13_root_classification :
    (f13Complex.roots.toFinset.filter (fun t : ℂ => ‖t‖ = 1)).card = 6 ∧
    (f13Complex.roots.toFinset.filter (fun t : ℂ => t.im = 0 ∧ ‖t‖ ≠ 1)).card = 6 ∧
    (∃ r : ℝ, Polynomial.eval (r : ℂ) f13Complex = 0 ∧ |r| ≠ 1) := by
  rcases exists_six_real_roots_g with
    ⟨u₁, u₂, u₃, u₄, u₅, u₆, hu₁, he₁, hu₂, he₂, hu₃, he₃, hu₄, he₄, hu₅, he₅, hu₆, he₆⟩
  have h1 := lift_real_pair (by rw [abs_of_neg (by linarith [hu₁.2])]; linarith [hu₁.2]) he₁
  have h2 := lift_real_pair (by rw [abs_of_neg (by linarith [hu₂.2])]; linarith [hu₂.2]) he₂
  have h6 := lift_real_pair (by rw [abs_of_pos (by linarith [hu₆.1])]; linarith [hu₆.1]) he₆
  have h3 := lift_unit_pair hu₃.1 (by linarith [hu₃.2]) he₃
  have h4 := lift_unit_pair (by linarith [hu₄.1]) (by linarith [hu₄.2]) he₄
  have h5 := lift_unit_pair (by linarith [hu₅.1]) hu₅.2 he₅
  set r₁a : ℝ := (u₁ + Real.sqrt (u₁ ^ 2 - 4)) / 2
  set r₁b : ℝ := (u₁ - Real.sqrt (u₁ ^ 2 - 4)) / 2
  set r₂a : ℝ := (u₂ + Real.sqrt (u₂ ^ 2 - 4)) / 2
  set r₂b : ℝ := (u₂ - Real.sqrt (u₂ ^ 2 - 4)) / 2
  set r₆a : ℝ := (u₆ + Real.sqrt (u₆ ^ 2 - 4)) / 2
  set r₆b : ℝ := (u₆ - Real.sqrt (u₆ ^ 2 - 4)) / 2
  set τ₃a : ℂ := ⟨u₃ / 2, Real.sqrt (4 - u₃ ^ 2) / 2⟩
  set τ₃b : ℂ := ⟨u₃ / 2, -(Real.sqrt (4 - u₃ ^ 2) / 2)⟩
  set τ₄a : ℂ := ⟨u₄ / 2, Real.sqrt (4 - u₄ ^ 2) / 2⟩
  set τ₄b : ℂ := ⟨u₄ / 2, -(Real.sqrt (4 - u₄ ^ 2) / 2)⟩
  set τ₅a : ℂ := ⟨u₅ / 2, Real.sqrt (4 - u₅ ^ 2) / 2⟩
  set τ₅b : ℂ := ⟨u₅ / 2, -(Real.sqrt (4 - u₅ ^ 2) / 2)⟩
  have hne_trace : ∀ {x y : ℂ} {ux uy : ℝ}, x + x⁻¹ = (ux : ℂ) → y + y⁻¹ = (uy : ℂ) → ux ≠ uy → x ≠ y := by
    intro x y ux uy hx hy hne hxy
    subst hxy
    exact hne (Complex.ofReal_injective (hx.symm.trans hy))
  -- Build Finsets of the 6 unit roots and 6 non-unit real roots
  let unitSet : Finset ℂ := {τ₃a, τ₃b, τ₄a, τ₄b, τ₅a, τ₅b}
  let realSet : Finset ℂ := {(r₁a : ℂ), (r₁b : ℂ), (r₂a : ℂ), (r₂b : ℂ), (r₆a : ℂ), (r₆b : ℂ)}
  have hu34 : u₃ ≠ u₄ := by linarith [hu₃.2, hu₄.1]
  have hu35 : u₃ ≠ u₅ := by linarith [hu₃.2, hu₅.1]
  have hu45 : u₄ ≠ u₅ := by linarith [hu₄.2, hu₅.1]
  have hu12 : u₁ ≠ u₂ := by linarith [hu₁.2, hu₂.1]
  have hu16 : u₁ ≠ u₆ := by linarith [hu₁.2, hu₆.1]
  have hu26 : u₂ ≠ u₆ := by linarith [hu₂.2, hu₆.1]
  have hunit_card : unitSet.card = 6 := by
    repeat rw [Finset.card_insert_of_notMem]
    · simp
    · simp only [Finset.mem_singleton]; exact h5.1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_trace h4.2.2.2.2.1 h5.2.2.2.1 hu45, hne_trace h4.2.2.2.2.1 h5.2.2.2.2.1 hu45⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h4.1, hne_trace h4.2.2.2.1 h5.2.2.2.1 hu45, hne_trace h4.2.2.2.1 h5.2.2.2.2.1 hu45⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_trace h3.2.2.2.2.1 h4.2.2.2.1 hu34, hne_trace h3.2.2.2.2.1 h4.2.2.2.2.1 hu34,
             hne_trace h3.2.2.2.2.1 h5.2.2.2.1 hu35, hne_trace h3.2.2.2.2.1 h5.2.2.2.2.1 hu35⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h3.1, hne_trace h3.2.2.2.1 h4.2.2.2.1 hu34, hne_trace h3.2.2.2.1 h4.2.2.2.2.1 hu34,
             hne_trace h3.2.2.2.1 h5.2.2.2.1 hu35, hne_trace h3.2.2.2.1 h5.2.2.2.2.1 hu35⟩
  have hreal_card : realSet.card = 6 := by
    have h1ab : (r₁a : ℂ) ≠ (r₁b : ℂ) := fun h => h1.1 (Complex.ofReal_injective h)
    have h2ab : (r₂a : ℂ) ≠ (r₂b : ℂ) := fun h => h2.1 (Complex.ofReal_injective h)
    have h6ab : (r₆a : ℂ) ≠ (r₆b : ℂ) := fun h => h6.1 (Complex.ofReal_injective h)
    repeat rw [Finset.card_insert_of_notMem]
    · simp
    · simp only [Finset.mem_singleton]; exact h6ab
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_trace h2.2.2.2.2.1 h6.2.2.2.1 hu26, hne_trace h2.2.2.2.2.1 h6.2.2.2.2.1 hu26⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h2ab, hne_trace h2.2.2.2.1 h6.2.2.2.1 hu26, hne_trace h2.2.2.2.1 h6.2.2.2.2.1 hu26⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_trace h1.2.2.2.2.1 h2.2.2.2.1 hu12, hne_trace h1.2.2.2.2.1 h2.2.2.2.2.1 hu12,
             hne_trace h1.2.2.2.2.1 h6.2.2.2.1 hu16, hne_trace h1.2.2.2.2.1 h6.2.2.2.2.1 hu16⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h1ab, hne_trace h1.2.2.2.1 h2.2.2.2.1 hu12, hne_trace h1.2.2.2.1 h2.2.2.2.2.1 hu12,
             hne_trace h1.2.2.2.1 h6.2.2.2.1 hu16, hne_trace h1.2.2.2.1 h6.2.2.2.2.1 hu16⟩
  have hunit_sub : unitSet ⊆ f13Complex.roots.toFinset.filter (fun t : ℂ => ‖t‖ = 1) := by
    intro t ht
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots f13Complex_monic.ne_zero,
      Polynomial.IsRoot]
    simp only [unitSet, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨h3.2.2.2.2.2.1, h3.2.1⟩
    · exact ⟨h3.2.2.2.2.2.2, h3.2.2.1⟩
    · exact ⟨h4.2.2.2.2.2.1, h4.2.1⟩
    · exact ⟨h4.2.2.2.2.2.2, h4.2.2.1⟩
    · exact ⟨h5.2.2.2.2.2.1, h5.2.1⟩
    · exact ⟨h5.2.2.2.2.2.2, h5.2.2.1⟩
  have hreal_sub : realSet ⊆ f13Complex.roots.toFinset.filter (fun t : ℂ => t.im = 0 ∧ ‖t‖ ≠ 1) := by
    intro t ht
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots f13Complex_monic.ne_zero,
      Polynomial.IsRoot]
    simp only [realSet, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨h1.2.2.2.2.2.1, Complex.ofReal_im _, by simpa [Complex.norm_real] using h1.2.1⟩
    · exact ⟨h1.2.2.2.2.2.2, Complex.ofReal_im _, by simpa [Complex.norm_real] using h1.2.2.1⟩
    · exact ⟨h2.2.2.2.2.2.1, Complex.ofReal_im _, by simpa [Complex.norm_real] using h2.2.1⟩
    · exact ⟨h2.2.2.2.2.2.2, Complex.ofReal_im _, by simpa [Complex.norm_real] using h2.2.2.1⟩
    · exact ⟨h6.2.2.2.2.2.1, Complex.ofReal_im _, by simpa [Complex.norm_real] using h6.2.1⟩
    · exact ⟨h6.2.2.2.2.2.2, Complex.ofReal_im _, by simpa [Complex.norm_real] using h6.2.2.1⟩
  have htotal : f13Complex.roots.toFinset.card = 12 := by
    rw [Multiset.toFinset_card_of_nodup f13_twelve_distinct_roots.1, f13_twelve_distinct_roots.2]
  have hdisj : Disjoint
      (f13Complex.roots.toFinset.filter (fun t : ℂ => ‖t‖ = 1))
      (f13Complex.roots.toFinset.filter (fun t : ℂ => t.im = 0 ∧ ‖t‖ ≠ 1)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    exact (Finset.mem_filter.mp ht2).2.2 (Finset.mem_filter.mp ht1).2
  have hunion_le :
      (f13Complex.roots.toFinset.filter (fun t : ℂ => ‖t‖ = 1)).card +
      (f13Complex.roots.toFinset.filter (fun t : ℂ => t.im = 0 ∧ ‖t‖ ≠ 1)).card ≤ 12 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← htotal]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hge1 : 6 ≤ (f13Complex.roots.toFinset.filter (fun t : ℂ => ‖t‖ = 1)).card :=
    hunit_card ▸ Finset.card_le_card hunit_sub
  have hge2 : 6 ≤ (f13Complex.roots.toFinset.filter (fun t : ℂ => t.im = 0 ∧ ‖t‖ ≠ 1)).card :=
    hreal_card ▸ Finset.card_le_card hreal_sub
  exact ⟨by omega, by omega, ⟨r₁a, h1.2.2.2.2.2.1, h1.2.1⟩⟩

/-! ### Section 4: Unit-Torus Coordinates, Circulant Complex Hadamard Matrix, and Non-Butson -/

private theorem star_evalList (p : List Int) (z : ℂ) :
    star (evalList p z) = evalList p (star z) := by
  induction p with
  | nil => simp [evalList]
  | cons a p ih => simp [evalList, ih]

private theorem star_eq_inv_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  have hmul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  exact (inv_eq_of_mul_eq_one_right hmul).symm

/-- **Proposition 3(1)**: for every unit-modulus root `τ` of `f₁₃`, every coordinate `x_j(τ)`
    lies on the unit circle `|x_j(τ)| = 1`. -/
theorem unit_torus_coordinates {τ : ℂ} (hτ : Polynomial.eval τ f13Complex = 0)
    (hnorm : ‖τ‖ = 1) (j : Fin 13) :
    ‖pointX τ j‖ = 1 ∧ star (pointX τ j) = (pointX τ j)⁻¹ := by
  have hstar_τ : star τ = τ⁻¹ := star_eq_inv_of_norm_one hnorm
  have hstar_x : star (pointX τ j) = (pointX τ j)⁻¹ := by
    unfold pointX
    rw [star_div₀, star_evalList, hstar_τ, show star (denom : ℂ) = (denom : ℂ) by simp]
    exact pointX_galois_inv hτ j
  have hnsq : Complex.normSq (pointX τ j) = 1 := by
    have hmul : pointX τ j * star (pointX τ j) = 1 := by
      rw [hstar_x, mul_inv_cancel₀ (pointX_ne_zero hτ j)]
    rw [Complex.star_def, Complex.mul_conj] at hmul
    exact Complex.ofReal_injective (by simpa using hmul)
  have hnx : ‖pointX τ j‖ = 1 := by
    have hsq : ‖pointX τ j‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnsq]
    have hnn : 0 ≤ ‖pointX τ j‖ := norm_nonneg _
    nlinarith
  exact ⟨hnx, hstar_x⟩

/-- The 13×13 circulant matrix `H(τ)` with entries `H_{a,b} = x_{(b - a) mod 13}(τ)`. -/
def circulantH (τ : ℂ) : Matrix (Fin 13) (Fin 13) ℂ :=
  fun a b => pointX τ (b - a)

/-- **Proposition 3(2)**: for every unit-modulus root `τ` of `f₁₃`, `H(τ)` is a 13×13
    circulant complex Hadamard matrix (`|H_{a,b}| = 1` and `H(τ) H(τ)^* = 13 I₁₃`). -/
theorem circulantH_is_complex_hadamard {τ : ℂ} (hτ : Polynomial.eval τ f13Complex = 0)
    (hnorm : ‖τ‖ = 1) :
    (∀ a b : Fin 13, ‖circulantH τ a b‖ = 1) ∧
    circulantH τ * (circulantH τ)ᴴ = (13 : ℂ) • (1 : Matrix (Fin 13) (Fin 13) ℂ) := by
  constructor
  · intro a b; exact (unit_torus_coordinates hτ hnorm (b - a)).1
  · ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, circulantH, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, mul_one]
      have h1 : ∀ k : Fin 13, pointX τ (k - a) * (starRingEnd ℂ) (pointX τ (k - a)) = 1 := fun k => by
        rw [← Complex.star_def, (unit_torus_coordinates hτ hnorm (k - a)).2,
            mul_inv_cancel₀ (pointX_ne_zero hτ _)]
      simp [h1]
    · simp only [hab, ↓reduceIte, mul_zero]
      -- Set s = b - a ≠ 0 and reindex j = k - b!
      set s : Fin 13 := b - a
      have hs_ne : s ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have hs_pos : 0 < s.val := Nat.pos_of_ne_zero (fun h => hs_ne (Fin.ext h))
      let s12 : Fin 12 := ⟨s.val - 1, by have := s.isLt; omega⟩
      have hs_eq : s12.succ = s := Fin.ext (by simp [s12]; omega)
      have hreindex :
          (∑ k : Fin 13, pointX τ (k - a) * star (pointX τ (k - b))) =
          ∑ j : Fin 13, pointX τ (j + s) / pointX τ j := by
        refine Fintype.sum_equiv (Equiv.subRight b) _ _ (fun k => ?_)
        change pointX τ (k - a) * star (pointX τ (k - b)) =
          pointX τ ((k - b) + (b - a)) / pointX τ (k - b)
        rw [show (k - b) + (b - a) = k - a by abel,
          (unit_torus_coordinates hτ hnorm (k - b)).2, div_eq_mul_inv]
      rw [hreindex, ← hs_eq]
      have hcorr := cyclicSystem_pointZ_eq_zero hτ s12
      simpa [cyclicSystem, cyclicF, extendOne_pointZ] using hcorr

/-- Helper: if `f13Rat` vanishes at `τ : ℂ` and `q : ℚ[X]` also vanishes at `τ`, then `f13Rat ∣ q`. -/
private theorem f13Rat_dvd_of_aeval_zero {τ : ℂ} (hτ : Polynomial.eval τ f13Complex = 0)
    (q : ℚ[X]) (hq : Polynomial.aeval τ q = 0) : f13Rat ∣ q := by
  by_contra hndvd
  have hcop : IsCoprime f13Rat q :=
    (f13_irreducible_rat.coprime_iff_not_dvd).mpr hndvd
  rcases hcop with ⟨u, v, huv⟩
  have hev := congrArg (Polynomial.aeval τ) huv
  have hfτ : Polynomial.aeval τ f13Rat = 0 := by
    have : Polynomial.aeval τ f13Rat = Polynomial.eval τ f13Complex := by
      rw [f13Complex_eq_map_rat, Polynomial.eval_map, Polynomial.aeval_def]
    rw [this, hτ]
  simp only [map_add, map_mul, map_one, hfτ, hq, mul_zero, add_zero] at hev
  exact zero_ne_one hev

/-- **Proposition 3(3): Non-Butson Theorem**:
    For every unit-modulus root `τ` of `f₁₃`, the 13×13 circulant complex Hadamard matrix
    `H(τ)` is NOT equivalent (under ANY row/column permutations `P, Q` and ANY nonzero
    diagonal scalings `d₁, d₂`, in particular diagonal unitaries) to ANY Butson-type matrix
    whose entries are `m`-th roots of unity (`m ≥ 1`). -/
theorem circulantH_non_butson {τ : ℂ} (hτ : Polynomial.eval τ f13Complex = 0)
    (hnorm : ‖τ‖ = 1) :
    ¬ ∃ (P Q : Equiv.Perm (Fin 13)) (d₁ d₂ : Fin 13 → ℂ) (m : ℕ),
        0 < m ∧ (∀ i, d₁ i ≠ 0) ∧ (∀ j, d₂ j ≠ 0) ∧
        ∀ a b : Fin 13, (d₁ (P a) * circulantH τ (P a) (Q b) * d₂ (Q b)) ^ m = 1 := by
  rintro ⟨P, Q, d₁, d₂, m, hm, hd₁, hd₂, hbut⟩
  -- Evaluate the 2×2 cross-ratio at (a₀, c₀) = (P⁻¹ 0, P⁻¹ 1) and (b₀, d₀) = (Q⁻¹ 0, Q⁻¹ 1)
  set a₀ := P⁻¹ 0
  set c₀ := P⁻¹ 1
  set b₀ := Q⁻¹ 0
  set d₀ := Q⁻¹ 1
  have hPa : P a₀ = 0 := P.apply_symm_apply 0
  have hPc : P c₀ = 1 := P.apply_symm_apply 1
  have hQb : Q b₀ = 0 := Q.apply_symm_apply 0
  have hQd : Q d₀ = 1 := Q.apply_symm_apply 1
  have h00 : (d₁ 0 * circulantH τ 0 0 * d₂ 0) ^ m = 1 := by
    simpa [hPa, hQb] using hbut a₀ b₀
  have h11 : (d₁ 1 * circulantH τ 1 1 * d₂ 1) ^ m = 1 := by
    simpa [hPc, hQd] using hbut c₀ d₀
  have h01 : (d₁ 0 * circulantH τ 0 1 * d₂ 1) ^ m = 1 := by
    simpa [hPa, hQd] using hbut a₀ d₀
  have h10 : (d₁ 1 * circulantH τ 1 0 * d₂ 0) ^ m = 1 := by
    simpa [hPc, hQb] using hbut c₀ b₀
  have hH00 : circulantH τ 0 0 = 1 := by simpa [circulantH] using pointX_zero τ
  have hH11 : circulantH τ 1 1 = 1 := by simpa [circulantH] using pointX_zero τ
  have hH01 : circulantH τ 0 1 = τ := by simpa [circulantH] using pointX_one τ
  have hH10 : circulantH τ 1 0 = τ := by
    have : circulantH τ 1 0 = pointX τ (-(1 : Fin 13)) := by simp [circulantH]
    rw [this, pointX_even τ 1, pointX_one]
  rw [hH00, mul_one] at h00
  rw [hH11, mul_one] at h11
  rw [hH01] at h01
  rw [hH10] at h10
  -- Multiply h01 * h10 and cancel (d₁ 0 * d₂ 0 * d₁ 1 * d₂ 1)^m = 1 using h00 * h11!
  have hprod_d : (d₁ 0 * d₂ 0) ^ m * (d₁ 1 * d₂ 1) ^ m = 1 := by rw [h00, h11, mul_one]
  have hprod_t : (d₁ 0 * τ * d₂ 1) ^ m * (d₁ 1 * τ * d₂ 0) ^ m = 1 := by rw [h01, h10, mul_one]
  have hrearr : (d₁ 0 * τ * d₂ 1) ^ m * (d₁ 1 * τ * d₂ 0) ^ m =
      ((d₁ 0 * d₂ 0) ^ m * (d₁ 1 * d₂ 1) ^ m) * τ ^ (2 * m) := by
    rw [pow_mul]
    ring
  rw [hrearr, hprod_d, one_mul] at hprod_t
  -- Therefore τ^(2*m) = 1, so f13Rat ∣ X^(2*m) - 1!
  have hroot_q : Polynomial.aeval τ (X ^ (2 * m) - 1 : ℚ[X]) = 0 := by
    simp [hprod_t]
  have hdvd : f13Rat ∣ (X ^ (2 * m) - 1 : ℚ[X]) := f13Rat_dvd_of_aeval_zero hτ _ hroot_q
  -- Evaluate divisibility at a non-unit real root r of f₁₃ (from Step 1), yielding |r| = 1, contradiction!
  rcases f13_root_classification.2.2 with ⟨r, hr_root, hr_abs_ne⟩
  rcases hdvd with ⟨h, hh⟩
  have hev_r := congrArg (Polynomial.aeval (r : ℂ)) hh
  have hf_r : Polynomial.aeval (r : ℂ) f13Rat = 0 := by
    have : Polynomial.aeval (r : ℂ) f13Rat = Polynomial.eval (r : ℂ) f13Complex := by
      rw [f13Complex_eq_map_rat, Polynomial.eval_map, Polynomial.aeval_def]
    rw [this, hr_root]
  simp only [map_sub, map_pow, map_one, map_mul, aeval_X, hf_r, zero_mul] at hev_r
  have hr_pow_c : (r : ℂ) ^ (2 * m) = 1 := sub_eq_zero.mp hev_r
  have hr_pow_r : r ^ (2 * m) = 1 := Complex.ofReal_injective (by exact_mod_cast hr_pow_c)
  have habs_pow : |r| ^ (2 * m) = 1 := by
    rw [← abs_pow, hr_pow_r, abs_one]
  have habs_eq : |r| = 1 := by
    have hpos : 0 < 2 * m := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : |r| ^ (2 * m) < 1 ^ (2 * m) := pow_lt_pow_left₀ hlt (abs_nonneg r) (by omega)
      rw [one_pow, habs_pow] at this; exact lt_irrefl 1 this
    · have : (1 : ℝ) ^ (2 * m) < |r| ^ (2 * m) := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
      rw [one_pow, habs_pow] at this; exact lt_irrefl 1 this
  exact hr_abs_ne habs_eq

end

end Cyclic13.Hadamard
