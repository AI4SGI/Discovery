import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Exact Algebraic Local Multiplicity 4 from Non-Vanishing Binary Quadratic Resultant

For any field `k` and any two binary quadratic forms
`Q₁(u, v) = a₁ u² + b₁ u v + c₁ v²` and `Q₂(u, v) = a₂ u² + b₂ u v + c₂ v²`
with nonzero Sylvester resultant
`Res(Q₁, Q₂) = (a₁ c₂ - a₂ c₁)² - (a₁ b₂ - a₂ b₁)(b₁ c₂ - b₂ c₁) ≠ 0`,
this module proves:
1. `det_sylvesterMatrix_eq_resultant`: the 4×4 Sylvester matrix on cubic multiples
   `{u Q₁, v Q₁, u Q₂, v Q₂}` has determinant `Res(Q₁, Q₂) ≠ 0`.
2. `finrank_mvPolynomial_quotient_eq_four`:
   `Module.finrank k (MvPolynomial (Fin 2) k ⧸ Ideal.span {Q₁, Q₂}) = 4`.
3. `finrank_mvPowerSeries_quotient_eq_four`:
   for EVERY pair of formal power series `F₁, F₂ : MvPowerSeries (Fin 2) k` whose
   degree-≤2 parts equal `sc • Q₁, sc • Q₂` (`sc ≠ 0`, e.g., `sc = 1/2`), every
   series of order ≥ 3 lies in `Ideal.span {F₁, F₂}` and
   `Module.finrank k (MvPowerSeries (Fin 2) k ⧸ Ideal.span {F₁, F₂}) = 4`.
-/

namespace Cyclic13.Multiplicity

open BigOperators Matrix

section ResultantAndSylvester

variable {k : Type*} [CommRing k]

/-- Sylvester resultant of two binary quadratic forms `a₁ u² + b₁ uv + c₁ v²` and
    `a₂ u² + b₂ uv + c₂ v²`. -/
def quadResultant (a₁ b₁ c₁ a₂ b₂ c₂ : k) : k :=
  (a₁ * c₂ - a₂ * c₁) ^ 2 - (a₁ * b₂ - a₂ * b₁) * (b₁ * c₂ - b₂ * c₁)

/-- The 4×4 Sylvester matrix expressing `{u Q₁, v Q₁, u Q₂, v Q₂}` in the cubic monomial
    basis `{u³, u² v, u v², v³}` (rows = generators, columns = cubic monomials). -/
def sylvesterMatrix (a₁ b₁ c₁ a₂ b₂ c₂ : k) : Matrix (Fin 4) (Fin 4) k :=
  !![a₁, b₁, c₁, 0;
     0,  a₁, b₁, c₁;
     a₂, b₂, c₂, 0;
     0,  a₂, b₂, c₂]

theorem det_sylvesterMatrix_eq_resultant (a₁ b₁ c₁ a₂ b₂ c₂ : k) :
    (sylvesterMatrix a₁ b₁ c₁ a₂ b₂ c₂).det = quadResultant a₁ b₁ c₁ a₂ b₂ c₂ := by
  rw [sylvesterMatrix, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, quadResultant]
  simp [Fin.succAbove]
  ring

end ResultantAndSylvester

section BinaryQuadraticAlgebra

variable {k : Type*} [Field k]

/-- Standard 6-vector `(0, 0, 0, a, b, c)` representing a quadratic form inside degree-≤2 space. -/
def quadVec6 (a b c : k) : Fin 6 → k :=
  ![0, 0, 0, a, b, c]

/-- Nonzero resultant implies the two quadratic coefficient vectors are linearly independent. -/
theorem linearIndependent_quadVec6 {a₁ b₁ c₁ a₂ b₂ c₂ : k}
    (hres : quadResultant a₁ b₁ c₁ a₂ b₂ c₂ ≠ 0) :
    LinearIndependent k ![quadVec6 a₁ b₁ c₁, quadVec6 a₂ b₂ c₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h3 : g 0 * a₁ + g 1 * a₂ = 0 := by
    have := congrFun hg 3
    simpa [Fin.sum_univ_two, quadVec6] using this
  have h4 : g 0 * b₁ + g 1 * b₂ = 0 := by
    have := congrFun hg 4
    simpa [Fin.sum_univ_two, quadVec6] using this
  have h5 : g 0 * c₁ + g 1 * c₂ = 0 := by
    have := congrFun hg 5
    simpa [Fin.sum_univ_two, quadVec6] using this
  have hg0 : g 0 = 0 := by
    by_contra hne
    have hm1 : g 0 * (a₁ * c₂ - a₂ * c₁) = 0 := by
      calc g 0 * (a₁ * c₂ - a₂ * c₁)
          = c₂ * (g 0 * a₁ + g 1 * a₂) - a₂ * (g 0 * c₁ + g 1 * c₂) := by ring
        _ = 0 := by rw [h3, h5]; ring
    have hm2 : g 0 * (a₁ * b₂ - a₂ * b₁) = 0 := by
      calc g 0 * (a₁ * b₂ - a₂ * b₁)
          = b₂ * (g 0 * a₁ + g 1 * a₂) - a₂ * (g 0 * b₁ + g 1 * b₂) := by ring
        _ = 0 := by rw [h3, h4]; ring
    have h1 : a₁ * c₂ - a₂ * c₁ = 0 := (mul_eq_zero.mp hm1).resolve_left hne
    have h2 : a₁ * b₂ - a₂ * b₁ = 0 := (mul_eq_zero.mp hm2).resolve_left hne
    apply hres
    simp [quadResultant, h1, h2]
  have hg1 : g 1 = 0 := by
    by_contra hne
    have hm1 : g 1 * (a₁ * c₂ - a₂ * c₁) = 0 := by
      calc g 1 * (a₁ * c₂ - a₂ * c₁)
          = a₁ * (g 0 * c₁ + g 1 * c₂) - c₁ * (g 0 * a₁ + g 1 * a₂) := by ring
        _ = 0 := by rw [h3, h5]; ring
    have hm2 : g 1 * (a₁ * b₂ - a₂ * b₁) = 0 := by
      calc g 1 * (a₁ * b₂ - a₂ * b₁)
          = a₁ * (g 0 * b₁ + g 1 * b₂) - b₁ * (g 0 * a₁ + g 1 * a₂) := by ring
        _ = 0 := by rw [h3, h4]; ring
    have h1 : a₁ * c₂ - a₂ * c₁ = 0 := (mul_eq_zero.mp hm1).resolve_left hne
    have h2 : a₁ * b₂ - a₂ * b₁ = 0 := (mul_eq_zero.mp hm2).resolve_left hne
    apply hres
    simp [quadResultant, h1, h2]
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

theorem finrank_span_quadVec6 {a₁ b₁ c₁ a₂ b₂ c₂ : k}
    (hres : quadResultant a₁ b₁ c₁ a₂ b₂ c₂ ≠ 0) :
    Module.finrank k (Submodule.span k ({quadVec6 a₁ b₁ c₁, quadVec6 a₂ b₂ c₂} : Set (Fin 6 → k))) = 2 := by
  have hli := linearIndependent_quadVec6 hres
  have hrange : Set.range ![quadVec6 a₁ b₁ c₁, quadVec6 a₂ b₂ c₂] =
      {quadVec6 a₁ b₁ c₁, quadVec6 a₂ b₂ c₂} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

theorem finrank_quotient_quadVec6 {a₁ b₁ c₁ a₂ b₂ c₂ : k}
    (hres : quadResultant a₁ b₁ c₁ a₂ b₂ c₂ ≠ 0) :
    Module.finrank k ((Fin 6 → k) ⧸
      Submodule.span k ({quadVec6 a₁ b₁ c₁, quadVec6 a₂ b₂ c₂} : Set (Fin 6 → k))) = 4 := by
  set S := Submodule.span k ({quadVec6 a₁ b₁ c₁, quadVec6 a₂ b₂ c₂} : Set (Fin 6 → k))
  have hadd := Submodule.finrank_quotient_add_finrank S
  have hS : Module.finrank k S = 2 := finrank_span_quadVec6 hres
  have h6 : Module.finrank k (Fin 6 → k) = 6 := by simp
  omega

/-- Explicit inverse rows of the 4×4 Sylvester matrix: for each cubic monomial `j : Fin 4`
    (`0: u³`, `1: u²v`, `2: uv²`, `3: v³`), returns `(p₀, p₁, q₀, q₁)` such that
    `(p₀ u + p₁ v) Q₁ + (q₀ u + q₁ v) Q₂ = mon_j`. -/
noncomputable def cubicDecompCoeffs (a₁ b₁ c₁ a₂ b₂ c₂ : k) (j : Fin 4) : Fin 4 → k :=
  fun i => (sylvesterMatrix a₁ b₁ c₁ a₂ b₂ c₂)⁻¹ j i

theorem cubicDecomp_spec {a₁ b₁ c₁ a₂ b₂ c₂ : k}
    (hres : quadResultant a₁ b₁ c₁ a₂ b₂ c₂ ≠ 0) (j : Fin 4) :
    let w := cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ j
    (w 0 * a₁ + w 2 * a₂ = if j = 0 then 1 else 0) ∧
    (w 0 * b₁ + w 1 * a₁ + w 2 * b₂ + w 3 * a₂ = if j = 1 then 1 else 0) ∧
    (w 0 * c₁ + w 1 * b₁ + w 2 * c₂ + w 3 * b₂ = if j = 2 then 1 else 0) ∧
    (w 1 * c₁ + w 3 * c₂ = if j = 3 then 1 else 0) := by
  set S := sylvesterMatrix a₁ b₁ c₁ a₂ b₂ c₂
  have hdet : IsUnit S.det := by
    rw [det_sylvesterMatrix_eq_resultant]
    exact isUnit_iff_ne_zero.mpr hres
  have hmul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  have hentry : ∀ col : Fin 4, ∑ i : Fin 4, S⁻¹ j i * S i col = if j = col then 1 else 0 := by
    intro col
    have h := congrFun (congrFun hmul j) col
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hentry 0
    rw [Fin.sum_univ_four] at h
    simpa [cubicDecompCoeffs, S, sylvesterMatrix] using h
  · have h := hentry 1
    rw [Fin.sum_univ_four] at h
    simpa [cubicDecompCoeffs, S, sylvesterMatrix] using h
  · have h := hentry 2
    rw [Fin.sum_univ_four] at h
    simpa [cubicDecompCoeffs, S, sylvesterMatrix] using h
  · have h := hentry 3
    rw [Fin.sum_univ_four] at h
    simpa [cubicDecompCoeffs, S, sylvesterMatrix] using h

/-! ### Part 1: Multiplicity 4 in `MvPolynomial (Fin 2) k` -/

/-- Binary quadratic form `a u² + b u v + c v²` in `MvPolynomial (Fin 2) k`. -/
noncomputable def quadMvPoly (a b c : k) : MvPolynomial (Fin 2) k :=
  MvPolynomial.C a * MvPolynomial.X 0 ^ 2 +
  MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 1 +
  MvPolynomial.C c * MvPolynomial.X 1 ^ 2

/-- Helper multi-index `⟨m, n⟩` in `Fin 2 →₀ ℕ`. -/
noncomputable def deg2 (m n : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) n

@[simp] theorem deg2_zero (m n : ℕ) : deg2 m n 0 = m := by simp [deg2]
@[simp] theorem deg2_one (m n : ℕ) : deg2 m n 1 = n := by simp [deg2]

theorem deg2_eq_self (d : Fin 2 →₀ ℕ) : deg2 (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> simp [deg2]

theorem deg2_add (m₁ n₁ m₂ n₂ : ℕ) : deg2 m₁ n₁ + deg2 m₂ n₂ = deg2 (m₁ + m₂) (n₁ + n₂) := by
  ext i
  fin_cases i <;> simp [deg2]

/-- Extract the 6 coefficients of total degree ≤ 2 of `p : MvPolynomial (Fin 2) k`. -/
noncomputable def trunc3Poly : MvPolynomial (Fin 2) k →ₗ[k] (Fin 6 → k) where
  toFun p := ![p.coeff (deg2 0 0), p.coeff (deg2 1 0),
               p.coeff (deg2 0 1), p.coeff (deg2 2 0),
               p.coeff (deg2 1 1), p.coeff (deg2 0 2)]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp

theorem monomial_cubic_mem_span {a₁ b₁ c₁ a₂ b₂ c₂ : k}
    (hres : quadResultant a₁ b₁ c₁ a₂ b₂ c₂ ≠ 0) :
    let Q₁ := quadMvPoly a₁ b₁ c₁
    let Q₂ := quadMvPoly a₂ b₂ c₂
    let I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {Q₁, Q₂}
    MvPolynomial.X 0 ^ 3 ∈ I ∧
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ∈ I ∧
    MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 ∈ I ∧
    MvPolynomial.X 1 ^ 3 ∈ I := by
  intro Q₁ Q₂ I
  have hgen : ∀ j : Fin 4,
      let w := cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ j
      (MvPolynomial.C (w 0) * MvPolynomial.X 0 + MvPolynomial.C (w 1) * MvPolynomial.X 1) * Q₁ +
      (MvPolynomial.C (w 2) * MvPolynomial.X 0 + MvPolynomial.C (w 3) * MvPolynomial.X 1) * Q₂ =
      (if j = 0 then MvPolynomial.X 0 ^ 3 else 0) +
      (if j = 1 then MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 else 0) +
      (if j = 2 then MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 else 0) +
      (if j = 3 then MvPolynomial.X 1 ^ 3 else 0) := by
    intro j
    rcases cubicDecomp_spec hres j with ⟨h0, h1, h2, h3⟩
    set w := cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ j
    have hexpand :
        (MvPolynomial.C (w 0) * MvPolynomial.X 0 + MvPolynomial.C (w 1) * MvPolynomial.X 1) * Q₁ +
        (MvPolynomial.C (w 2) * MvPolynomial.X 0 + MvPolynomial.C (w 3) * MvPolynomial.X 1) * Q₂ =
        MvPolynomial.C (w 0 * a₁ + w 2 * a₂) * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C (w 0 * b₁ + w 1 * a₁ + w 2 * b₂ + w 3 * a₂) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) +
        MvPolynomial.C (w 0 * c₁ + w 1 * b₁ + w 2 * c₂ + w 3 * b₂) * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) +
        MvPolynomial.C (w 1 * c₁ + w 3 * c₂) * MvPolynomial.X 1 ^ 3 := by
      simp only [Q₁, Q₂, quadMvPoly, map_add, map_mul]
      ring
    dsimp only
    rw [hexpand, h0, h1, h2, h3]
    fin_cases j <;> simp
  have hmem : ∀ j : Fin 4,
      (MvPolynomial.C (cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ j 0) * MvPolynomial.X 0 +
       MvPolynomial.C (cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ j 1) * MvPolynomial.X 1) * Q₁ +
      (MvPolynomial.C (cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ j 2) * MvPolynomial.X 0 +
       MvPolynomial.C (cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ j 3) * MvPolynomial.X 1) * Q₂ ∈ I := by
    intro j
    apply Ideal.add_mem
    · exact Ideal.mul_mem_left I _ (Ideal.subset_span (Set.mem_insert Q₁ _))
    · exact Ideal.mul_mem_left I _ (Ideal.subset_span (Set.mem_insert_of_mem Q₁ (Set.mem_singleton Q₂)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hmem 0; rw [hgen 0] at h; simpa using h
  · have h := hmem 1; rw [hgen 1] at h; simpa using h
  · have h := hmem 2; rw [hgen 2] at h; simpa using h
  · have h := hmem 3; rw [hgen 3] at h; simpa using h

theorem monomial_ge3_mem_span {a₁ b₁ c₁ a₂ b₂ c₂ : k}
    (hres : quadResultant a₁ b₁ c₁ a₂ b₂ c₂ ≠ 0)
    (d : Fin 2 →₀ ℕ) (hd : 3 ≤ d 0 + d 1) (r : k) :
    MvPolynomial.monomial d r ∈
      (Ideal.span {quadMvPoly a₁ b₁ c₁, quadMvPoly a₂ b₂ c₂} : Ideal (MvPolynomial (Fin 2) k)) := by
  set I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {quadMvPoly a₁ b₁ c₁, quadMvPoly a₂ b₂ c₂}
  rcases monomial_cubic_mem_span hres with ⟨h30, h21, h12, h03⟩
  have hmon : MvPolynomial.monomial d r =
      MvPolynomial.C r * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) := by
    conv_lhs => rw [← deg2_eq_self d]
    rw [deg2, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
  rw [hmon]
  have hsplit : MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) ∈ I := by
    by_cases h0 : 3 ≤ d 0
    · rw [show d 0 = (d 0 - 3) + 3 by omega, pow_add]
      have : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (d 0 - 3) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ d 1 =
          (MvPolynomial.X 0 ^ (d 0 - 3) * MvPolynomial.X 1 ^ d 1) * MvPolynomial.X 0 ^ 3 := by ring
      rw [this]; exact Ideal.mul_mem_left I _ h30
    · by_cases h1 : d 0 = 2
      · rw [h1, show d 1 = (d 1 - 1) + 1 by omega, pow_add, pow_one]
        have : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 * (MvPolynomial.X 1 ^ (d 1 - 1) * MvPolynomial.X 1) =
            MvPolynomial.X 1 ^ (d 1 - 1) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) := by ring
        rw [this]; exact Ideal.mul_mem_left I _ h21
      · by_cases h2 : d 0 = 1
        · rw [h2, pow_one, show d 1 = (d 1 - 2) + 2 by omega, pow_add]
          have : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * (MvPolynomial.X 1 ^ (d 1 - 2) * MvPolynomial.X 1 ^ 2) =
              MvPolynomial.X 1 ^ (d 1 - 2) * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) := by ring
          rw [this]; exact Ideal.mul_mem_left I _ h12
        · have hx0 : d 0 = 0 := by omega
          rw [hx0, pow_zero, one_mul, show d 1 = (d 1 - 3) + 3 by omega, pow_add]
          exact Ideal.mul_mem_left I _ h03
  rw [mul_assoc]
  exact Ideal.mul_mem_left I _ hsplit

/-- Exact multiplicity 4 for the homogeneous quotient `k[u, v] / (Q₁, Q₂)`. -/
theorem finrank_mvPolynomial_quotient_eq_four {a₁ b₁ c₁ a₂ b₂ c₂ : k}
    (hres : quadResultant a₁ b₁ c₁ a₂ b₂ c₂ ≠ 0) :
    Module.finrank k (MvPolynomial (Fin 2) k ⧸
      Ideal.span ({quadMvPoly a₁ b₁ c₁, quadMvPoly a₂ b₂ c₂} : Set (MvPolynomial (Fin 2) k))) = 4 := by
  set Q₁ := quadMvPoly a₁ b₁ c₁
  set Q₂ := quadMvPoly a₂ b₂ c₂
  set I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {Q₁, Q₂}
  set S : Submodule k (Fin 6 → k) := Submodule.span k {quadVec6 a₁ b₁ c₁, quadVec6 a₂ b₂ c₂}
  let ψ : MvPolynomial (Fin 2) k →ₗ[k] ((Fin 6 → k) ⧸ S) := S.mkQ.comp trunc3Poly
  have hcoeff_mul_quad : ∀ (p : MvPolynomial (Fin 2) k) (a b c : k),
      trunc3Poly (p * quadMvPoly a b c) = p.coeff 0 • quadVec6 a b c := by
    intro p a b c
    have hcoeff_q : ∀ d : Fin 2 →₀ ℕ,
        (quadMvPoly a b c).coeff d =
        if d = deg2 2 0 then a else if d = deg2 1 1 then b else if d = deg2 0 2 then c else 0 := by
      intro d
      have hq : quadMvPoly a b c =
          MvPolynomial.monomial (deg2 2 0) a + MvPolynomial.monomial (deg2 1 1) b +
          MvPolynomial.monomial (deg2 0 2) c := by
        have h20 : Finsupp.single (0 : Fin 2) 2 = deg2 2 0 := by ext i; fin_cases i <;> simp [deg2]
        have h02 : Finsupp.single (1 : Fin 2) 2 = deg2 0 2 := by ext i; fin_cases i <;> simp [deg2]
        have h11 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 = deg2 1 1 := rfl
        rw [quadMvPoly, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one, h20, h02]
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.monomial_mul_monomial, mul_one, h11]
      rw [hq, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply, add_apply,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases h1 : d = deg2 2 0
      · subst h1
        have hne1 : deg2 2 0 ≠ deg2 1 1 := fun h => by have := congrArg (fun f => f 0) h; simp at this
        have hne2 : deg2 2 0 ≠ deg2 0 2 := fun h => by have := congrArg (fun f => f 0) h; simp at this
        simp [hne1, hne2, hne1.symm, hne2.symm]
      · by_cases h2 : d = deg2 1 1
        · subst h2
          have hne0 : deg2 1 1 ≠ deg2 2 0 := fun h => by have := congrArg (fun f => f 0) h; simp at this
          have hne2 : deg2 1 1 ≠ deg2 0 2 := fun h => by have := congrArg (fun f => f 0) h; simp at this
          simp [hne0, hne2, hne0.symm, hne2.symm]
        · by_cases h3 : d = deg2 0 2
          · subst h3
            have hne0 : deg2 0 2 ≠ deg2 2 0 := fun h => by have := congrArg (fun f => f 0) h; simp at this
            have hne1 : deg2 0 2 ≠ deg2 1 1 := fun h => by have := congrArg (fun f => f 0) h; simp at this
            simp [hne0, hne1, hne0.symm, hne1.symm]
          · simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, h1, h2, h3]
    have hmul_c : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 ≤ 2 →
        (p * quadMvPoly a b c).coeff d =
        p.coeff 0 * (quadMvPoly a b c).coeff d := by
      intro d hd
      rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, d)]
      · intro x hx hne
        have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
        have h0 : x.1 0 + x.2 0 = d 0 := congrArg (fun f => f 0) hsum
        have h1 : x.1 1 + x.2 1 = d 1 := congrArg (fun f => f 1) hsum
        by_cases hx1 : x.1 = 0
        · exfalso; apply hne
          exact Prod.ext hx1 (by rw [← hsum, hx1, zero_add])
        · have hx1_pos : 0 < x.1 0 + x.1 1 := by
            by_contra h0'
            apply hx1
            ext i; fin_cases i <;> simp <;> omega
          have hx2_lt : x.2 0 + x.2 1 < 2 := by omega
          have hq0 : (quadMvPoly a b c).coeff x.2 = 0 := by
            rw [hcoeff_q]
            have hne1 : x.2 ≠ deg2 2 0 := fun h => by rw [h] at hx2_lt; simp at hx2_lt
            have hne2 : x.2 ≠ deg2 1 1 := fun h => by rw [h] at hx2_lt; simp at hx2_lt
            have hne3 : x.2 ≠ deg2 0 2 := fun h => by rw [h] at hx2_lt; simp at hx2_lt
            simp [hne1, hne2, hne3]
          rw [hq0, mul_zero]
      · intro hnot
        exfalso; exact hnot (Finset.mem_antidiagonal.mpr (zero_add d))
    ext i
    fin_cases i
    · change (p * quadMvPoly a b c).coeff (deg2 0 0) = _
      rw [hmul_c _ (by simp), hcoeff_q]
      have h1 : deg2 0 0 ≠ deg2 2 0 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      have h2 : deg2 0 0 ≠ deg2 1 1 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      have h3 : deg2 0 0 ≠ deg2 0 2 := fun h => by have := congrArg (fun f => f 1) h; simp at this
      simp [quadVec6, h1, h2, h3]
    · change (p * quadMvPoly a b c).coeff (deg2 1 0) = _
      rw [hmul_c _ (by simp), hcoeff_q]
      have h1 : deg2 1 0 ≠ deg2 2 0 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      have h2 : deg2 1 0 ≠ deg2 1 1 := fun h => by have := congrArg (fun f => f 1) h; simp at this
      have h3 : deg2 1 0 ≠ deg2 0 2 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      simp [quadVec6, h1, h2, h3]
    · change (p * quadMvPoly a b c).coeff (deg2 0 1) = _
      rw [hmul_c _ (by simp), hcoeff_q]
      have h1 : deg2 0 1 ≠ deg2 2 0 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      have h2 : deg2 0 1 ≠ deg2 1 1 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      have h3 : deg2 0 1 ≠ deg2 0 2 := fun h => by have := congrArg (fun f => f 1) h; simp at this
      simp [quadVec6, h1, h2, h3]
    · change (p * quadMvPoly a b c).coeff (deg2 2 0) = _
      rw [hmul_c _ (by simp), hcoeff_q]
      simp [quadVec6]
    · change (p * quadMvPoly a b c).coeff (deg2 1 1) = _
      rw [hmul_c _ (by simp), hcoeff_q]
      have h1 : deg2 1 1 ≠ deg2 2 0 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      simp [quadVec6, h1]
    · change (p * quadMvPoly a b c).coeff (deg2 0 2) = _
      rw [hmul_c _ (by simp), hcoeff_q]
      have h1 : deg2 0 2 ≠ deg2 2 0 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      have h2 : deg2 0 2 ≠ deg2 1 1 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      simp [quadVec6, h1, h2]
  have htrunc_surj : Function.Surjective (trunc3Poly (k := k)) := by
    intro v
    refine ⟨MvPolynomial.monomial (deg2 0 0) (v 0) + MvPolynomial.monomial (deg2 1 0) (v 1) +
            MvPolynomial.monomial (deg2 0 1) (v 2) + MvPolynomial.monomial (deg2 2 0) (v 3) +
            MvPolynomial.monomial (deg2 1 1) (v 4) + MvPolynomial.monomial (deg2 0 2) (v 5), ?_⟩
    have hne : ∀ m₁ n₁ m₂ n₂ : ℕ, (m₁ ≠ m₂ ∨ n₁ ≠ n₂) → deg2 m₁ n₁ ≠ deg2 m₂ n₂ := by
      intro m₁ n₁ m₂ n₂ h heq
      rcases h with h | h
      · exact h (by simpa using congrArg (fun f => f 0) heq)
      · exact h (by simpa using congrArg (fun f => f 1) heq)
    ext i
    fin_cases i <;>
    · simp only [trunc3Poly, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_add,
        MvPolynomial.coeff_monomial]
      simp [hne]
  have hψ_surj : Function.Surjective ψ := (Submodule.mkQ_surjective S).comp htrunc_surj
  have hker : LinearMap.ker ψ = I.restrictScalars k := by
    ext p
    simp only [LinearMap.mem_ker, ψ, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]
    constructor
    · intro hp
      rw [Submodule.mem_span_pair] at hp
      rcases hp with ⟨l₁, l₂, hl⟩
      set r := p - MvPolynomial.C l₁ * Q₁ - MvPolynomial.C l₂ * Q₂
      have hr_trunc : trunc3Poly r = 0 := by
        simp only [r, Q₁, Q₂, map_sub, hcoeff_mul_quad, MvPolynomial.coeff_zero_C]
        rw [← hl]
        abel
      have hr_deg : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < 3 → r.coeff d = 0 := by
        intro d hd
        have h0 : r.coeff (deg2 0 0) = 0 := congrFun hr_trunc 0
        have h1 : r.coeff (deg2 1 0) = 0 := congrFun hr_trunc 1
        have h2 : r.coeff (deg2 0 1) = 0 := congrFun hr_trunc 2
        have h3 : r.coeff (deg2 2 0) = 0 := congrFun hr_trunc 3
        have h4 : r.coeff (deg2 1 1) = 0 := congrFun hr_trunc 4
        have h5 : r.coeff (deg2 0 2) = 0 := congrFun hr_trunc 5
        rw [← deg2_eq_self d]
        match h0v : d 0, h1v : d 1 with
        | 0, 0 => exact h0
        | 1, 0 => exact h1
        | 0, 1 => exact h2
        | 2, 0 => exact h3
        | 1, 1 => exact h4
        | 0, 2 => exact h5
        | _ + 3, _ => omega
        | _, _ + 3 => omega
        | 2, _ + 1 => omega
        | _ + 1, 2 => omega
      have hr_mem : r ∈ I := by
        rw [r.as_sum]
        refine Submodule.sum_mem I (fun d _ => ?_)
        by_cases hlt : d 0 + d 1 < 3
        · rw [hr_deg d hlt, map_zero]; exact I.zero_mem
        · exact monomial_ge3_mem_span hres d (by omega) (r.coeff d)
      have hp_eq : p = r + MvPolynomial.C l₁ * Q₁ + MvPolynomial.C l₂ * Q₂ := by simp only [r]; ring
      rw [hp_eq]
      refine Ideal.add_mem I (Ideal.add_mem I hr_mem ?_) ?_
      · exact Ideal.mul_mem_left I _ (Ideal.subset_span (Set.mem_insert Q₁ _))
      · exact Ideal.mul_mem_left I _ (Ideal.subset_span (Set.mem_insert_of_mem Q₁ (Set.mem_singleton Q₂)))
    · intro hp
      rw [Ideal.mem_span_pair] at hp
      rcases hp with ⟨A, B, rfl⟩
      rw [map_add, hcoeff_mul_quad, hcoeff_mul_quad]
      exact Submodule.add_mem S
        (Submodule.smul_mem S _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem S _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have heq1 : (MvPolynomial (Fin 2) k ⧸ I) ≃ₗ[k] (MvPolynomial (Fin 2) k ⧸ LinearMap.ker ψ) :=
    Submodule.quotEquivOfEq (I.restrictScalars k) (LinearMap.ker ψ) hker.symm
  have heq2 : (MvPolynomial (Fin 2) k ⧸ LinearMap.ker ψ) ≃ₗ[k] ((Fin 6 → k) ⧸ S) :=
    LinearMap.quotKerEquivOfSurjective ψ hψ_surj
  rw [(heq1.trans heq2).finrank_eq]
  exact finrank_quotient_quadVec6 hres

/-! ### Part 2: Formal Power Series Multiplicity 4 in `MvPowerSeries (Fin 2) k` -/

/-- Order ≥ `n` predicate for a bivariate formal power series. -/
def HasOrderAtLeast (n : ℕ) (f : MvPowerSeries (Fin 2) k) : Prop :=
  ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < n → MvPowerSeries.coeff d f = 0

/-- Extract the 6 coefficients of total degree ≤ 2 of `f : MvPowerSeries (Fin 2) k`. -/
noncomputable def trunc3PS : MvPowerSeries (Fin 2) k →ₗ[k] (Fin 6 → k) where
  toFun f := ![MvPowerSeries.coeff (deg2 0 0) f, MvPowerSeries.coeff (deg2 1 0) f,
               MvPowerSeries.coeff (deg2 0 1) f, MvPowerSeries.coeff (deg2 2 0) f,
               MvPowerSeries.coeff (deg2 1 1) f, MvPowerSeries.coeff (deg2 0 2) f]
  map_add' f g := by ext i; fin_cases i <;> simp
  map_smul' r f := by ext i; fin_cases i <;> simp

/-- Binary quadratic form inside `MvPowerSeries (Fin 2) k`. -/
noncomputable def quadPS (a b c : k) : MvPowerSeries (Fin 2) k :=
  MvPowerSeries.C a * MvPowerSeries.X 0 ^ 2 +
  MvPowerSeries.C b * MvPowerSeries.X 0 * MvPowerSeries.X 1 +
  MvPowerSeries.C c * MvPowerSeries.X 1 ^ 2

private theorem quadPS_eq_monomials (a b c : k) :
    quadPS a b c =
      MvPowerSeries.monomial (deg2 2 0) a + MvPowerSeries.monomial (deg2 1 1) b +
      MvPowerSeries.monomial (deg2 0 2) c := by
  have h20 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1 = deg2 2 0 := by
    ext i; fin_cases i <;> simp [deg2]
  have h02 : Finsupp.single (1 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 = deg2 0 2 := by
    ext i; fin_cases i <;> simp [deg2]
  have h11 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 = deg2 1 1 := rfl
  simp only [quadPS, pow_two, MvPowerSeries.X_def, ← MvPowerSeries.monomial_zero_eq_C_apply,
    MvPowerSeries.monomial_mul_monomial, mul_one, zero_add, h20, h02, h11]

theorem coeff_quadPS (a b c : k) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (quadPS a b c) =
      if d = deg2 2 0 then a else if d = deg2 1 1 then b else if d = deg2 0 2 then c else 0 := by
  rw [quadPS_eq_monomials, map_add, map_add, MvPowerSeries.coeff_monomial,
    MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
  by_cases h1 : d = deg2 2 0
  · subst h1
    have hne1 : deg2 2 0 ≠ deg2 1 1 := fun h => by have := congrArg (fun f => f 0) h; simp at this
    have hne2 : deg2 2 0 ≠ deg2 0 2 := fun h => by have := congrArg (fun f => f 0) h; simp at this
    simp [hne1, hne2]
  · by_cases h2 : d = deg2 1 1
    · subst h2
      have hne0 : deg2 1 1 ≠ deg2 2 0 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      have hne2 : deg2 1 1 ≠ deg2 0 2 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      simp [hne0, hne2]
    · by_cases h3 : d = deg2 0 2
      · subst h3
        have hne0 : deg2 0 2 ≠ deg2 2 0 := fun h => by have := congrArg (fun f => f 0) h; simp at this
        have hne1 : deg2 0 2 ≠ deg2 1 1 := fun h => by have := congrArg (fun f => f 0) h; simp at this
        simp [hne0, hne1]
      · simp [h1, h2, h3]

/-- Homogeneous part of total degree `n` of a formal power series. -/
noncomputable def homPart (n : ℕ) (f : MvPowerSeries (Fin 2) k) : MvPowerSeries (Fin 2) k :=
  fun d => if d 0 + d 1 = n then MvPowerSeries.coeff d f else 0

theorem hasOrder_mul_of_hasOrder {m n : ℕ} {f g : MvPowerSeries (Fin 2) k}
    (hf : HasOrderAtLeast m f) (hg : HasOrderAtLeast n g) :
    HasOrderAtLeast (m + n) (f * g) := by
  intro d hd
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
  have h0 : x.1 0 + x.2 0 = d 0 := congrArg (fun u => u 0) hsum
  have h1 : x.1 1 + x.2 1 = d 1 := congrArg (fun u => u 1) hsum
  by_cases hlt1 : x.1 0 + x.1 1 < m
  · rw [hf x.1 hlt1, zero_mul]
  · have hlt2 : x.2 0 + x.2 1 < n := by omega
    rw [hg x.2 hlt2, mul_zero]

/-- Explicit single-step homogeneous solver: given `H`, produces `(A, B)` supported in degree
    `n + 1` with `A * Q₁ + B * Q₂ = homPart (n + 3) H`. -/
noncomputable def homStep (a₁ b₁ c₁ a₂ b₂ c₂ : k) (n : ℕ) (H : MvPowerSeries (Fin 2) k) :
    MvPowerSeries (Fin 2) k × MvPowerSeries (Fin 2) k :=
  let stepTerm (i : ℕ) : MvPowerSeries (Fin 2) k × MvPowerSeries (Fin 2) k :=
    let j := n + 3 - i
    let coeffVal := MvPowerSeries.coeff (deg2 i j) H
    if 3 ≤ i then
      let w := cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0
      (MvPowerSeries.monomial (deg2 (i - 3 + 1) j) (coeffVal * w 0) +
       MvPowerSeries.monomial (deg2 (i - 3) (j + 1)) (coeffVal * w 1),
       MvPowerSeries.monomial (deg2 (i - 3 + 1) j) (coeffVal * w 2) +
       MvPowerSeries.monomial (deg2 (i - 3) (j + 1)) (coeffVal * w 3))
    else if i = 2 then
      let w := cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 1
      (MvPowerSeries.monomial (deg2 1 (j - 1)) (coeffVal * w 0) +
       MvPowerSeries.monomial (deg2 0 j) (coeffVal * w 1),
       MvPowerSeries.monomial (deg2 1 (j - 1)) (coeffVal * w 2) +
       MvPowerSeries.monomial (deg2 0 j) (coeffVal * w 3))
    else if i = 1 then
      let w := cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 2
      (MvPowerSeries.monomial (deg2 1 (j - 2)) (coeffVal * w 0) +
       MvPowerSeries.monomial (deg2 0 (j - 1)) (coeffVal * w 1),
       MvPowerSeries.monomial (deg2 1 (j - 2)) (coeffVal * w 2) +
       MvPowerSeries.monomial (deg2 0 (j - 1)) (coeffVal * w 3))
    else
      let w := cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3
      (MvPowerSeries.monomial (deg2 1 (j - 3)) (coeffVal * w 0) +
       MvPowerSeries.monomial (deg2 0 (j - 2)) (coeffVal * w 1),
       MvPowerSeries.monomial (deg2 1 (j - 3)) (coeffVal * w 2) +
       MvPowerSeries.monomial (deg2 0 (j - 2)) (coeffVal * w 3))
  (∑ i ∈ Finset.range (n + 4), (stepTerm i).1, ∑ i ∈ Finset.range (n + 4), (stepTerm i).2)

private theorem cubic_ps_identity {a₁ b₁ c₁ a₂ b₂ c₂ : k}
    (hres : quadResultant a₁ b₁ c₁ a₂ b₂ c₂ ≠ 0) (j : Fin 4) :
    let w := cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ j
    (MvPowerSeries.monomial (deg2 1 0) (w 0) + MvPowerSeries.monomial (deg2 0 1) (w 1)) * quadPS a₁ b₁ c₁ +
    (MvPowerSeries.monomial (deg2 1 0) (w 2) + MvPowerSeries.monomial (deg2 0 1) (w 3)) * quadPS a₂ b₂ c₂ =
    MvPowerSeries.monomial (match j.val with | 0 => deg2 3 0 | 1 => deg2 2 1 | 2 => deg2 1 2 | _ => deg2 0 3) 1 := by
  intro w
  rcases cubicDecomp_spec hres j with ⟨h0, h1, h2, h3⟩
  rw [quadPS_eq_monomials a₁ b₁ c₁, quadPS_eq_monomials a₂ b₂ c₂]
  simp only [add_mul, mul_add, MvPowerSeries.monomial_mul_monomial, deg2_add]
  have hcomb :
      MvPowerSeries.monomial (deg2 (1 + 2) (0 + 0)) (w 0 * a₁) +
          MvPowerSeries.monomial (deg2 (0 + 2) (1 + 0)) (w 1 * a₁) +
        (MvPowerSeries.monomial (deg2 (1 + 1) (0 + 1)) (w 0 * b₁) +
          MvPowerSeries.monomial (deg2 (0 + 1) (1 + 1)) (w 1 * b₁)) +
        (MvPowerSeries.monomial (deg2 (1 + 0) (0 + 2)) (w 0 * c₁) +
          MvPowerSeries.monomial (deg2 (0 + 0) (1 + 2)) (w 1 * c₁)) +
      (MvPowerSeries.monomial (deg2 (1 + 2) (0 + 0)) (w 2 * a₂) +
          MvPowerSeries.monomial (deg2 (0 + 2) (1 + 0)) (w 3 * a₂) +
        (MvPowerSeries.monomial (deg2 (1 + 1) (0 + 1)) (w 2 * b₂) +
          MvPowerSeries.monomial (deg2 (0 + 1) (1 + 1)) (w 3 * b₂)) +
        (MvPowerSeries.monomial (deg2 (1 + 0) (0 + 2)) (w 2 * c₂) +
          MvPowerSeries.monomial (deg2 (0 + 0) (1 + 2)) (w 3 * c₂))) =
      MvPowerSeries.monomial (deg2 3 0) (w 0 * a₁ + w 2 * a₂) +
      MvPowerSeries.monomial (deg2 2 1) (w 0 * b₁ + w 1 * a₁ + w 2 * b₂ + w 3 * a₂) +
      MvPowerSeries.monomial (deg2 1 2) (w 0 * c₁ + w 1 * b₁ + w 2 * c₂ + w 3 * b₂) +
      MvPowerSeries.monomial (deg2 0 3) (w 1 * c₁ + w 3 * c₂) := by
    simp only [show 1 + 2 = 3 by rfl, show 0 + 2 = 2 by rfl, show 1 + 1 = 2 by rfl,
      show 0 + 1 = 1 by rfl, show 1 + 0 = 1 by rfl, show 0 + 0 = 0 by rfl, map_add]
    abel
  rw [hcomb, h0, h1, h2, h3]
  fin_cases j <;> simp

theorem homStep_spec {a₁ b₁ c₁ a₂ b₂ c₂ : k}
    (hres : quadResultant a₁ b₁ c₁ a₂ b₂ c₂ ≠ 0)
    (n : ℕ) (H : MvPowerSeries (Fin 2) k) :
    let AB := homStep a₁ b₁ c₁ a₂ b₂ c₂ n H
    (∀ d : Fin 2 →₀ ℕ, d 0 + d 1 ≠ n + 1 →
      MvPowerSeries.coeff d AB.1 = 0 ∧ MvPowerSeries.coeff d AB.2 = 0) ∧
    (AB.1 * quadPS a₁ b₁ c₁ + AB.2 * quadPS a₂ b₂ c₂ = homPart (n + 3) H) := by
  intro AB
  have hterm : ∀ i ∈ Finset.range (n + 4),
      let j := n + 3 - i
      let coeffVal := MvPowerSeries.coeff (deg2 i j) H
      let pair : MvPowerSeries (Fin 2) k × MvPowerSeries (Fin 2) k :=
        if 3 ≤ i then
          let w := cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0
          (MvPowerSeries.monomial (deg2 (i - 3 + 1) j) (coeffVal * w 0) +
           MvPowerSeries.monomial (deg2 (i - 3) (j + 1)) (coeffVal * w 1),
           MvPowerSeries.monomial (deg2 (i - 3 + 1) j) (coeffVal * w 2) +
           MvPowerSeries.monomial (deg2 (i - 3) (j + 1)) (coeffVal * w 3))
        else if i = 2 then
          let w := cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 1
          (MvPowerSeries.monomial (deg2 1 (j - 1)) (coeffVal * w 0) +
           MvPowerSeries.monomial (deg2 0 j) (coeffVal * w 1),
           MvPowerSeries.monomial (deg2 1 (j - 1)) (coeffVal * w 2) +
           MvPowerSeries.monomial (deg2 0 j) (coeffVal * w 3))
        else if i = 1 then
          let w := cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 2
          (MvPowerSeries.monomial (deg2 1 (j - 2)) (coeffVal * w 0) +
           MvPowerSeries.monomial (deg2 0 (j - 1)) (coeffVal * w 1),
           MvPowerSeries.monomial (deg2 1 (j - 2)) (coeffVal * w 2) +
           MvPowerSeries.monomial (deg2 0 (j - 1)) (coeffVal * w 3))
        else
          let w := cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3
          (MvPowerSeries.monomial (deg2 1 (j - 3)) (coeffVal * w 0) +
           MvPowerSeries.monomial (deg2 0 (j - 2)) (coeffVal * w 1),
           MvPowerSeries.monomial (deg2 1 (j - 3)) (coeffVal * w 2) +
           MvPowerSeries.monomial (deg2 0 (j - 2)) (coeffVal * w 3))
      (∀ d : Fin 2 →₀ ℕ, d 0 + d 1 ≠ n + 1 →
        MvPowerSeries.coeff d pair.1 = 0 ∧ MvPowerSeries.coeff d pair.2 = 0) ∧
      (pair.1 * quadPS a₁ b₁ c₁ + pair.2 * quadPS a₂ b₂ c₂ =
        MvPowerSeries.monomial (deg2 i j) coeffVal) := by
    intro i hi
    have hi_le : i ≤ n + 3 := by have := Finset.mem_range.mp hi; omega
    set j := n + 3 - i
    set coeffVal := MvPowerSeries.coeff (deg2 i j) H
    have hdeg_mon : ∀ (a b : ℕ) (r : k) (d : Fin 2 →₀ ℕ), a + b = n + 1 → d 0 + d 1 ≠ n + 1 →
        MvPowerSeries.coeff d (MvPowerSeries.monomial (deg2 a b) r) = 0 := by
      intro a b r d hab hd
      rw [MvPowerSeries.coeff_monomial, ite_eq_right_iff]
      intro heq; subst heq; simp at hd; omega
    have hmul_mon : ∀ (p q : ℕ) (idx : Fin 4) (r : k),
        let w := cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ idx
        (MvPowerSeries.monomial (deg2 (p + 1) q) (r * w 0) +
         MvPowerSeries.monomial (deg2 p (q + 1)) (r * w 1)) * quadPS a₁ b₁ c₁ +
        (MvPowerSeries.monomial (deg2 (p + 1) q) (r * w 2) +
         MvPowerSeries.monomial (deg2 p (q + 1)) (r * w 3)) * quadPS a₂ b₂ c₂ =
        MvPowerSeries.monomial (deg2 p q + match idx.val with | 0 => deg2 3 0 | 1 => deg2 2 1 | 2 => deg2 1 2 | _ => deg2 0 3) r := by
      intro p q idx r w
      have hfac1 : MvPowerSeries.monomial (deg2 (p + 1) q) (r * w 0) +
          MvPowerSeries.monomial (deg2 p (q + 1)) (r * w 1) =
          MvPowerSeries.monomial (deg2 p q) r *
          (MvPowerSeries.monomial (deg2 1 0) (w 0) + MvPowerSeries.monomial (deg2 0 1) (w 1)) := by
        rw [mul_add, MvPowerSeries.monomial_mul_monomial, MvPowerSeries.monomial_mul_monomial,
          deg2_add, deg2_add, add_zero, add_zero]
      have hfac2 : MvPowerSeries.monomial (deg2 (p + 1) q) (r * w 2) +
          MvPowerSeries.monomial (deg2 p (q + 1)) (r * w 3) =
          MvPowerSeries.monomial (deg2 p q) r *
          (MvPowerSeries.monomial (deg2 1 0) (w 2) + MvPowerSeries.monomial (deg2 0 1) (w 3)) := by
        rw [mul_add, MvPowerSeries.monomial_mul_monomial, MvPowerSeries.monomial_mul_monomial,
          deg2_add, deg2_add, add_zero, add_zero]
      rw [hfac1, hfac2, mul_assoc, mul_assoc, ← mul_add, cubic_ps_identity hres idx,
        MvPowerSeries.monomial_mul_monomial, mul_one]
    by_cases h3 : 3 ≤ i
    · simp only [if_pos h3]
      refine ⟨fun d hd => ⟨by rw [map_add, hdeg_mon _ _ _ d (by omega) hd, hdeg_mon _ _ _ d (by omega) hd, add_zero],
                           by rw [map_add, hdeg_mon _ _ _ d (by omega) hd, hdeg_mon _ _ _ d (by omega) hd, add_zero]⟩, ?_⟩
      simpa [deg2_add, show i - 3 + 3 = i by omega] using hmul_mon (i - 3) j 0 coeffVal
    · by_cases h2 : i = 2
      · simp only [if_neg h3, if_pos h2]
        refine ⟨fun d hd => ⟨by rw [map_add, hdeg_mon _ _ _ d (by omega) hd, hdeg_mon _ _ _ d (by omega) hd, add_zero],
                             by rw [map_add, hdeg_mon _ _ _ d (by omega) hd, hdeg_mon _ _ _ d (by omega) hd, add_zero]⟩, ?_⟩
        simpa [coeffVal, deg2_add, h2, show j - 1 + 1 = j by omega] using hmul_mon 0 (j - 1) 1 coeffVal
      · by_cases h1 : i = 1
        · simp only [if_neg h3, if_neg h2, if_pos h1]
          refine ⟨fun d hd => ⟨by rw [map_add, hdeg_mon _ _ _ d (by omega) hd, hdeg_mon _ _ _ d (by omega) hd, add_zero],
                               by rw [map_add, hdeg_mon _ _ _ d (by omega) hd, hdeg_mon _ _ _ d (by omega) hd, add_zero]⟩, ?_⟩
          simpa [coeffVal, deg2_add, h1, show j - 2 + 1 = j - 1 by omega, show j - 2 + 2 = j by omega] using
            hmul_mon 0 (j - 2) 2 coeffVal
        · have h0 : i = 0 := by omega
          simp only [if_neg h3, if_neg h2, if_neg h1]
          refine ⟨fun d hd => ⟨by rw [map_add, hdeg_mon _ _ _ d (by omega) hd, hdeg_mon _ _ _ d (by omega) hd, add_zero],
                               by rw [map_add, hdeg_mon _ _ _ d (by omega) hd, hdeg_mon _ _ _ d (by omega) hd, add_zero]⟩, ?_⟩
          simpa [coeffVal, deg2_add, h0, show j - 3 + 1 = j - 2 by omega, show j - 3 + 3 = j by omega] using
            hmul_mon 0 (j - 3) 3 coeffVal
  refine ⟨?_, ?_⟩
  · intro d hd
    constructor
    · change MvPowerSeries.coeff d (∑ i ∈ Finset.range (n + 4), _) = 0
      rw [map_sum]
      exact Finset.sum_eq_zero (fun i hi => (hterm i hi).1 d hd |>.1)
    · change MvPowerSeries.coeff d (∑ i ∈ Finset.range (n + 4), _) = 0
      rw [map_sum]
      exact Finset.sum_eq_zero (fun i hi => (hterm i hi).1 d hd |>.2)
  · change (∑ i ∈ Finset.range (n + 4), _) * quadPS a₁ b₁ c₁ +
           (∑ i ∈ Finset.range (n + 4), _) * quadPS a₂ b₂ c₂ = homPart (n + 3) H
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    have hsum : (∑ i ∈ Finset.range (n + 4), MvPowerSeries.monomial (deg2 i (n + 3 - i))
        (MvPowerSeries.coeff (deg2 i (n + 3 - i)) H)) = homPart (n + 3) H := by
      ext d
      rw [map_sum]
      change (∑ i ∈ Finset.range (n + 4), _) = if d 0 + d 1 = n + 3 then MvPowerSeries.coeff d H else 0
      by_cases hdn : d 0 + d 1 = n + 3
      · rw [if_pos hdn, Finset.sum_eq_single (d 0)]
        · have hdeq : deg2 (d 0) (n + 3 - d 0) = d := by
            rw [show n + 3 - d 0 = d 1 by omega]; exact deg2_eq_self d
          rw [hdeq, MvPowerSeries.coeff_monomial_same]
        · intro i _ hne
          rw [MvPowerSeries.coeff_monomial, ite_eq_right_iff]
          intro heq
          exfalso; apply hne
          have := congrArg (fun u => u 0) heq
          simpa using this.symm
        · intro hnot
          exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      · rw [if_neg hdn]
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have hi' : i ≤ n + 3 := by have := Finset.mem_range.mp hi; omega
        rw [MvPowerSeries.coeff_monomial, ite_eq_right_iff]
        intro heq
        exfalso; apply hdn
        rw [heq]; simp; omega
    rw [← hsum]
    exact Finset.sum_congr rfl (fun i hi => (hterm i hi).2)

/-- Iterative remainder sequence for constructive formal-power-series Nakayama elimination. -/
private noncomputable def remSeq (a₁ b₁ c₁ a₂ b₂ c₂ : k)
    (F₁ F₂ f : MvPowerSeries (Fin 2) k) : ℕ → MvPowerSeries (Fin 2) k
  | 0 => f
  | n + 1 =>
    let rn := remSeq a₁ b₁ c₁ a₂ b₂ c₂ F₁ F₂ f n
    let AB := homStep a₁ b₁ c₁ a₂ b₂ c₂ n rn
    rn - AB.1 * F₁ - AB.2 * F₂

/-- Formal-power-series Nakayama elimination: if `F₁ = Q₁ + R₁` and `F₂ = Q₂ + R₂` with
    `HasOrderAtLeast 3 R₁`, `HasOrderAtLeast 3 R₂`, and `Res(Q₁, Q₂) ≠ 0`, then EVERY
    formal power series of order ≥ 3 lies in `Ideal.span {F₁, F₂}`. -/
theorem hasOrderAtLeast_three_mem_span {a₁ b₁ c₁ a₂ b₂ c₂ : k}
    (hres : quadResultant a₁ b₁ c₁ a₂ b₂ c₂ ≠ 0)
    {F₁ F₂ : MvPowerSeries (Fin 2) k}
    (hF₁ : HasOrderAtLeast 3 (F₁ - quadPS a₁ b₁ c₁))
    (hF₂ : HasOrderAtLeast 3 (F₂ - quadPS a₂ b₂ c₂))
    {f : MvPowerSeries (Fin 2) k} (hf : HasOrderAtLeast 3 f) :
    f ∈ (Ideal.span {F₁, F₂} : Ideal (MvPowerSeries (Fin 2) k)) := by
  let rseq := remSeq a₁ b₁ c₁ a₂ b₂ c₂ F₁ F₂ f
  let Aseq (n : ℕ) : MvPowerSeries (Fin 2) k := (homStep a₁ b₁ c₁ a₂ b₂ c₂ n (rseq n)).1
  let Bseq (n : ℕ) : MvPowerSeries (Fin 2) k := (homStep a₁ b₁ c₁ a₂ b₂ c₂ n (rseq n)).2
  have hrseq_zero : rseq 0 = f := rfl
  have hrseq_succ : ∀ n, rseq (n + 1) = rseq n - Aseq n * F₁ - Bseq n * F₂ := fun _ => rfl
  have hrem_ord : ∀ n : ℕ, HasOrderAtLeast (n + 3) (rseq n) := by
    intro n
    induction n with
    | zero => simpa [hrseq_zero] using hf
    | succ n ih =>
      intro d hd
      rw [hrseq_succ n]
      set R₁ := F₁ - quadPS a₁ b₁ c₁
      set R₂ := F₂ - quadPS a₂ b₂ c₂
      have hdecomp : rseq n - Aseq n * F₁ - Bseq n * F₂ =
          (rseq n - homPart (n + 3) (rseq n)) - Aseq n * R₁ - Bseq n * R₂ := by
        have hstep := (homStep_spec hres n (rseq n)).2
        have hF1eq : F₁ = quadPS a₁ b₁ c₁ + R₁ := by simp [R₁]
        have hF2eq : F₂ = quadPS a₂ b₂ c₂ + R₂ := by simp [R₂]
        rw [hF1eq, hF2eq]
        calc rseq n - Aseq n * (quadPS a₁ b₁ c₁ + R₁) - Bseq n * (quadPS a₂ b₂ c₂ + R₂)
            = rseq n - (Aseq n * quadPS a₁ b₁ c₁ + Bseq n * quadPS a₂ b₂ c₂) - Aseq n * R₁ - Bseq n * R₂ := by ring
          _ = (rseq n - homPart (n + 3) (rseq n)) - Aseq n * R₁ - Bseq n * R₂ := by rw [hstep]
      rw [hdecomp, map_sub, map_sub]
      have hA_ord : HasOrderAtLeast (n + 1) (Aseq n) := fun e he =>
        ((homStep_spec hres n (rseq n)).1 e (by omega)).1
      have hB_ord : HasOrderAtLeast (n + 1) (Bseq n) := fun e he =>
        ((homStep_spec hres n (rseq n)).1 e (by omega)).2
      have hAR1 : MvPowerSeries.coeff d (Aseq n * R₁) = 0 :=
        hasOrder_mul_of_hasOrder hA_ord hF₁ d (by omega)
      have hBR2 : MvPowerSeries.coeff d (Bseq n * R₂) = 0 :=
        hasOrder_mul_of_hasOrder hB_ord hF₂ d (by omega)
      have hfirst : MvPowerSeries.coeff d (rseq n - homPart (n + 3) (rseq n)) = 0 := by
        rw [map_sub]
        change MvPowerSeries.coeff d (rseq n) -
          (if d 0 + d 1 = n + 3 then MvPowerSeries.coeff d (rseq n) else 0) = 0
        by_cases heq : d 0 + d 1 = n + 3
        · rw [if_pos heq, sub_self]
        · rw [if_neg heq, sub_zero]
          exact ih d (by omega)
      rw [hfirst, hAR1, hBR2, sub_zero, sub_zero]
  let A : MvPowerSeries (Fin 2) k := fun d =>
    if 1 ≤ d 0 + d 1 then MvPowerSeries.coeff d (Aseq (d 0 + d 1 - 1)) else 0
  let B : MvPowerSeries (Fin 2) k := fun d =>
    if 1 ≤ d 0 + d 1 then MvPowerSeries.coeff d (Bseq (d 0 + d 1 - 1)) else 0
  have hF1_ord2 : HasOrderAtLeast 2 F₁ := by
    intro d hd
    have hq0 : MvPowerSeries.coeff d (quadPS a₁ b₁ c₁) = 0 := by
      rw [coeff_quadPS]
      have h1 : d ≠ deg2 2 0 := fun h => by rw [h] at hd; simp at hd
      have h2 : d ≠ deg2 1 1 := fun h => by rw [h] at hd; simp at hd
      have h3 : d ≠ deg2 0 2 := fun h => by rw [h] at hd; simp at hd
      simp [h1, h2, h3]
    have hsub := hF₁ d (by omega)
    rw [map_sub, hq0, sub_zero] at hsub
    exact hsub
  have hF2_ord2 : HasOrderAtLeast 2 F₂ := by
    intro d hd
    have hq0 : MvPowerSeries.coeff d (quadPS a₂ b₂ c₂) = 0 := by
      rw [coeff_quadPS]
      have h1 : d ≠ deg2 2 0 := fun h => by rw [h] at hd; simp at hd
      have h2 : d ≠ deg2 1 1 := fun h => by rw [h] at hd; simp at hd
      have h3 : d ≠ deg2 0 2 := fun h => by rw [h] at hd; simp at hd
      simp [h1, h2, h3]
    have hsub := hF₂ d (by omega)
    rw [map_sub, hq0, sub_zero] at hsub
    exact hsub
  have htele : ∀ N : ℕ,
      rseq N = f - (∑ n ∈ Finset.range N, Aseq n) * F₁ - (∑ n ∈ Finset.range N, Bseq n) * F₂ := by
    intro N
    induction N with
    | zero => simp [hrseq_zero]
    | succ N ih =>
      rw [hrseq_succ N, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have heq : f = A * F₁ + B * F₂ := by
    ext d
    set D := d 0 + d 1
    by_cases hlt : D < 3
    · have hf0 : MvPowerSeries.coeff d f = 0 := hf d hlt
      have hA_ord1 : HasOrderAtLeast 1 A := fun e he => by
        change (if 1 ≤ e 0 + e 1 then _ else 0) = 0
        rw [if_neg (by omega)]
      have hB_ord1 : HasOrderAtLeast 1 B := fun e he => by
        change (if 1 ≤ e 0 + e 1 then _ else 0) = 0
        rw [if_neg (by omega)]
      rw [hf0, map_add, hasOrder_mul_of_hasOrder hA_ord1 hF1_ord2 d hlt,
        hasOrder_mul_of_hasOrder hB_ord1 hF2_ord2 d hlt, add_zero]
    · set N := D - 2
      have hrem0 : MvPowerSeries.coeff d (rseq N) = 0 := hrem_ord N d (by omega)
      rw [htele N, map_sub, map_sub] at hrem0
      have hA_eq : MvPowerSeries.coeff d ((∑ n ∈ Finset.range N, Aseq n) * F₁) =
          MvPowerSeries.coeff d (A * F₁) := by
        rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
        have h0 : x.1 0 + x.2 0 = d 0 := congrArg (fun u => u 0) hsum
        have h1 : x.1 1 + x.2 1 = d 1 := congrArg (fun u => u 1) hsum
        by_cases hx2 : x.2 0 + x.2 1 < 2
        · rw [hF1_ord2 x.2 hx2, mul_zero, mul_zero]
        · congr 1
          rw [map_sum]
          change (∑ n ∈ Finset.range N, MvPowerSeries.coeff x.1 (Aseq n)) =
            if 1 ≤ x.1 0 + x.1 1 then MvPowerSeries.coeff x.1 (Aseq (x.1 0 + x.1 1 - 1)) else 0
          by_cases hx1 : 1 ≤ x.1 0 + x.1 1
          · rw [if_pos hx1, Finset.sum_eq_single (x.1 0 + x.1 1 - 1)]
            · intro n _ hne
              exact ((homStep_spec hres n (rseq n)).1 x.1 (by omega)).1
            · intro hnot
              exfalso; exact hnot (Finset.mem_range.mpr (by omega))
          · rw [if_neg hx1]
            exact Finset.sum_eq_zero (fun n _ => ((homStep_spec hres n (rseq n)).1 x.1 (by omega)).1)
      have hB_eq : MvPowerSeries.coeff d ((∑ n ∈ Finset.range N, Bseq n) * F₂) =
          MvPowerSeries.coeff d (B * F₂) := by
        rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
        have h0 : x.1 0 + x.2 0 = d 0 := congrArg (fun u => u 0) hsum
        have h1 : x.1 1 + x.2 1 = d 1 := congrArg (fun u => u 1) hsum
        by_cases hx2 : x.2 0 + x.2 1 < 2
        · rw [hF2_ord2 x.2 hx2, mul_zero, mul_zero]
        · congr 1
          rw [map_sum]
          change (∑ n ∈ Finset.range N, MvPowerSeries.coeff x.1 (Bseq n)) =
            if 1 ≤ x.1 0 + x.1 1 then MvPowerSeries.coeff x.1 (Bseq (x.1 0 + x.1 1 - 1)) else 0
          by_cases hx1 : 1 ≤ x.1 0 + x.1 1
          · rw [if_pos hx1, Finset.sum_eq_single (x.1 0 + x.1 1 - 1)]
            · intro n _ hne
              exact ((homStep_spec hres n (rseq n)).1 x.1 (by omega)).2
            · intro hnot
              exfalso; exact hnot (Finset.mem_range.mpr (by omega))
          · rw [if_neg hx1]
            exact Finset.sum_eq_zero (fun n _ => ((homStep_spec hres n (rseq n)).1 x.1 (by omega)).2)
      rw [hA_eq, hB_eq] at hrem0
      rw [map_add]
      calc MvPowerSeries.coeff d f
          = (MvPowerSeries.coeff d f - MvPowerSeries.coeff d (A * F₁) - MvPowerSeries.coeff d (B * F₂)) +
              (MvPowerSeries.coeff d (A * F₁) + MvPowerSeries.coeff d (B * F₂)) := by ring
        _ = MvPowerSeries.coeff d (A * F₁) + MvPowerSeries.coeff d (B * F₂) := by rw [hrem0, zero_add]
  rw [heq]
  refine Ideal.add_mem _ ?_ ?_
  · exact Ideal.mul_mem_left _ A (Ideal.subset_span (Set.mem_insert F₁ _))
  · exact Ideal.mul_mem_left _ B (Ideal.subset_span (Set.mem_insert_of_mem F₁ (Set.mem_singleton F₂)))

/-- **Exact Local Intersection Multiplicity 4 Theorem in `k[[u, v]]`**:
    For ANY two formal power series `F₁, F₂ : MvPowerSeries (Fin 2) k` with leading
    quadratic parts `sc • Q₁, sc • Q₂` (`sc ≠ 0`, e.g., `sc = 1/2` from Taylor expansion)
    such that `Res(Q₁, Q₂) ≠ 0`, the local ring `k[[u, v]] / (F₁, F₂)` has exact dimension 4! -/
theorem finrank_mvPowerSeries_quotient_eq_four {a₁ b₁ c₁ a₂ b₂ c₂ sc : k}
    (hsc : sc ≠ 0)
    (hres : quadResultant a₁ b₁ c₁ a₂ b₂ c₂ ≠ 0)
    {F₁ F₂ : MvPowerSeries (Fin 2) k}
    (hF₁ : HasOrderAtLeast 3 (F₁ - MvPowerSeries.C sc * quadPS a₁ b₁ c₁))
    (hF₂ : HasOrderAtLeast 3 (F₂ - MvPowerSeries.C sc * quadPS a₂ b₂ c₂)) :
    Module.finrank k (MvPowerSeries (Fin 2) k ⧸
      Ideal.span ({F₁, F₂} : Set (MvPowerSeries (Fin 2) k))) = 4 := by
  set I : Ideal (MvPowerSeries (Fin 2) k) := Ideal.span {F₁, F₂}
  set S : Submodule k (Fin 6 → k) := Submodule.span k {quadVec6 a₁ b₁ c₁, quadVec6 a₂ b₂ c₂}
  set G₁ := MvPowerSeries.C sc⁻¹ * F₁
  set G₂ := MvPowerSeries.C sc⁻¹ * F₂
  have hG₁ : HasOrderAtLeast 3 (G₁ - quadPS a₁ b₁ c₁) := by
    intro d hd
    have hEq : G₁ - quadPS a₁ b₁ c₁ = MvPowerSeries.C sc⁻¹ * (F₁ - MvPowerSeries.C sc * quadPS a₁ b₁ c₁) := by
      simp only [G₁, mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hsc, map_one, one_mul]
    rw [hEq, MvPowerSeries.coeff_C_mul, hF₁ d hd, mul_zero]
  have hG₂ : HasOrderAtLeast 3 (G₂ - quadPS a₂ b₂ c₂) := by
    intro d hd
    have hEq : G₂ - quadPS a₂ b₂ c₂ = MvPowerSeries.C sc⁻¹ * (F₂ - MvPowerSeries.C sc * quadPS a₂ b₂ c₂) := by
      simp only [G₂, mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hsc, map_one, one_mul]
    rw [hEq, MvPowerSeries.coeff_C_mul, hF₂ d hd, mul_zero]
  have hI_eq : I = Ideal.span {G₁, G₂} := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (hx | hx)
      · rw [hx]
        have : F₁ = MvPowerSeries.C sc * G₁ := by
          simp only [G₁, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hsc, map_one, one_mul]
        rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert G₁ _))
      · rw [hx]
        have : F₂ = MvPowerSeries.C sc * G₂ := by
          simp only [G₂, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hsc, map_one, one_mul]
        rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem G₁ (Set.mem_singleton G₂)))
    · rw [Ideal.span_le]
      rintro x (hx | hx)
      · rw [hx]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert F₁ _))
      · rw [hx]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem F₁ (Set.mem_singleton F₂)))
  let ψ : MvPowerSeries (Fin 2) k →ₗ[k] ((Fin 6 → k) ⧸ S) := S.mkQ.comp trunc3PS
  have htrunc_mul_G : ∀ (p : MvPowerSeries (Fin 2) k) {G : MvPowerSeries (Fin 2) k} (a b c : k),
      HasOrderAtLeast 3 (G - quadPS a b c) →
      trunc3PS (p * G) = MvPowerSeries.coeff 0 p • quadVec6 a b c := by
    intro p G a b c hG
    have hG_coeff : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < 3 →
        MvPowerSeries.coeff d G = MvPowerSeries.coeff d (quadPS a b c) := by
      intro d hd
      have h0 := hG d hd
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    have hmul_c : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 ≤ 2 →
        MvPowerSeries.coeff d (p * G) = MvPowerSeries.coeff 0 p * MvPowerSeries.coeff d (quadPS a b c) := by
      intro d hd
      rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (0, d)]
      · rw [hG_coeff d (by omega)]
      · intro x hx hne
        have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
        have h0 : x.1 0 + x.2 0 = d 0 := congrArg (fun u => u 0) hsum
        have h1 : x.1 1 + x.2 1 = d 1 := congrArg (fun u => u 1) hsum
        by_cases hx1 : x.1 = 0
        · exfalso; apply hne
          exact Prod.ext hx1 (by rw [← hsum, hx1, zero_add])
        · have hx1_pos : 0 < x.1 0 + x.1 1 := by
            by_contra h0'; apply hx1; ext i; fin_cases i <;> simp <;> omega
          have hx2_lt : x.2 0 + x.2 1 < 2 := by omega
          rw [hG_coeff x.2 (by omega), coeff_quadPS]
          have hne1 : x.2 ≠ deg2 2 0 := fun h => by rw [h] at hx2_lt; simp at hx2_lt
          have hne2 : x.2 ≠ deg2 1 1 := fun h => by rw [h] at hx2_lt; simp at hx2_lt
          have hne3 : x.2 ≠ deg2 0 2 := fun h => by rw [h] at hx2_lt; simp at hx2_lt
          simp [hne1, hne2, hne3]
      · intro hnot; exfalso; exact hnot (Finset.mem_antidiagonal.mpr (zero_add d))
    ext i
    fin_cases i
    · change MvPowerSeries.coeff (deg2 0 0) (p * G) = _
      rw [hmul_c _ (by simp), coeff_quadPS]
      have h1 : deg2 0 0 ≠ deg2 2 0 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      have h2 : deg2 0 0 ≠ deg2 1 1 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      have h3 : deg2 0 0 ≠ deg2 0 2 := fun h => by have := congrArg (fun f => f 1) h; simp at this
      simp [quadVec6, h1, h2, h3]
    · change MvPowerSeries.coeff (deg2 1 0) (p * G) = _
      rw [hmul_c _ (by simp), coeff_quadPS]
      have h1 : deg2 1 0 ≠ deg2 2 0 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      have h2 : deg2 1 0 ≠ deg2 1 1 := fun h => by have := congrArg (fun f => f 1) h; simp at this
      have h3 : deg2 1 0 ≠ deg2 0 2 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      simp [quadVec6, h1, h2, h3]
    · change MvPowerSeries.coeff (deg2 0 1) (p * G) = _
      rw [hmul_c _ (by simp), coeff_quadPS]
      have h1 : deg2 0 1 ≠ deg2 2 0 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      have h2 : deg2 0 1 ≠ deg2 1 1 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      have h3 : deg2 0 1 ≠ deg2 0 2 := fun h => by have := congrArg (fun f => f 1) h; simp at this
      simp [quadVec6, h1, h2, h3]
    · change MvPowerSeries.coeff (deg2 2 0) (p * G) = _
      rw [hmul_c _ (by simp), coeff_quadPS]
      simp [quadVec6]
    · change MvPowerSeries.coeff (deg2 1 1) (p * G) = _
      rw [hmul_c _ (by simp), coeff_quadPS]
      have h1 : deg2 1 1 ≠ deg2 2 0 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      simp [quadVec6, h1]
    · change MvPowerSeries.coeff (deg2 0 2) (p * G) = _
      rw [hmul_c _ (by simp), coeff_quadPS]
      have h1 : deg2 0 2 ≠ deg2 2 0 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      have h2 : deg2 0 2 ≠ deg2 1 1 := fun h => by have := congrArg (fun f => f 0) h; simp at this
      simp [quadVec6, h1, h2]
  have htrunc_surj : Function.Surjective (trunc3PS (k := k)) := by
    intro v
    refine ⟨MvPowerSeries.monomial (deg2 0 0) (v 0) + MvPowerSeries.monomial (deg2 1 0) (v 1) +
            MvPowerSeries.monomial (deg2 0 1) (v 2) + MvPowerSeries.monomial (deg2 2 0) (v 3) +
            MvPowerSeries.monomial (deg2 1 1) (v 4) + MvPowerSeries.monomial (deg2 0 2) (v 5), ?_⟩
    have hne : ∀ m₁ n₁ m₂ n₂ : ℕ, (m₁ ≠ m₂ ∨ n₁ ≠ n₂) → deg2 m₁ n₁ ≠ deg2 m₂ n₂ := by
      intro m₁ n₁ m₂ n₂ h heq
      rcases h with h | h
      · exact h (by simpa using congrArg (fun f => f 0) heq)
      · exact h (by simpa using congrArg (fun f => f 1) heq)
    ext i
    fin_cases i <;>
    · simp only [trunc3PS, LinearMap.coe_mk, AddHom.coe_mk, map_add, MvPowerSeries.coeff_monomial]
      simp [hne]
  have hψ_surj : Function.Surjective ψ := (Submodule.mkQ_surjective S).comp htrunc_surj
  have hker : LinearMap.ker ψ = I.restrictScalars k := by
    rw [hI_eq]
    ext f
    simp only [LinearMap.mem_ker, ψ, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]
    constructor
    · intro hf
      rw [Submodule.mem_span_pair] at hf
      rcases hf with ⟨l₁, l₂, hl⟩
      set r := f - MvPowerSeries.C l₁ * G₁ - MvPowerSeries.C l₂ * G₂
      have hr_trunc : trunc3PS r = 0 := by
        simp only [r, map_sub, htrunc_mul_G _ _ _ _ hG₁, htrunc_mul_G _ _ _ _ hG₂,
          MvPowerSeries.coeff_zero_C]
        rw [← hl]; abel
      have hr_ord : HasOrderAtLeast 3 r := by
        intro d hd
        have h0 : MvPowerSeries.coeff (deg2 0 0) r = 0 := congrFun hr_trunc 0
        have h1 : MvPowerSeries.coeff (deg2 1 0) r = 0 := congrFun hr_trunc 1
        have h2 : MvPowerSeries.coeff (deg2 0 1) r = 0 := congrFun hr_trunc 2
        have h3 : MvPowerSeries.coeff (deg2 2 0) r = 0 := congrFun hr_trunc 3
        have h4 : MvPowerSeries.coeff (deg2 1 1) r = 0 := congrFun hr_trunc 4
        have h5 : MvPowerSeries.coeff (deg2 0 2) r = 0 := congrFun hr_trunc 5
        rw [← deg2_eq_self d]
        match h0v : d 0, h1v : d 1 with
        | 0, 0 => exact h0
        | 1, 0 => exact h1
        | 0, 1 => exact h2
        | 2, 0 => exact h3
        | 1, 1 => exact h4
        | 0, 2 => exact h5
        | _ + 3, _ => omega
        | _, _ + 3 => omega
        | 2, _ + 1 => omega
        | _ + 1, 2 => omega
      have hr_mem : r ∈ (Ideal.span {G₁, G₂} : Ideal (MvPowerSeries (Fin 2) k)) :=
        hasOrderAtLeast_three_mem_span hres hG₁ hG₂ hr_ord
      have hf_eq : f = r + MvPowerSeries.C l₁ * G₁ + MvPowerSeries.C l₂ * G₂ := by simp only [r]; ring
      rw [hf_eq]
      refine Ideal.add_mem _ (Ideal.add_mem _ hr_mem ?_) ?_
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert G₁ _))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem G₁ (Set.mem_singleton G₂)))
    · intro hf
      rw [Ideal.mem_span_pair] at hf
      rcases hf with ⟨A, B, rfl⟩
      rw [map_add, htrunc_mul_G A _ _ _ hG₁, htrunc_mul_G B _ _ _ hG₂]
      exact Submodule.add_mem S
        (Submodule.smul_mem S _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem S _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have heq1 : (MvPowerSeries (Fin 2) k ⧸ I) ≃ₗ[k] (MvPowerSeries (Fin 2) k ⧸ LinearMap.ker ψ) :=
    Submodule.quotEquivOfEq (I.restrictScalars k) (LinearMap.ker ψ) hker.symm
  have heq2 : (MvPowerSeries (Fin 2) k ⧸ LinearMap.ker ψ) ≃ₗ[k] ((Fin 6 → k) ⧸ S) :=
    LinearMap.quotKerEquivOfSurjective ψ hψ_surj
  rw [(heq1.trans heq2).finrank_eq]
  exact finrank_quotient_quadVec6 hres

end BinaryQuadraticAlgebra

end Cyclic13.Multiplicity
