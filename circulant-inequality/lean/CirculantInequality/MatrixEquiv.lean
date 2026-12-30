import CirculantInequality.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix–Fourier Parameterization Equivalence and Matrix Exponential Bridge

This file establishes the exact isomorphism between the finite group `𝒞_n^{sym}` of concrete
real symmetric orthogonal circulant `n × n` matrices (`Matrix (ZMod n) (ZMod n) ℝ`) and the
finite group `SymSignVec n` of symmetric Fourier sign vectors, together with the exact matrix
exponential bridge for Banica–Nechita's second-variation functional:
- `IsRealSymOrthCirculant`: concrete real symmetric orthogonal circulant matrix predicate.
- `isRealSymOrthCirculant_iff_exists_unique_symSignVec` and `realSymOrthCirculantEquiv`:
  exact bijection `SymSignVec n ≃ RealSymOrthCirculant n`.
- `avgRealSymOrthCirculant_eq_avgSym`: exact correspondence between uniform expectation over
  `𝒞_n^{sym}` and `avgSym`.
- `exp_I_smul_realSymOrthCirculant`: exact matrix exponential identity
  `NormedSpace.exp ((i t) • B) = (cos t) • 1 + (i sin t) • B` for every `B ∈ 𝒞_n^{sym}`.
- `phiBN_eq_n_mul_phiFunctional` and `avgRealSymOrthCirculant_phiBN_eq`: exact scaling
  `Φ_BN(U, B) = n · Φ(U, B)` relating Banica–Nechita's unnormalized second variation to
  `phiFunctional`.
-/

namespace CirculantInequality

open scoped BigOperators Matrix

section MatrixDefs

/-- Concrete class of real symmetric orthogonal circulant `n × n` matrices `𝒞_n^{sym}`:
    shift-invariant (`U_{i+k, j+k} = U_{i, j}`), symmetric (`Uᵀ = U`), and involutory/orthogonal
    (`U * U = 1`, equivalently `Uᵀ * U = 1`). -/
def IsRealSymOrthCirculant {n : ℕ} [NeZero n] (U : Matrix (ZMod n) (ZMod n) ℝ) : Prop :=
  (∀ i j k : ZMod n, U (i + k) (j + k) = U i j) ∧
  U.transpose = U ∧
  U * U = 1

/-- Under symmetry `Uᵀ = U`, orthogonality `Uᵀ * U = 1` is equivalent to `U * U = 1`. -/
lemma transpose_mul_self_iff_mul_self_of_symm {n : ℕ} [NeZero n]
    {U : Matrix (ZMod n) (ZMod n) ℝ} (hsym : U.transpose = U) :
    U.transpose * U = 1 ↔ U * U = 1 := by
  rw [hsym]

lemma IsRealSymOrthCirculant.transpose_mul_self {n : ℕ} [NeZero n]
    {U : Matrix (ZMod n) (ZMod n) ℝ} (hU : IsRealSymOrthCirculant U) :
    U.transpose * U = 1 :=
  (transpose_mul_self_iff_mul_self_of_symm hU.2.1).mpr hU.2.2

/-- The finite subtype `𝒞_n^{sym}` of real symmetric orthogonal circulant `n × n` matrices. -/
abbrev RealSymOrthCirculant (n : ℕ) [NeZero n] :=
  { U : Matrix (ZMod n) (ZMod n) ℝ // IsRealSymOrthCirculant U }

/-- Real circulant matrix associated with a sign vector `x : ZMod n → ℤ`. -/
noncomputable def realCirculantMat {n : ℕ} [NeZero n] (x : ZMod n → ℤ) :
    Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.of (fun i j => entryU x (j - i))

/-- Flat real Hadamard matrix predicate: every entry has modulus `n^{-1/2}`. -/
def IsFlatMatrix {n : ℕ} [NeZero n] (U : Matrix (ZMod n) (ZMod n) ℝ) : Prop :=
  ∀ i j : ZMod n, |U i j| = 1 / Real.sqrt (n : ℝ)

/-- Concrete matrix predicate for the exceptional `n = 5` pattern `U = ±((2/5) J_5 - I_5)`. -/
def IsFiveExceptionalMatrix {n : ℕ} [NeZero n] (U : Matrix (ZMod n) (ZMod n) ℝ) : Prop :=
  n = 5 ∧
    ((∀ i j : ZMod n, U i j = if i = j then -3 / 5 else 2 / 5) ∨
     (∀ i j : ZMod n, U i j = if i = j then 3 / 5 else -2 / 5))

/-- Entrywise `ℓ¹`-norm `∑_{i, j} ‖M_{i, j}‖` of a complex `n × n` matrix. -/
noncomputable def matrixL1Norm {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℂ) : ℝ :=
  ∑ i : ZMod n, ∑ j : ZMod n, ‖M i j‖

/-- Unnormalized Banica–Nechita second-variation functional
    `Φ_BN(U, B) = - (d²/dt²)|_{t = 0} ‖U exp(i t B)‖₁`. -/
noncomputable def phiBN {n : ℕ} [NeZero n] (U B : Matrix (ZMod n) (ZMod n) ℝ) : ℝ :=
  -deriv (deriv (fun t : ℝ =>
    matrixL1Norm (U.map Complex.ofReal *
      NormedSpace.exp ((Complex.I * (t : ℂ)) • B.map Complex.ofReal)))) 0

end MatrixDefs

section DFTDiagonalization

/-- Unnormalized discrete Fourier matrix `F_{i, k} = exp(-2π i (i k) / n)`. -/
noncomputable def dftMat (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of (fun i k => charZMod n (-(i * k)))

/-- Inverse discrete Fourier matrix `F⁻¹_{k, j} = (1 / n) exp(2π i (k j) / n)`. -/
noncomputable def dftMatInv (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of (fun k j => (1 / (n : ℂ)) * charZMod n (k * j))

lemma dftMat_mul_dftMatInv (n : ℕ) [NeZero n] :
    dftMat n * dftMatInv n = 1 := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  ext i j
  simp only [Matrix.mul_apply, dftMat, dftMatInv, Matrix.of_apply, Matrix.one_apply]
  calc ∑ k : ZMod n, charZMod n (-(i * k)) * ((1 / (n : ℂ)) * charZMod n (k * j))
      = (1 / (n : ℂ)) * ∑ k : ZMod n, charZMod n (k * (j - i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show charZMod n (-(i * k)) * ((1 / (n : ℂ)) * charZMod n (k * j)) =
              (1 / (n : ℂ)) * (charZMod n (-(i * k)) * charZMod n (k * j)) by ring]
          rw [← charZMod_add]
          congr 2; ring
    _ = (1 / (n : ℂ)) * (if j - i = 0 then (n : ℂ) else 0) := by
          rw [sum_charZMod]
    _ = if i = j then 1 else 0 := by
          by_cases hij : i = j
          · subst hij
            simp only [sub_self, ↓reduceIte]
            field_simp [hnC]
          · have hji : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
            simp [hij, hji]

lemma dftMatInv_mul_dftMat (n : ℕ) [NeZero n] :
    dftMatInv n * dftMat n = 1 := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  ext i j
  simp only [Matrix.mul_apply, dftMat, dftMatInv, Matrix.of_apply, Matrix.one_apply]
  calc ∑ k : ZMod n, (1 / (n : ℂ)) * charZMod n (i * k) * charZMod n (-(k * j))
      = (1 / (n : ℂ)) * ∑ k : ZMod n, charZMod n (k * (i - j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_assoc, ← charZMod_add]
          congr 2; ring
    _ = (1 / (n : ℂ)) * (if i - j = 0 then (n : ℂ) else 0) := by
          rw [sum_charZMod]
    _ = if i = j then 1 else 0 := by
          by_cases hij : i = j
          · subst hij
            simp only [sub_self, ↓reduceIte]
            field_simp [hnC]
          · have hij' : i - j ≠ 0 := sub_ne_zero.mpr hij
            simp [hij, hij']

/-- The invertible discrete Fourier matrix as an explicit unit in `Matrix (ZMod n) (ZMod n) ℂ`. -/
noncomputable def dftMatUnit (n : ℕ) [NeZero n] : (Matrix (ZMod n) (ZMod n) ℂ)ˣ where
  val := dftMat n
  inv := dftMatInv n
  val_inv := dftMat_mul_dftMatInv n
  inv_val := dftMatInv_mul_dftMat n

lemma dftMat_mul_diagonal_mul_dftMatInv {n : ℕ} [NeZero n]
    (v : ZMod n → ℂ) (i j : ZMod n) :
    (dftMat n * Matrix.diagonal v * dftMatInv n) i j =
      (1 / (n : ℂ)) * ∑ k : ZMod n, v k * charZMod n (k * (j - i)) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, dftMat, dftMatInv, Matrix.of_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hch : charZMod n (-(i * k)) * charZMod n (k * j) = charZMod n (k * (j - i)) := by
    rw [← charZMod_add]
    congr 1; ring
  calc charZMod n (-(i * k)) * v k * ((1 / (n : ℂ)) * charZMod n (k * j))
      = (1 / (n : ℂ)) * (v k * (charZMod n (-(i * k)) * charZMod n (k * j))) := by ring
    _ = (1 / (n : ℂ)) * (v k * charZMod n (k * (j - i))) := by rw [hch]

lemma realCirculantMat_map_ofReal_eq_conj {n : ℕ} [NeZero n]
    {x : ZMod n → ℤ} (hsym : ∀ k : ZMod n, x (-k) = x k) :
    (realCirculantMat x).map Complex.ofReal =
      dftMat n * Matrix.diagonal (fun k => (x k : ℂ)) * dftMatInv n := by
  ext i j
  rw [dftMat_mul_diagonal_mul_dftMatInv]
  simp only [Matrix.map_apply, realCirculantMat, Matrix.of_apply, entryU]
  rw [Complex.ofReal_div, Complex.ofReal_natCast, dftW_complex_eq hsym (j - i)]
  ring

lemma matrix_map_ofReal_mul {n : ℕ} [NeZero n] (A B : Matrix (ZMod n) (ZMod n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

lemma matrix_map_ofReal_one (n : ℕ) [NeZero n] :
    (1 : Matrix (ZMod n) (ZMod n) ℝ).map Complex.ofReal = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

lemma matrix_map_ofReal_injective {n : ℕ} [NeZero n]
    {A B : Matrix (ZMod n) (ZMod n) ℝ}
    (h : A.map Complex.ofReal = B.map Complex.ofReal) : A = B := by
  ext i j
  have hij := congrArg (fun M : Matrix (ZMod n) (ZMod n) ℂ => M i j) h
  simpa using hij

end DFTDiagonalization

section Bijection

/-- Forward direction: every `x : SymSignVec n` defines a real symmetric orthogonal circulant matrix. -/
theorem isRealSymOrthCirculant_realCirculantMat {n : ℕ} [NeZero n]
    {x : ZMod n → ℤ} (hx : IsSymSignVec x) :
    IsRealSymOrthCirculant (realCirculantMat x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j k
    simp only [realCirculantMat, Matrix.of_apply]
    congr 1; ring
  · ext i j
    simp only [Matrix.transpose_apply, realCirculantMat, Matrix.of_apply, entryU]
    rw [show i - j = -(j - i) by ring, dftW_neg]
  · apply matrix_map_ofReal_injective
    rw [matrix_map_ofReal_mul, matrix_map_ofReal_one, realCirculantMat_map_ofReal_eq_conj hx.2]
    have hdiag_sq :
        Matrix.diagonal (fun k : ZMod n => (x k : ℂ)) *
          Matrix.diagonal (fun k : ZMod n => (x k : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact_mod_cast hx.1.mul_self i
      · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, hij]
    calc (dftMat n * Matrix.diagonal (fun k => (x k : ℂ)) * dftMatInv n) *
            (dftMat n * Matrix.diagonal (fun k => (x k : ℂ)) * dftMatInv n)
        = dftMat n * Matrix.diagonal (fun k => (x k : ℂ)) *
            (dftMatInv n * dftMat n) * Matrix.diagonal (fun k => (x k : ℂ)) * dftMatInv n := by
            simp only [Matrix.mul_assoc]
      _ = dftMat n * (Matrix.diagonal (fun k => (x k : ℂ)) *
            Matrix.diagonal (fun k => (x k : ℂ))) * dftMatInv n := by
            rw [dftMatInv_mul_dftMat, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = dftMat n * 1 * dftMatInv n := by rw [hdiag_sq]
      _ = 1 := by rw [Matrix.mul_one, dftMat_mul_dftMatInv]

/-- Injectivity of `x ↦ realCirculantMat x` on symmetric sign vectors. -/
theorem realCirculantMat_injective {n : ℕ} [NeZero n]
    {x₁ x₂ : ZMod n → ℤ} (hx₁ : IsSymSignVec x₁) (hx₂ : IsSymSignVec x₂)
    (heq : realCirculantMat x₁ = realCirculantMat x₂) : x₁ = x₂ := by
  have hC : (realCirculantMat x₁).map Complex.ofReal = (realCirculantMat x₂).map Complex.ofReal :=
    congrArg (Matrix.map · Complex.ofReal) heq
  rw [realCirculantMat_map_ofReal_eq_conj hx₁.2, realCirculantMat_map_ofReal_eq_conj hx₂.2] at hC
  have hdiag :
      Matrix.diagonal (fun k : ZMod n => (x₁ k : ℂ)) =
        Matrix.diagonal (fun k : ZMod n => (x₂ k : ℂ)) := by
    have hconj := congrArg (fun M => dftMatInv n * M * dftMat n) hC
    simp only [← Matrix.mul_assoc, dftMatInv_mul_dftMat, Matrix.one_mul] at hconj
    simpa only [Matrix.mul_assoc, dftMatInv_mul_dftMat, Matrix.mul_one] using hconj
  funext k
  have hk := congrArg (fun M : Matrix (ZMod n) (ZMod n) ℂ => M k k) hdiag
  simp only [Matrix.diagonal_apply_eq] at hk
  exact_mod_cast hk

/-- Surjectivity: every real symmetric orthogonal circulant matrix arises from a symmetric sign vector. -/
theorem exists_symSignVec_of_isRealSymOrthCirculant {n : ℕ} [NeZero n]
    {U : Matrix (ZMod n) (ZMod n) ℝ} (hU : IsRealSymOrthCirculant U) :
    ∃ x : SymSignVec n, U = realCirculantMat x.1 := by
  rcases hU with ⟨hcirc, hsym, horth⟩
  let u : ZMod n → ℝ := fun r => U 0 r
  have hU_entry : ∀ i j : ZMod n, U i j = u (j - i) := by
    intro i j
    have h := hcirc i j (-i)
    simp only [add_neg_cancel] at h
    rw [← h]
    dsimp only [u]
    congr 1; ring
  have hu_sym : ∀ r : ZMod n, u (-r) = u r := by
    intro r
    calc u (-r) = U 0 (-r) := rfl
      _ = U.transpose (-r) 0 := rfl
      _ = U (-r) 0 := by rw [hsym]
      _ = U (-r + r) (0 + r) := (hcirc (-r) 0 r).symm
      _ = U 0 r := by simp
      _ = u r := rfl
  let ev : ZMod n → ℝ := fun k =>
    ∑ r : ZMod n, u r * Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ))
  have hev_neg : ∀ k : ZMod n, ev (-k) = ev k := by
    intro k
    dsimp only [ev]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [cos_two_pi_mul_neg]
  have hev_complex : ∀ k : ZMod n,
      (ev k : ℂ) = ∑ r : ZMod n, (u r : ℂ) * charZMod n (-(k * r)) := by
    intro k
    let S : ℂ := ∑ r : ZMod n, (u r : ℂ) * charZMod n (-(k * r))
    have hre : S.re = ev k := by
      simp only [S, ev, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          charZMod_neg, Complex.conj_re, charZMod_mul_re]
    have hconj : starRingEnd ℂ S = S := by
      simp only [S, map_sum, map_mul, Complex.conj_ofReal]
      calc ∑ r : ZMod n, (u r : ℂ) * starRingEnd ℂ (charZMod n (-(k * r)))
          = ∑ r : ZMod n, (u (-r) : ℂ) * charZMod n (-(k * (-r))) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [hu_sym r, ← charZMod_neg]
              congr 2; ring
        _ = ∑ r : ZMod n, (u r : ℂ) * charZMod n (-(k * r)) :=
              Equiv.sum_comp (Equiv.neg (ZMod n))
                (fun r : ZMod n => (u r : ℂ) * charZMod n (-(k * r)))
    have him : S.im = 0 := by
      have h1 := congrArg Complex.im hconj
      simp at h1
      linarith
    exact Complex.ext (by rw [Complex.ofReal_re, hre]) (by rw [Complex.ofReal_im, him])
  -- Diagonalize U.map Complex.ofReal via dftMatInv and dftMat
  have hdiag : dftMatInv n * U.map Complex.ofReal * dftMat n =
      Matrix.diagonal (fun k => (ev k : ℂ)) := by
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    ext k l
    simp only [Matrix.mul_apply, dftMatInv, dftMat, Matrix.of_apply, Matrix.map_apply]
    calc ∑ j : ZMod n, (∑ i : ZMod n, (1 / (n : ℂ)) * charZMod n (k * i) * (U i j : ℂ)) *
            charZMod n (-(j * l))
        = (1 / (n : ℂ)) * ∑ i : ZMod n, ∑ j : ZMod n,
            (u (j - i) : ℂ) * charZMod n (k * i) * charZMod n (-(j * l)) := by
            simp_rw [hU_entry, Finset.sum_mul]
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = (1 / (n : ℂ)) * ∑ i : ZMod n, ∑ r : ZMod n,
            (u r : ℂ) * charZMod n (-(r * l)) * charZMod n (i * (k - l)) := by
            refine congrArg ((1 / (n : ℂ)) * ·) ?_
            refine Finset.sum_congr rfl fun i _ => ?_
            calc ∑ j : ZMod n, (u (j - i) : ℂ) * charZMod n (k * i) * charZMod n (-(j * l))
                = ∑ r : ZMod n, (u ((i + r) - i) : ℂ) * charZMod n (k * i) *
                    charZMod n (-((i + r) * l)) := by
                    symm
                    exact Equiv.sum_comp (Equiv.addLeft i)
                      (fun j : ZMod n => (u (j - i) : ℂ) * charZMod n (k * i) * charZMod n (-(j * l)))
              _ = ∑ r : ZMod n, (u r : ℂ) * charZMod n (-(r * l)) * charZMod n (i * (k - l)) := by
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [add_sub_cancel_left]
                    have hch : charZMod n (k * i) * charZMod n (-((i + r) * l)) =
                        charZMod n (-(r * l)) * charZMod n (i * (k - l)) := by
                      rw [← charZMod_add, ← charZMod_add]
                      congr 1; ring
                    calc (u r : ℂ) * charZMod n (k * i) * charZMod n (-((i + r) * l))
                        = (u r : ℂ) * (charZMod n (k * i) * charZMod n (-((i + r) * l))) := by ring
                      _ = (u r : ℂ) * (charZMod n (-(r * l)) * charZMod n (i * (k - l))) := by rw [hch]
                      _ = (u r : ℂ) * charZMod n (-(r * l)) * charZMod n (i * (k - l)) := by ring
      _ = (1 / (n : ℂ)) * ∑ r : ZMod n,
            (u r : ℂ) * charZMod n (-(r * l)) * ∑ i : ZMod n, charZMod n (i * (k - l)) := by
            refine congrArg ((1 / (n : ℂ)) * ·) ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
      _ = (1 / (n : ℂ)) * ∑ r : ZMod n,
            (u r : ℂ) * charZMod n (-(r * l)) * (if k - l = 0 then (n : ℂ) else 0) := by
            refine congrArg ((1 / (n : ℂ)) * ·) ?_
            refine Finset.sum_congr rfl fun r _ => by rw [sum_charZMod]
      _ = Matrix.diagonal (fun m => (ev m : ℂ)) k l := by
            by_cases hkl : k = l
            · subst hkl
              simp only [sub_self, ↓reduceIte, Matrix.diagonal_apply_eq]
              rw [← Finset.sum_mul, hev_complex k]
              have hcomm : ∑ r : ZMod n, (u r : ℂ) * charZMod n (-(r * k)) =
                  ∑ r : ZMod n, (u r : ℂ) * charZMod n (-(k * r)) :=
                Finset.sum_congr rfl fun r _ => by rw [mul_comm r k]
              rw [hcomm]
              field_simp [hnC]
            · have hsub : k - l ≠ 0 := sub_ne_zero.mpr hkl
              simp [hsub, Matrix.diagonal_apply_ne, hkl]
  -- Orthogonality U * U = 1 forces (ev k)^2 = 1 for all k
  have hev_sq : ∀ k : ZMod n, ev k = 1 ∨ ev k = -1 := by
    have horthC : U.map Complex.ofReal * U.map Complex.ofReal = 1 := by
      rw [← matrix_map_ofReal_mul, horth, matrix_map_ofReal_one]
    have hsq_diag :
        Matrix.diagonal (fun k : ZMod n => (ev k : ℂ)) *
          Matrix.diagonal (fun k : ZMod n => (ev k : ℂ)) = 1 := by
      rw [← hdiag]
      calc (dftMatInv n * U.map Complex.ofReal * dftMat n) *
              (dftMatInv n * U.map Complex.ofReal * dftMat n)
          = dftMatInv n * U.map Complex.ofReal * (dftMat n * dftMatInv n) *
              U.map Complex.ofReal * dftMat n := by simp only [Matrix.mul_assoc]
        _ = dftMatInv n * (U.map Complex.ofReal * U.map Complex.ofReal) * dftMat n := by
              rw [dftMat_mul_dftMatInv, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [horthC, Matrix.mul_one, dftMatInv_mul_dftMat]
    intro k
    have hk := congrArg (fun M : Matrix (ZMod n) (ZMod n) ℂ => M k k) hsq_diag
    rw [Matrix.diagonal_mul_diagonal] at hk
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hk
    have hkR : ev k * ev k = 1 := by exact_mod_cast hk
    have hfac : (ev k - 1) * (ev k + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  -- Construct x : SymSignVec n from ev
  let x : ZMod n → ℤ := fun k => if ev k = 1 then 1 else -1
  have hx_sym : IsSymSignVec x := by
    refine ⟨fun k => ?_, fun k => ?_⟩
    · dsimp only [x]; split_ifs <;> simp
    · dsimp only [x]; rw [hev_neg k]
  have hx_cast : ∀ k : ZMod n, (x k : ℂ) = (ev k : ℂ) := by
    intro k
    dsimp only [x]
    rcases hev_sq k with h | h
    · simp [h]
    · have hne : ev k ≠ 1 := by linarith
      have hite : (if ev k = 1 then (1 : ℤ) else -1) = -1 :=
        ite_eq_right_iff.mpr fun hc => absurd hc hne
      rw [hite, h]
      norm_num
  refine ⟨⟨x, hx_sym⟩, ?_⟩
  apply matrix_map_ofReal_injective
  rw [realCirculantMat_map_ofReal_eq_conj hx_sym.2]
  have hdiag_eq : Matrix.diagonal (fun k : ZMod n => (x k : ℂ)) =
      Matrix.diagonal (fun k : ZMod n => (ev k : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hx_cast i]
    · simp [Matrix.diagonal_apply_ne, hij]
  rw [hdiag_eq, ← hdiag]
  calc U.map Complex.ofReal
      = 1 * U.map Complex.ofReal * 1 := by simp
    _ = (dftMat n * dftMatInv n) * U.map Complex.ofReal * (dftMat n * dftMatInv n) := by
          rw [dftMat_mul_dftMatInv]
    _ = dftMat n * (dftMatInv n * U.map Complex.ofReal * dftMat n) * dftMatInv n := by
          simp only [Matrix.mul_assoc]

/-- Exact characterization: a real `n × n` matrix belongs to `𝒞_n^{sym}` if and only if
    it equals `realCirculantMat x` for a unique symmetric sign vector `x : SymSignVec n`. -/
theorem isRealSymOrthCirculant_iff_exists_unique_symSignVec {n : ℕ} [NeZero n]
    (U : Matrix (ZMod n) (ZMod n) ℝ) :
    IsRealSymOrthCirculant U ↔ ∃! x : SymSignVec n, U = realCirculantMat x.1 := by
  constructor
  · intro hU
    rcases exists_symSignVec_of_isRealSymOrthCirculant hU with ⟨x, hx⟩
    refine ⟨x, hx, fun y hy => ?_⟩
    apply Subtype.ext
    exact realCirculantMat_injective y.2 x.2 (hy.symm.trans hx)
  · rintro ⟨x, rfl, _⟩
    exact isRealSymOrthCirculant_realCirculantMat x.2

/-- Explicit bijection `SymSignVec n ≃ RealSymOrthCirculant n`. -/
noncomputable def realSymOrthCirculantEquiv (n : ℕ) [NeZero n] :
    SymSignVec n ≃ RealSymOrthCirculant n :=
  Equiv.ofBijective
    (fun x : SymSignVec n => ⟨realCirculantMat x.1, isRealSymOrthCirculant_realCirculantMat x.2⟩)
    ⟨fun x₁ x₂ h => by
        apply Subtype.ext
        exact realCirculantMat_injective x₁.2 x₂.2 (congrArg Subtype.val h),
     fun U => by
        rcases exists_symSignVec_of_isRealSymOrthCirculant U.2 with ⟨x, hx⟩
        exact ⟨x, Subtype.ext hx.symm⟩⟩

noncomputable instance instFintypeRealSymOrthCirculant (n : ℕ) [NeZero n] :
    Fintype (RealSymOrthCirculant n) :=
  Fintype.ofEquiv (SymSignVec n) (realSymOrthCirculantEquiv n)

/-- Uniform expectation over the concrete matrix group `𝒞_n^{sym}`. -/
noncomputable def avgRealSymOrthCirculant {n : ℕ} [NeZero n]
    (f : RealSymOrthCirculant n → ℝ) : ℝ :=
  (∑ B : RealSymOrthCirculant n, f B) / (Fintype.card (RealSymOrthCirculant n) : ℝ)

/-- Uniform expectation over `𝒞_n^{sym}` coincides identically with `avgSym`. -/
theorem avgRealSymOrthCirculant_eq_avgSym {n : ℕ} [NeZero n]
    (f : RealSymOrthCirculant n → ℝ) :
    avgRealSymOrthCirculant f =
      avgSym (fun b : SymSignVec n =>
        f ⟨realCirculantMat b.1, isRealSymOrthCirculant_realCirculantMat b.2⟩) := by
  unfold avgRealSymOrthCirculant avgSym
  rw [Fintype.card_congr (realSymOrthCirculantEquiv n).symm]
  congr 1
  symm
  exact Equiv.sum_comp (realSymOrthCirculantEquiv n) f

end Bijection

section MatrixExponentialBridge

/-- Exact matrix exponential identity: for every `B ∈ 𝒞_n^{sym}` and every `t : ℝ`,
    `exp(i t B) = (cos t) I + (i sin t) B`. -/
theorem exp_I_smul_realSymOrthCirculant {n : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℝ} (hB : IsRealSymOrthCirculant B) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • B.map Complex.ofReal) =
      (Real.cos t : ℂ) • (1 : Matrix (ZMod n) (ZMod n) ℂ) +
        (Complex.I * (Real.sin t : ℂ)) • B.map Complex.ofReal := by
  rcases exists_symSignVec_of_isRealSymOrthCirculant hB with ⟨b, rfl⟩
  let U : (Matrix (ZMod n) (ZMod n) ℂ)ˣ := dftMatUnit n
  have hUval : (U : Matrix (ZMod n) (ZMod n) ℂ) = dftMat n := rfl
  have hUinv : (↑U⁻¹ : Matrix (ZMod n) (ZMod n) ℂ) = dftMatInv n := rfl
  have hBC : (realCirculantMat b.1).map Complex.ofReal =
      (U : Matrix (ZMod n) (ZMod n) ℂ) *
        Matrix.diagonal (fun k => (b.1 k : ℂ)) *
        (↑U⁻¹ : Matrix (ZMod n) (ZMod n) ℂ) :=
    realCirculantMat_map_ofReal_eq_conj b.2.2
  have hsmul :
      (Complex.I * (t : ℂ)) • (realCirculantMat b.1).map Complex.ofReal =
        (U : Matrix (ZMod n) (ZMod n) ℂ) *
          Matrix.diagonal (fun k => Complex.I * (t : ℂ) * (b.1 k : ℂ)) *
          (↑U⁻¹ : Matrix (ZMod n) (ZMod n) ℂ) := by
    rw [hBC, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne, hij]
  rw [hsmul, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hdiag_exp :
      Matrix.diagonal (NormedSpace.exp (fun k : ZMod n => Complex.I * (t : ℂ) * (b.1 k : ℂ))) =
        (Real.cos t : ℂ) • (1 : Matrix (ZMod n) (ZMod n) ℂ) +
          (Complex.I * (Real.sin t : ℂ)) • Matrix.diagonal (fun k : ZMod n => (b.1 k : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hpi : NormedSpace.exp (fun k : ZMod n => Complex.I * (t : ℂ) * (b.1 k : ℂ)) i =
          Complex.exp (Complex.I * (t : ℂ) * (b.1 i : ℂ)) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : ZMod n => ℂ) i) (continuous_apply i)
          (fun k : ZMod n => Complex.I * (t : ℂ) * (b.1 k : ℂ))
      rw [hpi]
      rcases b.2.1 i with h | h
      · rw [h, Int.cast_one, mul_one, mul_comm Complex.I (t : ℂ), Complex.exp_mul_I]
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      · rw [h, Int.cast_neg, Int.cast_one, mul_neg_one,
            show -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg]
        push_cast
        ring
    · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, hij]
  rw [hdiag_exp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hunit : (U : Matrix (ZMod n) (ZMod n) ℂ) * (↑U⁻¹ : Matrix (ZMod n) (ZMod n) ℂ) = 1 :=
    dftMat_mul_dftMatInv n
  rw [hunit, ← hBC]

/-- Exact product identity: `U * B = realCirculantMat (fun k => x k * b k)` on complexifications. -/
lemma realCirculantMat_mul_eq {n : ℕ} [NeZero n]
    {x b : ZMod n → ℤ} (hx : IsSymSignVec x) (hb : IsSymSignVec b) :
    (realCirculantMat x).map Complex.ofReal * (realCirculantMat b).map Complex.ofReal =
      (realCirculantMat (fun k => x k * b k)).map Complex.ofReal := by
  rw [realCirculantMat_map_ofReal_eq_conj hx.2, realCirculantMat_map_ofReal_eq_conj hb.2,
      realCirculantMat_map_ofReal_eq_conj (hx.mul hb).2]
  have hdiag :
      Matrix.diagonal (fun k : ZMod n => (x k : ℂ)) *
        Matrix.diagonal (fun k : ZMod n => (b k : ℂ)) =
      Matrix.diagonal (fun k : ZMod n => ((x k * b k : ℤ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne, hij]
  calc (dftMat n * Matrix.diagonal (fun k => (x k : ℂ)) * dftMatInv n) *
          (dftMat n * Matrix.diagonal (fun k => (b k : ℂ)) * dftMatInv n)
      = dftMat n * Matrix.diagonal (fun k => (x k : ℂ)) * (dftMatInv n * dftMat n) *
          Matrix.diagonal (fun k => (b k : ℂ)) * dftMatInv n := by simp only [Matrix.mul_assoc]
    _ = dftMat n * (Matrix.diagonal (fun k => (x k : ℂ)) *
          Matrix.diagonal (fun k => (b k : ℂ))) * dftMatInv n := by
          rw [dftMatInv_mul_dftMat, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = dftMat n * Matrix.diagonal (fun k => ((x k * b k : ℤ) : ℂ)) * dftMatInv n := by
          rw [hdiag]

/-- Exact curve identity: `U exp(i t B) = (cos t) U + i (sin t) UB` matches `L1Norm x b t`. -/
theorem matrixL1Norm_realCirculantMat_mul_exp {n : ℕ} [NeZero n]
    {x b : ZMod n → ℤ} (hx : IsSymSignVec x) (hb : IsSymSignVec b) (t : ℝ) :
    matrixL1Norm ((realCirculantMat x).map Complex.ofReal *
      NormedSpace.exp ((Complex.I * (t : ℂ)) • (realCirculantMat b).map Complex.ofReal)) =
      L1Norm x b t := by
  have hB : IsRealSymOrthCirculant (realCirculantMat b) :=
    isRealSymOrthCirculant_realCirculantMat hb
  rw [exp_I_smul_realSymOrthCirculant hB t, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, realCirculantMat_mul_eq hx hb]
  rw [← L1Norm_eq_matrix_sum x b t]
  unfold matrixL1Norm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, realCirculantMat,
    Matrix.of_apply, smul_eq_mul, entryV, entryU]
  push_cast
  ring

/-- Exact scaling relation between Banica–Nechita's unnormalized `Φ_BN(U, B)` and `phiFunctional`. -/
theorem phiBN_eq_n_mul_phiFunctional {n : ℕ} [NeZero n]
    {x b : ZMod n → ℤ} (hx : IsSymSignVec x) (hb : IsSymSignVec b) :
    phiBN (realCirculantMat x) (realCirculantMat b) = (n : ℝ) * phiFunctional x b := by
  unfold phiBN phiFunctional
  have hfun :
      (fun t : ℝ => matrixL1Norm ((realCirculantMat x).map Complex.ofReal *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • (realCirculantMat b).map Complex.ofReal))) =
      L1Norm x b := funext fun t => matrixL1Norm_realCirculantMat_mul_exp hx hb t
  rw [hfun]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp [hn]

/-- Exact averaged scaling relation: `E_{B ∈ 𝒞_n^{sym}}[Φ_BN(U, B)] = n · avgPhi x`. -/
theorem avgRealSymOrthCirculant_phiBN_eq {n : ℕ} [NeZero n]
    {x : ZMod n → ℤ} (hx : IsSymSignVec x) :
    avgRealSymOrthCirculant (fun B : RealSymOrthCirculant n =>
      phiBN (realCirculantMat x) B.1) = (n : ℝ) * avgPhi x := by
  rw [avgRealSymOrthCirculant_eq_avgSym]
  have hterm : ∀ b : SymSignVec n,
      phiBN (realCirculantMat x) (realCirculantMat b.1) = (n : ℝ) * phiFunctional x b.1 :=
    fun b => phiBN_eq_n_mul_phiFunctional hx b.2
  simp_rw [hterm]
  rw [avgSym_mul_const]
  rfl

end MatrixExponentialBridge

section PredicateCorrespondence

lemma isAdmissible_iff_realCirculantMat_ne_zero {n : ℕ} [NeZero n]
    {x : ZMod n → ℤ} (hx : IsSymSignVec x) :
    IsAdmissible x ↔ ∀ i j : ZMod n, realCirculantMat x i j ≠ 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  constructor
  · intro hadm i j
    simp only [realCirculantMat, Matrix.of_apply]
    exact entryU_ne_zero hadm (j - i)
  · intro hne
    refine ⟨hx, fun r => ?_⟩
    have h0 := hne 0 r
    simp only [realCirculantMat, Matrix.of_apply, sub_zero, entryU] at h0
    exact (div_ne_zero_iff.mp h0).1

lemma isFlatMatrix_realCirculantMat_iff {n : ℕ} [NeZero n] (x : ZMod n → ℤ) :
    IsFlatMatrix (realCirculantMat x) ↔ IsFlatHadamard x := by
  constructor
  · intro h r
    simpa [realCirculantMat] using h 0 r
  · intro h i j
    simpa [realCirculantMat] using h (j - i)

lemma isFiveExceptionalMatrix_realCirculantMat_iff {n : ℕ} [NeZero n]
    {x : ZMod n → ℤ} (hx : IsSymSignVec x) :
    IsFiveExceptionalMatrix (realCirculantMat x) ↔ IsFiveExceptional x := by
  constructor
  · rintro ⟨rfl, hmat | hmat⟩
    · let x₀ : ZMod 5 → ℤ := fun k => if k = 0 then 1 else -1
      have hx₀ : IsSymSignVec x₀ := by
        refine ⟨fun k => ?_, fun k => ?_⟩
        · dsimp only [x₀]; split_ifs <;> simp
        · dsimp only [x₀]; simp
      have hU₀ : realCirculantMat x = realCirculantMat x₀ := by
        ext i j
        rw [hmat i j]
        simp only [realCirculantMat, Matrix.of_apply, entryU, dftW]
        have hterm : ∀ k : ZMod 5,
            (x₀ k : ℝ) * Real.cos (2 * Real.pi * (k.val : ℝ) * ((j - i).val : ℝ) / ((5 : ℕ) : ℝ)) =
            (if k = 0 then (2 : ℝ) else 0) -
              Real.cos (2 * Real.pi * (k.val : ℝ) * ((j - i).val : ℝ) / ((5 : ℕ) : ℝ)) := by
          intro k
          dsimp only [x₀]
          split_ifs with hk
          · subst hk; simp; ring
          · simp
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, sum_cos_two_pi_mul]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp only [sub_self, ↓reduceIte]; norm_num
        · have hji : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
          simp only [hij, hji, ↓reduceIte]; norm_num
      have hx_eq : x = x₀ := realCirculantMat_injective hx hx₀ hU₀
      exact ⟨rfl, Or.inl fun k => congrFun hx_eq k⟩
    · let x₀ : ZMod 5 → ℤ := fun k => if k = 0 then -1 else 1
      have hx₀ : IsSymSignVec x₀ := by
        refine ⟨fun k => ?_, fun k => ?_⟩
        · dsimp only [x₀]; split_ifs <;> simp
        · dsimp only [x₀]; simp
      have hU₀ : realCirculantMat x = realCirculantMat x₀ := by
        ext i j
        rw [hmat i j]
        simp only [realCirculantMat, Matrix.of_apply, entryU, dftW]
        have hterm : ∀ k : ZMod 5,
            (x₀ k : ℝ) * Real.cos (2 * Real.pi * (k.val : ℝ) * ((j - i).val : ℝ) / ((5 : ℕ) : ℝ)) =
            Real.cos (2 * Real.pi * (k.val : ℝ) * ((j - i).val : ℝ) / ((5 : ℕ) : ℝ)) -
              (if k = 0 then (2 : ℝ) else 0) := by
          intro k
          dsimp only [x₀]
          split_ifs with hk
          · subst hk; simp; ring
          · simp
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, sum_cos_two_pi_mul]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp only [sub_self, ↓reduceIte]; norm_num
        · have hji : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
          simp only [hij, hji, ↓reduceIte]; norm_num
      have hx_eq : x = x₀ := realCirculantMat_injective hx hx₀ hU₀
      exact ⟨rfl, Or.inr fun k => congrFun hx_eq k⟩
  · rintro ⟨rfl, hpat | hpat⟩
    · refine ⟨rfl, Or.inl fun i j => ?_⟩
      simp only [realCirculantMat, Matrix.of_apply, entryU, dftW]
      have hterm : ∀ k : ZMod 5,
          (x k : ℝ) * Real.cos (2 * Real.pi * (k.val : ℝ) * ((j - i).val : ℝ) / ((5 : ℕ) : ℝ)) =
          (if k = 0 then (2 : ℝ) else 0) -
            Real.cos (2 * Real.pi * (k.val : ℝ) * ((j - i).val : ℝ) / ((5 : ℕ) : ℝ)) := by
        intro k
        rw [hpat k]
        split_ifs with hk
        · subst hk; simp; ring
        · simp
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, sum_cos_two_pi_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp only [sub_self, ↓reduceIte]; norm_num
      · have hji : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
        simp only [hij, hji, ↓reduceIte]; norm_num
    · refine ⟨rfl, Or.inr fun i j => ?_⟩
      simp only [realCirculantMat, Matrix.of_apply, entryU, dftW]
      have hterm : ∀ k : ZMod 5,
          (x k : ℝ) * Real.cos (2 * Real.pi * (k.val : ℝ) * ((j - i).val : ℝ) / ((5 : ℕ) : ℝ)) =
          Real.cos (2 * Real.pi * (k.val : ℝ) * ((j - i).val : ℝ) / ((5 : ℕ) : ℝ)) -
            (if k = 0 then (2 : ℝ) else 0) := by
        intro k
        rw [hpat k]
        split_ifs with hk
        · subst hk; simp; ring
        · simp
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, sum_cos_two_pi_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp only [sub_self, ↓reduceIte]; norm_num
      · have hji : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
        simp only [hij, hji, ↓reduceIte]; norm_num

end PredicateCorrespondence

end CirculantInequality
