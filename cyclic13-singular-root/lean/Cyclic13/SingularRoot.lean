import Cyclic13.Data
import Cyclic13.PolyCheck
import Cyclic13.Irreducibility
import Cyclic13.Multiplicity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Nat.Prime.Basic

/-!
# Singular Cyclic 13-Root: Order-6 Galois Orbit, Exact Corank 2, and Multiplicity 4

Formalizes Proposition 1 and Theorem 2 of the paper over `K = ℚ[t]/(f₁₃(t))` and over `ℂ`:
1. Exact multivariable complex Fréchet derivative `hasFDerivAt_cyclicSystem`.
2. Exact 3-variable symmetry reduction (`C₁, C₂, C₄`) and cyclic permutation identity.
3. Order-6 Galois automorphism `galoisPhi : K13 ≃ₐ[ℚ] K13` (`orderOf galoisPhi = 6`) whose
   single orbit generates all 12 nontrivial coordinates `x_{±2^k mod 13} = galoisPhi^k(t)`.
4. For EVERY complex root `α` of `f₁₃`:
   - `pointX α` satisfies all 12 cyclic-13 equations, even symmetry, quarter-turn symmetry,
     and the Galois reciprocal identity `pointX α⁻¹ j = (pointX α j)⁻¹`.
   - Exact Jacobian rank 10 and corank 2 (`Matrix.rank = 10`, `Module.finrank ℂ ker = 2`)
     for `logJacobian`, `cyclicJacobian`, and Mathlib's `fderiv ℂ (cyclicSystem (m := 12))`.
   - Explicit canonical kernel basis `{E⁽¹⁾, E⁽²⁾}` spanning `ker J` and satisfying
     `E⁽²⁾₃ = -E⁽¹⁾₅`.
   - Exact rank 2 / corank 1 of the 3×3 reduced logarithmic Jacobian.
   - Non-vanishing Lyapunov–Schmidt resultant `Res(Q₁, Q₂)(α) ≠ 0`, yielding exact local
     intersection multiplicity 4 both in `ℂ[u, v] / (Q₁, Q₂)` and in `ℂ[[u, v]] / (F₁, F₂)`.
5. Disproof of prime-length simplicity (`prime_cyclic_simple_disproved_fderiv`).
-/

namespace Cyclic13.SingularRoot

open BigOperators Polynomial Matrix
open Cyclic13.Data
open Cyclic13.PolyCheck
open Cyclic13.Irreducibility
open Cyclic13.Multiplicity

noncomputable section

/-! ### Section 1: Cyclic `p`-Root System, Logarithmic Jacobian, and Complex Fréchet Derivative -/

section ProblemStatement

/-- Cyclic correlation function `C_s(x) = ∑_{j : Fin p} x (j + s) / x j` (indices mod `p`). -/
def cyclicF {p : ℕ} (x : Fin p → ℂ) (s : Fin p) : ℂ :=
  ∑ j : Fin p, x (j + s) / x j

/-- Extend `z : Fin m → ℂ` to `x : Fin (m + 1) → ℂ` with `x 0 = 1` and `x (k + 1) = z k`. -/
def extendOne {m : ℕ} (z : Fin m → ℂ) : Fin (m + 1) → ℂ :=
  Fin.cons 1 z

/-- The `m`-dimensional cyclic system `z ↦ (C_1(1, z), ..., C_m(1, z))` for length `p = m + 1`. -/
def cyclicSystem {m : ℕ} (z : Fin m → ℂ) : Fin m → ℂ :=
  fun s => cyclicF (extendOne z) s.succ

/-- Exact `m × m` complex Jacobian matrix `(∂ C_{s+1} / ∂ x_{k+1})_{s, k : Fin m}`. -/
def cyclicJacobian {m : ℕ} (z : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun s k =>
    let x := extendOne z
    (x (k.succ - s.succ))⁻¹ - x (k.succ + s.succ) / (x k.succ) ^ 2

/-- Exact `m × m` logarithmic Jacobian matrix `J_{s, k}(x) = x_k / x_{k-s} - x_{k+s} / x_k`. -/
def logJacobian {m : ℕ} (x : Fin (m + 1) → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun s k => x k.succ / x (k.succ - s.succ) - x (k.succ + s.succ) / x k.succ

theorem logJacobian_eq_cyclicJacobian_mul_diagonal {m : ℕ} (z : Fin m → ℂ) (hz : ∀ k, z k ≠ 0) :
    logJacobian (extendOne z) = cyclicJacobian z * Matrix.diagonal z := by
  ext s k
  simp only [logJacobian, cyclicJacobian, Matrix.mul_diagonal, extendOne, Fin.cons_succ]
  have hzk : z k ≠ 0 := hz k
  field_simp [hzk]

/-- Coordinate linear map `v ↦ ∑ k, (J s k) * v k` as a continuous linear map. -/
def jacobianRowCLM {m : ℕ} (z : Fin m → ℂ) (s : Fin m) : (Fin m → ℂ) →L[ℂ] ℂ :=
  ∑ k : Fin m, (cyclicJacobian z s k) • ContinuousLinearMap.proj (R := ℂ) k

/-- Full Jacobian continuous linear map `(Fin m → ℂ) →L[ℂ] (Fin m → ℂ)`. -/
def cyclicJacobianCLM {m : ℕ} (z : Fin m → ℂ) : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi (jacobianRowCLM z)

theorem cyclicJacobianCLM_apply {m : ℕ} (z v : Fin m → ℂ) :
    cyclicJacobianCLM z v = (cyclicJacobian z) *ᵥ v := by
  ext s
  simp [cyclicJacobianCLM, jacobianRowCLM, Matrix.mulVec, dotProduct]

private def extendCoordCLM {m : ℕ} (j : Fin (m + 1)) : (Fin m → ℂ) →L[ℂ] ℂ :=
  Fin.cases 0 (fun k => ContinuousLinearMap.proj (R := ℂ) k) j

private theorem hasFDerivAt_extendOne_coord {m : ℕ} (z : Fin m → ℂ) (j : Fin (m + 1)) :
    HasFDerivAt (fun w : Fin m → ℂ => extendOne w j) (extendCoordCLM j) z := by
  refine Fin.cases ?_ ?_ j
  · simpa [extendOne, extendCoordCLM] using hasFDerivAt_const (1 : ℂ) z
  · intro k
    simpa [extendOne, extendCoordCLM] using hasFDerivAt_apply k z

private theorem extendOne_ne_zero {m : ℕ} {z : Fin m → ℂ} (hz : ∀ k, z k ≠ 0) (j : Fin (m + 1)) :
    extendOne z j ≠ 0 := by
  refine Fin.cases ?_ ?_ j
  · simp [extendOne]
  · intro k; simpa [extendOne] using hz k

/-- **Analytic Jacobian Bridge Theorem**: for any `m` and any `z ∈ (ℂˣ)^m`, the exact complex
    Fréchet derivative of `cyclicSystem` at `z` is `cyclicJacobianCLM z`. -/
theorem hasFDerivAt_cyclicSystem {m : ℕ} (z : Fin m → ℂ) (hz : ∀ k, z k ≠ 0) :
    HasFDerivAt (cyclicSystem (m := m)) (cyclicJacobianCLM z) z := by
  refine hasFDerivAt_pi.mpr (fun s => ?_)
  have hterm : ∀ j : Fin (m + 1),
      HasFDerivAt (fun w : Fin m → ℂ => extendOne w (j + s.succ) / extendOne w j)
        ((extendOne z j)⁻¹ • extendCoordCLM (j + s.succ) +
          extendOne z (j + s.succ) • ((-(extendOne z j ^ 2)⁻¹) • extendCoordCLM j)) z := by
    intro j
    have hnum := hasFDerivAt_extendOne_coord z (j + s.succ)
    have hden := hasFDerivAt_extendOne_coord z j
    have hinv_raw := (hasFDerivAt_inv (extendOne_ne_zero hz j)).comp z hden
    have hinv : HasFDerivAt (fun w : Fin m → ℂ => (extendOne w j)⁻¹)
        ((-(extendOne z j ^ 2)⁻¹) • extendCoordCLM j) z := by
      refine hinv_raw.congr_fderiv ?_
      ext v
      simp [mul_comm]
    have hmul := hnum.mul hinv
    have hfeq : (fun w : Fin m → ℂ => extendOne w (j + s.succ) / extendOne w j) =
        (fun w : Fin m → ℂ => extendOne w (j + s.succ) * (extendOne w j)⁻¹) :=
      funext fun w => div_eq_mul_inv _ _
    rw [hfeq]
    refine hmul.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
    ring
  have hsum := HasFDerivAt.sum (u := Finset.univ) (fun j _ => hterm j)
  have hsum' : HasFDerivAt (fun w : Fin m → ℂ => cyclicSystem w s)
      (∑ i : Fin (m + 1),
        ((extendOne z i)⁻¹ • extendCoordCLM (i + s.succ) +
          extendOne z (i + s.succ) • ((-(extendOne z i ^ 2)⁻¹) • extendCoordCLM i))) z := by
    have hfeq : (fun w : Fin m → ℂ => cyclicSystem w s) =
        (∑ i : Fin (m + 1), fun w : Fin m → ℂ => extendOne w (i + s.succ) / extendOne w i) := by
      ext w
      simp [cyclicSystem, cyclicF]
    rw [hfeq]
    exact hsum
  refine hsum'.congr_fderiv ?_
  ext v
  simp only [jacobianRowCLM, cyclicJacobian]
  simp [smul_eq_mul]
  rw [Finset.sum_add_distrib]
  have hreindex :
      (∑ j : Fin (m + 1), (extendOne z j)⁻¹ * extendCoordCLM (j + s.succ) v) =
      (∑ j : Fin (m + 1), (extendOne z (j - s.succ))⁻¹ * extendCoordCLM j v) := by
    refine Fintype.sum_equiv (Equiv.addRight s.succ) _ _ (fun j => ?_)
    change (extendOne z j)⁻¹ * extendCoordCLM (j + s.succ) v =
      (extendOne z ((j + s.succ) - s.succ))⁻¹ * extendCoordCLM (j + s.succ) v
    rw [add_sub_cancel_right]
  rw [hreindex, ← Finset.sum_add_distrib, Fin.sum_univ_succ]
  have h0 : extendCoordCLM (0 : Fin (m + 1)) v = 0 := by simp [extendCoordCLM]
  simp only [h0, mul_zero, neg_zero, add_zero, zero_add]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hk : extendCoordCLM k.succ v = v k := by simp [extendCoordCLM]
  rw [hk, div_eq_mul_inv]
  ring

end ProblemStatement

/-! ### Section 2: Symmetry Reduction to 3 Variables `(t, b, c)` -/

section SymmetryReduction

variable {F : Type*} [Field F]

/-- Symmetric 13-vector parameterized by `(t, b, c)` under even (`x_{-j} = x_j`) and
    quarter-turn reciprocal (`x_{5j} = x_j⁻¹`) symmetries. -/
def symPoint (t b c : F) (j : Fin 13) : F :=
  match j.val with
  | 0 => 1
  | 1 => t
  | 2 => b
  | 3 => b⁻¹
  | 4 => c
  | 5 => t⁻¹
  | 6 => c⁻¹
  | 7 => c⁻¹
  | 8 => t⁻¹
  | 9 => c
  | 10 => b⁻¹
  | 11 => b
  | _ => t

def C1_red (t b c : F) : F :=
  1 + (t + t⁻¹) + (b ^ 2 + (b ^ 2)⁻¹) + (b * c + (b * c)⁻¹) +
  (b * t⁻¹ + b⁻¹ * t) + (c * t + (c * t)⁻¹) + (c * t⁻¹ + c⁻¹ * t)

def C2_red (t b c : F) : F :=
  1 + (b + b⁻¹) + (c ^ 2 + (c ^ 2)⁻¹) + (b * t + (b * t)⁻¹) +
  (c * t⁻¹ + c⁻¹ * t) + (b * c⁻¹ + b⁻¹ * c) + (b * t⁻¹ + b⁻¹ * t)

def C4_red (t b c : F) : F :=
  1 + (c + c⁻¹) + (t ^ 2 + (t ^ 2)⁻¹) + (b * c + (b * c)⁻¹) +
  (c * t + (c * t)⁻¹) + (b * t + (b * t)⁻¹) + (b * c⁻¹ + b⁻¹ * c)

/-- Exact cyclic permutation symmetry of the reduced 3-variable system (Eq. (7) of Paper 1). -/
theorem reduced_cyclic_symmetry {t b c : F} (ht : t ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    C2_red t b c = C1_red b c t⁻¹ ∧ C4_red t b c = C2_red b c t⁻¹ ∧
    C4_red t b c = C1_red c t⁻¹ b⁻¹ := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [C1_red, C2_red, C4_red]
    field_simp [ht, hb, hc]
    ring

private theorem sum_fin13 {M : Type*} [AddCommMonoid M] (f : Fin 13 → M) :
    ∑ j : Fin 13, f j =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + f 12))))))))))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
  rfl

private theorem fin13_sum_collapse {F : Type*} [Field F] (f : Fin 13 → F) :
    ∑ j : Fin 13, f j =
    f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + (f ⟨3, by decide⟩ +
    (f ⟨4, by decide⟩ + (f ⟨5, by decide⟩ + (f ⟨6, by decide⟩ + (f ⟨7, by decide⟩ +
    (f ⟨8, by decide⟩ + (f ⟨9, by decide⟩ + (f ⟨10, by decide⟩ + (f ⟨11, by decide⟩ +
    f ⟨12, by decide⟩))))))))))) :=
  sum_fin13 f

private theorem fin13_mk_add_succ_val (k m : ℕ) (hk : k < 13) (hm : m < 12) :
    ((⟨k, hk⟩ : Fin 13) + (⟨m, hm⟩ : Fin 12).succ).val = (k + m + 1) % 13 := rfl

/-- Under even and quarter-turn reciprocal symmetries, all 12 cyclic-13 equations collapse
    identically to `C1_red, C2_red, C4_red`. -/
theorem symPoint_equations_collapse {t b c : F} (ht : t ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (s : Fin 12) :
    (∑ j : Fin 13, symPoint t b c (j + s.succ) / symPoint t b c j) =
      match s.val with
      | 0 | 4 | 7 | 11 => C1_red t b c
      | 1 | 2 | 9 | 10 => C2_red t b c
      | _ => C4_red t b c := by
  rw [fin13_sum_collapse]
  fin_cases s <;>
  · simp only [symPoint, fin13_mk_add_succ_val, Nat.reduceAdd, Nat.reduceMod]
    simp only [C1_red, C2_red, C4_red,
      div_eq_mul_inv, inv_inv, inv_pow, _root_.mul_inv_rev, inv_one, mul_one, one_mul,
      mul_inv_cancel₀ ht, inv_mul_cancel₀ ht, mul_inv_cancel₀ hb, inv_mul_cancel₀ hb,
      mul_inv_cancel₀ hc, inv_mul_cancel₀ hc]
    ring

end SymmetryReduction

/-! ### Section 3: Order-6 Galois Automorphism on `K = ℚ[t]/(f₁₃(t))` (Proposition 1) -/

section GaloisOrbit

instance : Fact (Irreducible f13Rat) := ⟨f13_irreducible_rat⟩

/-- The degree-12 palindromic number field `K = ℚ[t]/(f₁₃(t))`. -/
abbrev K13 : Type := AdjoinRoot f13Rat

instance : CharZero K13 :=
  charZero_of_injective_algebraMap (algebraMap ℚ K13).injective

def tK13 : K13 := AdjoinRoot.root f13Rat

private theorem aeval_f13Rat_eq_aeval_f13Int {R : Type*} [Field R] [Algebra ℚ R] (x : R) :
    Polynomial.aeval x f13Rat = Polynomial.aeval x f13Int := by
  have hmap : f13Rat = f13Int.map (algebraMap ℤ ℚ) := rfl
  rw [hmap, Polynomial.aeval_map_algebraMap]

private theorem aeval_tK13_eq_mk (q : ℚ[X]) :
    Polynomial.aeval tK13 q = AdjoinRoot.mk f13Rat q := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl

theorem fPoly_tK13 : evalList fPoly tK13 = 0 := by
  have h1 : Polynomial.aeval tK13 f13Rat = 0 := by
    rw [aeval_tK13_eq_mk, AdjoinRoot.mk_self]
  rw [evalList_fPoly_eq_aeval, ← aeval_f13Rat_eq_aeval_f13Int, h1]

theorem evalList_bPowPoly_eq {R : Type*} [Field R] [CharZero R] (α : R)
    (hf : evalList fPoly α = 0) :
    let D : R := (denom : R)
    let β : R := evalList bPoly α / D
    ∀ k : Fin 13, evalList (bPowPoly k) α / D = β ^ k.val := by
  intro D β
  have hD : D ≠ 0 := by norm_num [D, denom]
  have haux : ∀ n (hn : n < 13), evalList (bPowPoly ⟨n, hn⟩) α / D = β ^ n := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 := evalList_eq_of_polyEq check_bPow_0 α
      have hfin : (⟨0, hn⟩ : Fin 13) = 0 := rfl
      rw [hfin, h0]
      simp [D, hD]
    | succ n ih =>
      intro hn
      have hstep := evalList_eq_of_polyModEq (check_bPow_step ⟨n, by omega⟩) α hf
      rw [evalList_polyScale, evalList_polyMul] at hstep
      have hs : (⟨n + 1, hn⟩ : Fin 13) = (⟨n, by omega⟩ : Fin 12).succ := rfl
      have hc : (⟨n, by omega⟩ : Fin 12).castSucc = ⟨n, by omega⟩ := rfl
      rw [hs]
      have hdiv : evalList (bPowPoly (⟨n, by omega⟩ : Fin 12).succ) α / D =
          (evalList (bPowPoly (⟨n, by omega⟩ : Fin 12).castSucc) α / D) * (evalList bPoly α / D) := by
        field_simp [D, hD]
        rw [mul_comm]
        simpa [D] using hstep
      rw [hdiv, hc, ih (by omega), pow_succ]
  exact fun k => haux k.val k.isLt

theorem evalList_evalAtB13 {R : Type*} [Field R] [CharZero R] (α : R)
    (hf : evalList fPoly α = 0) (coeffs : List Int) (hlen : coeffs.length ≤ 13) :
    evalList (evalAtB13 coeffs) α / (denom : R) =
    evalList coeffs (evalList bPoly α / (denom : R)) := by
  set D : R := (denom : R)
  set β : R := evalList bPoly α / D
  have hD : D ≠ 0 := by norm_num [D, denom]
  rw [evalAtB13, evalList_foldl_polyAdd, evalList_nil, zero_add]
  have hsum : ((List.finRange 13).map (fun k =>
      evalList (polyScale (coeffs.getD k.val 0) (bPowPoly k)) α)).sum / D =
      ∑ k : Fin 13, ((coeffs.getD k.val 0 : Int) : R) * β ^ k.val := by
    rw [← Fin.sum_univ_def, Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [evalList_polyScale, mul_div_assoc, evalList_bPowPoly_eq α hf k]
  rw [hsum]
  -- Match ∑_{k < 13} c_k β^k with Horner evalList coeffs β
  have hhorner : ∀ (l : List Int) (m : ℕ), l.length ≤ m →
      ∑ k : Fin m, ((l.getD k.val 0 : Int) : R) * β ^ k.val = evalList l β := by
    intro l
    induction l with
    | nil =>
      intro m _
      simp
    | cons a l ih =>
      intro m hm
      cases m with
      | zero => simp at hm
      | succ m =>
        rw [Fin.sum_univ_succ]
        simp only [List.getD_cons_zero, Fin.val_zero, pow_zero, mul_one,
          List.getD_cons_succ, Fin.val_succ, pow_succ', evalList_cons]
        have hpull : (∑ k : Fin m, ((l.getD k.val 0 : Int) : R) * (β * β ^ k.val)) =
            β * ∑ k : Fin m, ((l.getD k.val 0 : Int) : R) * β ^ k.val := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
        rw [hpull, ih m (by simpa using hm)]
  exact hhorner coeffs 13 hlen

def bK13 : K13 := evalList bPoly tK13 / (denom : K13)
def cK13 : K13 := evalList cPoly tK13 / (denom : K13)
def xK13 (j : Fin 13) : K13 := evalList (uPoly j) tK13 / (denom : K13)
def yK13 (j : Fin 13) : K13 := evalList (vPoly j) tK13 / (denom : K13)

theorem xK13_mul_yK13 (j : Fin 13) : xK13 j * yK13 j = 1 := by
  have hD : (denom : K13) ≠ 0 := by norm_num [denom]
  have heq := evalList_eq_of_polyModEq (check_inv_all j) tK13 fPoly_tK13
  rw [evalList_polyMul] at heq
  simp only [evalList_cons, evalList_nil, mul_zero, add_zero, Int.cast_mul] at heq
  unfold xK13 yK13
  rw [div_mul_div_comm, heq, div_self (mul_ne_zero hD hD)]

theorem xK13_ne_zero (j : Fin 13) : xK13 j ≠ 0 := fun h0 => by
  have := xK13_mul_yK13 j; rw [h0, zero_mul] at this; exact zero_ne_one this

theorem tK13_inv_eq : tK13⁻¹ = evalList tInvPoly tK13 := by
  have heq := evalList_eq_of_polyModEq check_tInv_exact tK13 fPoly_tK13
  rw [evalList_polyMul] at heq
  simp only [evalList_cons, evalList_nil, Int.cast_zero, Int.cast_one, mul_zero, add_zero,
    zero_add, mul_one] at heq
  exact inv_eq_of_mul_eq_one_right heq

theorem f13Rat_aeval_bK13 : Polynomial.aeval bK13 f13Rat = 0 := by
  have h1 : Polynomial.aeval bK13 f13Rat = evalList fPoly bK13 := by
    rw [aeval_f13Rat_eq_aeval_f13Int, evalList_fPoly_eq_aeval]
  rw [h1]
  unfold bK13
  rw [← evalList_evalAtB13 tK13 fPoly_tK13 fPoly (by decide)]
  rw [evalList_eq_zero_of_polyModZero check_f_of_b tK13 fPoly_tK13, zero_div]

/-- The `ℚ`-algebra endomorphism `φ : K13 →ₐ[ℚ] K13` mapping `t ↦ b(t)`. -/
def galoisPhiHom : K13 →ₐ[ℚ] K13 :=
  AdjoinRoot.liftAlgHom f13Rat (Algebra.ofId ℚ K13) bK13 f13Rat_aeval_bK13

theorem galoisPhiHom_t : galoisPhiHom tK13 = bK13 :=
  AdjoinRoot.liftAlgHom_root f13Rat (Algebra.ofId ℚ K13) bK13 f13Rat_aeval_bK13

theorem galoisPhiHom_evalList (p : List Int) (x : K13) :
    galoisPhiHom (evalList p x) = evalList p (galoisPhiHom x) := by
  induction p with
  | nil => simp [evalList]
  | cons a p ih => simp [evalList, ih]

theorem galoisPhiHom_b : galoisPhiHom bK13 = cK13 := by
  have hD : (denom : K13) ≠ 0 := by norm_num [denom]
  unfold bK13 cK13
  rw [map_div₀, map_intCast, galoisPhiHom_evalList, galoisPhiHom_t]
  change evalList bPoly (evalList bPoly tK13 / (denom : K13)) / (denom : K13) = evalList cPoly tK13 / (denom : K13)
  rw [← evalList_evalAtB13 tK13 fPoly_tK13 bPoly (by decide)]
  have heq := evalList_eq_of_polyModEq check_b_of_b tK13 fPoly_tK13
  rw [evalList_polyScale] at heq
  rw [heq]
  field_simp [hD]

theorem galoisPhiHom_c : galoisPhiHom cK13 = tK13⁻¹ := by
  have hD : (denom : K13) ≠ 0 := by norm_num [denom]
  unfold cK13
  rw [map_div₀, map_intCast, galoisPhiHom_evalList, galoisPhiHom_t]
  change evalList cPoly (evalList bPoly tK13 / (denom : K13)) / (denom : K13) = tK13⁻¹
  rw [← evalList_evalAtB13 tK13 fPoly_tK13 cPoly (by decide)]
  have heq := evalList_eq_of_polyModEq check_c_of_b tK13 fPoly_tK13
  rw [evalList_polyScale] at heq
  rw [heq, tK13_inv_eq]
  simp only [Int.cast_mul]
  field_simp [hD]

theorem galoisPhiHom_pow6 :
    galoisPhiHom.comp (galoisPhiHom.comp (galoisPhiHom.comp
      (galoisPhiHom.comp (galoisPhiHom.comp galoisPhiHom)))) = AlgHom.id ℚ K13 := by
  apply AdjoinRoot.algHom_ext
  change galoisPhiHom (galoisPhiHom (galoisPhiHom (galoisPhiHom (galoisPhiHom (galoisPhiHom tK13))))) = tK13
  rw [galoisPhiHom_t, galoisPhiHom_b, galoisPhiHom_c, map_inv₀, galoisPhiHom_t,
    map_inv₀, galoisPhiHom_b, map_inv₀, galoisPhiHom_c, inv_inv]

/-- **Order-6 Galois Automorphism `φ ∈ Aut(K/ℚ)`** (Proposition 1(2)). -/
def galoisPhi : K13 ≃ₐ[ℚ] K13 :=
  AlgEquiv.ofAlgHom galoisPhiHom
    (galoisPhiHom.comp (galoisPhiHom.comp (galoisPhiHom.comp (galoisPhiHom.comp galoisPhiHom))))
    galoisPhiHom_pow6
    (by
      apply AdjoinRoot.algHom_ext
      change galoisPhiHom (galoisPhiHom (galoisPhiHom (galoisPhiHom (galoisPhiHom (galoisPhiHom tK13))))) = tK13
      rw [galoisPhiHom_t, galoisPhiHom_b, galoisPhiHom_c, map_inv₀, galoisPhiHom_t,
        map_inv₀, galoisPhiHom_b, map_inv₀, galoisPhiHom_c, inv_inv])

theorem galoisPhi_apply (x : K13) : galoisPhi x = galoisPhiHom x := rfl

private theorem evalList_ne_zero_of_deg_lt_12 (p : List Int) (hlen : p.length ≤ 12)
    (hne : ∃ k < p.length, p.getD k 0 ≠ 0) : evalList p tK13 ≠ 0 := by
  -- Convert p to a nonzero rational polynomial of degree < 12; irreducible f13Rat cannot divide it!
  let q : ℚ[X] := ∑ k : Fin 12, C ((p.getD k.val 0 : Int) : ℚ) * X ^ k.val
  have hq_eval : Polynomial.aeval tK13 q = evalList p tK13 := by
    have hhorner : ∀ (l : List Int) (m : ℕ), l.length ≤ m →
        ∑ k : Fin m, ((l.getD k.val 0 : Int) : K13) * tK13 ^ k.val = evalList l tK13 := by
      intro l
      induction l with
      | nil => intro m _; simp
      | cons a l ih =>
        intro m hm
        cases m with
        | zero => simp at hm
        | succ m =>
          rw [Fin.sum_univ_succ]
          simp only [List.getD_cons_zero, Fin.val_zero, pow_zero, mul_one,
            List.getD_cons_succ, Fin.val_succ, pow_succ', evalList_cons]
          have hpull : (∑ k : Fin m, ((l.getD k.val 0 : Int) : K13) * (tK13 * tK13 ^ k.val)) =
              tK13 * ∑ k : Fin m, ((l.getD k.val 0 : Int) : K13) * tK13 ^ k.val := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
          rw [hpull, ih m (by simpa using hm)]
    simp only [q, map_sum, map_mul, map_pow, aeval_C, aeval_X, eq_ratCast, Rat.cast_intCast]
    exact hhorner p 12 hlen
  have hq_ne : q ≠ 0 := by
    rcases hne with ⟨k, hk, hknz⟩
    intro h0
    have hc : q.coeff k = 0 := by rw [h0]; simp
    have hck : q.coeff k = ((p.getD k 0 : Int) : ℚ) := by
      have hsum_coeff : q.coeff k = ∑ i : Fin 12, (C ((p.getD i.val 0 : Int) : ℚ) * X ^ i.val).coeff k := by
        simpa [q] using (map_sum (Polynomial.lcoeff ℚ k) _ Finset.univ)
      rw [hsum_coeff, Finset.sum_eq_single (⟨k, by omega⟩ : Fin 12)]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro i _ hne'
        have hne_val : k ≠ i.val := fun heq => hne' (Fin.ext heq.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne_val]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hck] at hc
    exact hknz (Int.cast_eq_zero.mp hc)
  have hq_deg : q.natDegree < 12 := by
    apply Polynomial.natDegree_lt_iff_degree_lt hq_ne |>.mpr
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe 12)]
    intro k _
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k.val _) (WithBot.coe_lt_coe.mpr k.isLt)
  intro hev0
  rw [← hq_eval, aeval_tK13_eq_mk, AdjoinRoot.mk_eq_zero] at hev0
  have hle := Polynomial.natDegree_le_of_dvd hev0 hq_ne
  rw [f13Rat_natDegree] at hle
  omega

/-- **Proposition 1(2): Exact Order-6 Galois Orbit Theorem**:
    `galoisPhi` has exact order 6 in `Aut(K/ℚ)`, its iterates cycle
    `t ↦ b ↦ c ↦ t⁻¹ ↦ b⁻¹ ↦ c⁻¹ ↦ t`, and all 12 nontrivial coordinates satisfy
    `x_{±2^k mod 13} = (galoisPhi ^ k) t`. -/
theorem galois_order6_orbit :
    Module.finrank ℚ K13 = 12 ∧
    galoisPhi ^ 6 = 1 ∧
    orderOf galoisPhi = 6 ∧
    (galoisPhi ^ 0) tK13 = tK13 ∧
    (galoisPhi ^ 1) tK13 = bK13 ∧
    (galoisPhi ^ 2) tK13 = cK13 ∧
    (galoisPhi ^ 3) tK13 = tK13⁻¹ ∧
    (galoisPhi ^ 4) tK13 = bK13⁻¹ ∧
    (galoisPhi ^ 5) tK13 = cK13⁻¹ ∧
    (∀ k : Fin 6,
      let j : Fin 13 := ⟨(2 ^ k.val) % 13, Nat.mod_lt _ (by decide)⟩
      xK13 j = (galoisPhi ^ k.val) tK13 ∧ xK13 (-j) = (galoisPhi ^ k.val) tK13) := by
  have hfinrank : Module.finrank ℚ K13 = 12 := by
    rw [(AdjoinRoot.powerBasis f13_irreducible_rat.ne_zero).finrank,
        AdjoinRoot.powerBasis_dim, f13Rat_natDegree]
  have hp0 : (galoisPhi ^ 0) tK13 = tK13 := rfl
  have hp1 : (galoisPhi ^ 1) tK13 = bK13 := by
    rw [pow_one, galoisPhi_apply, galoisPhiHom_t]
  have hp2 : (galoisPhi ^ 2) tK13 = cK13 := by
    rw [pow_two, AlgEquiv.mul_apply, galoisPhi_apply, galoisPhi_apply, galoisPhiHom_t, galoisPhiHom_b]
  have hp3 : (galoisPhi ^ 3) tK13 = tK13⁻¹ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', AlgEquiv.mul_apply, hp2, galoisPhi_apply, galoisPhiHom_c]
  have hp4 : (galoisPhi ^ 4) tK13 = bK13⁻¹ := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ', AlgEquiv.mul_apply, hp3, map_inv₀, galoisPhi_apply, galoisPhiHom_t]
  have hp5 : (galoisPhi ^ 5) tK13 = cK13⁻¹ := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ', AlgEquiv.mul_apply, hp4, map_inv₀, galoisPhi_apply, galoisPhiHom_b]
  have hpow6 : galoisPhi ^ 6 = 1 := by
    ext x
    have h6 : (galoisPhi ^ 6) x = galoisPhi (galoisPhi (galoisPhi (galoisPhi (galoisPhi (galoisPhi x))))) := by
      rw [show (6 : ℕ) = 1 + (1 + (1 + (1 + (1 + 1)))) from rfl]
      simp only [pow_add, pow_one, AlgEquiv.mul_apply]
    rw [h6]
    exact congrArg (fun f : K13 →ₐ[ℚ] K13 => f x) galoisPhiHom_pow6
  have hD : (denom : K13) ≠ 0 := by norm_num [denom]
  have hx1 : xK13 1 = tK13 := by
    change evalList [0, 3555, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] tK13 / (denom : K13) = tK13
    simp only [evalList, denom, Int.cast_zero, Int.cast_ofNat, mul_zero, add_zero, zero_add]
    field_simp [hD]
  have hx2 : xK13 2 = bK13 := rfl
  have hx4 : xK13 4 = cK13 := rfl
  have hx5 : xK13 5 = tK13⁻¹ := by
    rw [← hx1]
    change yK13 1 = (xK13 1)⁻¹
    exact (inv_eq_of_mul_eq_one_right (xK13_mul_yK13 1)).symm
  have hx3 : xK13 3 = bK13⁻¹ := by
    rw [← hx2]
    change yK13 2 = (xK13 2)⁻¹
    exact (inv_eq_of_mul_eq_one_right (xK13_mul_yK13 2)).symm
  have hx6 : xK13 6 = cK13⁻¹ := by
    rw [← hx4]
    change yK13 4 = (xK13 4)⁻¹
    exact (inv_eq_of_mul_eq_one_right (xK13_mul_yK13 4)).symm
  have hne_t : ∀ j : Fin 13, j.val ∈ ({2, 3, 4, 5, 6} : Finset ℕ) → xK13 j ≠ tK13 := by
    intro j hj hEq
    rw [← hx1] at hEq
    have hsub : evalList (polySub (uPoly j) (uPoly 1)) tK13 = 0 := by
      rw [evalList_polySub]
      unfold xK13 at hEq
      exact sub_eq_zero.mpr (div_left_inj₀ hD |>.mp hEq)
    have hlen : (polySub (uPoly j) (uPoly 1)).length ≤ 12 := by
      fin_cases j <;> simp at hj <;> decide
    have hnz : ∃ k < (polySub (uPoly j) (uPoly 1)).length,
        (polySub (uPoly j) (uPoly 1)).getD k 0 ≠ 0 := by
      refine ⟨0, ?_, ?_⟩
      · fin_cases j <;> simp at hj <;> decide
      · fin_cases j <;> simp at hj <;> decide
    exact evalList_ne_zero_of_deg_lt_12 _ hlen hnz hsub
  have hord : orderOf galoisPhi = 6 := by
    refine (orderOf_eq_iff (by decide : 0 < 6)).mpr ⟨hpow6, fun m hm hpos hpowm => ?_⟩
    have hval := congrArg (fun e => e tK13) hpowm
    change (galoisPhi ^ m) tK13 = tK13 at hval
    match m with
    | 0 => omega
    | 1 => rw [hp1, ← hx2] at hval; exact hne_t 2 (by decide) hval
    | 2 => rw [hp2, ← hx4] at hval; exact hne_t 4 (by decide) hval
    | 3 => rw [hp3, ← hx5] at hval; exact hne_t 5 (by decide) hval
    | 4 => rw [hp4, ← hx3] at hval; exact hne_t 3 (by decide) hval
    | 5 => rw [hp5, ← hx6] at hval; exact hne_t 6 (by decide) hval
    | _ + 6 => omega
  have horb : ∀ k : Fin 6,
      let j : Fin 13 := ⟨(2 ^ k.val) % 13, Nat.mod_lt _ (by decide)⟩
      xK13 j = (galoisPhi ^ k.val) tK13 ∧ xK13 (-j) = (galoisPhi ^ k.val) tK13 := by
    intro k
    fin_cases k
    · change xK13 1 = (galoisPhi ^ 0) tK13 ∧ xK13 12 = (galoisPhi ^ 0) tK13
      rw [hp0]; exact ⟨hx1, hx1⟩
    · change xK13 2 = (galoisPhi ^ 1) tK13 ∧ xK13 11 = (galoisPhi ^ 1) tK13
      rw [hp1]; exact ⟨hx2, hx2⟩
    · change xK13 4 = (galoisPhi ^ 2) tK13 ∧ xK13 9 = (galoisPhi ^ 2) tK13
      rw [hp2]; exact ⟨hx4, hx4⟩
    · change xK13 8 = (galoisPhi ^ 3) tK13 ∧ xK13 5 = (galoisPhi ^ 3) tK13
      rw [hp3]; exact ⟨hx5, hx5⟩
    · change xK13 3 = (galoisPhi ^ 4) tK13 ∧ xK13 10 = (galoisPhi ^ 4) tK13
      rw [hp4]; exact ⟨hx3, hx3⟩
    · change xK13 6 = (galoisPhi ^ 5) tK13 ∧ xK13 7 = (galoisPhi ^ 5) tK13
      rw [hp5]; exact ⟨hx6, hx6⟩
  exact ⟨hfinrank, hpow6, hord, hp0, hp1, hp2, hp3, hp4, hp5, horb⟩

end GaloisOrbit

/-! ### Section 4: Complex Roots, Exact Rank 10 / Corank 2, and Multiplicity 4 (Theorem 2) -/

section ComplexRootAndMultiplicity

private theorem fin13Add_eq (j : Fin 13) (s : Fin 12) :
    fin13Add j.val (s.val + 1) = j + s.succ := by
  ext; simp [fin13Add, Fin.val_add]

private theorem fin13Sub_eq (k s : Fin 12) :
    fin13Sub (k.val + 1) (s.val + 1) = k.succ - s.succ := by
  revert k s; decide

/-- Coordinate vector `x(α) ∈ (ℂˣ)¹³` attached to any complex root `α` of `f₁₃`. -/
def pointX (α : ℂ) (j : Fin 13) : ℂ := evalList (uPoly j) α / (denom : ℂ)

/-- Reciprocal coordinate vector `y(α) ∈ (ℂˣ)¹³` attached to `α`. -/
def pointY (α : ℂ) (j : Fin 13) : ℂ := evalList (vPoly j) α / (denom : ℂ)

/-- Nontrivial 12-coordinate vector `z(α) = (x₁(α), ..., x₁₂(α)) ∈ (ℂˣ)¹²`. -/
def pointZ (α : ℂ) (k : Fin 12) : ℂ := pointX α k.succ

theorem pointX_zero (α : ℂ) : pointX α 0 = 1 := by
  unfold pointX; simp only [uPoly, evalList, denom]; norm_num

theorem pointX_one (α : ℂ) : pointX α 1 = α := by
  unfold pointX; simp only [uPoly, denom]; norm_num

theorem extendOne_pointZ (α : ℂ) : extendOne (pointZ α) = pointX α := by
  ext j
  refine Fin.cases ?_ ?_ j
  · simp [extendOne, pointX_zero]
  · intro k; simp [extendOne, pointZ]

theorem pointX_mul_pointY {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) (j : Fin 13) :
    pointX α j * pointY α j = 1 := by
  have hfα : evalList fPoly α = 0 := by rw [evalList_fPoly_eq_eval_complex]; exact hα
  have hD : (denom : ℂ) ≠ 0 := by norm_num [denom]
  have heq := evalList_eq_of_polyModEq (check_inv_all j) α hfα
  rw [evalList_polyMul] at heq
  simp only [evalList_cons, evalList_nil, mul_zero, add_zero, Int.cast_mul] at heq
  unfold pointX pointY
  rw [div_mul_div_comm, heq, div_self (mul_ne_zero hD hD)]

theorem pointX_ne_zero {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) (j : Fin 13) :
    pointX α j ≠ 0 := fun h0 => by
  have := pointX_mul_pointY hα j; rw [h0, zero_mul] at this; exact zero_ne_one this

theorem pointY_eq_inv {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) (j : Fin 13) :
    pointY α j = (pointX α j)⁻¹ :=
  inv_eq_of_mul_eq_one_right (pointX_mul_pointY hα j) |>.symm ▸
    (eq_inv_of_mul_eq_one_right (pointX_mul_pointY hα j))

theorem root_ne_zero {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) : α ≠ 0 := by
  have := pointX_ne_zero hα 1
  rwa [pointX_one] at this

theorem pointX_even (α : ℂ) (j : Fin 13) : pointX α (-j) = pointX α j := by
  fin_cases j <;> rfl

theorem pointX_quarter_turn {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) (j : Fin 13) :
    pointX α (5 * j) = (pointX α j)⁻¹ := by
  rw [← pointY_eq_inv hα j]
  fin_cases j <;> rfl

/-- Crucial Galois reciprocal identity: `x_j(α⁻¹) = x_j(α)⁻¹` for every root `α` of `f₁₃`. -/
theorem pointX_galois_inv {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) (j : Fin 13) :
    pointX α⁻¹ j = (pointX α j)⁻¹ := by
  have hfα : evalList fPoly α = 0 := by rw [evalList_fPoly_eq_eval_complex]; exact hα
  have hti : evalList tInvPoly α = α⁻¹ := by
    have heq := evalList_eq_of_polyModEq check_tInv_exact α hfα
    rw [evalList_polyMul] at heq
    simp only [evalList_cons, evalList_nil, Int.cast_zero, Int.cast_one, mul_zero, add_zero,
      zero_add, mul_one] at heq
    exact (inv_eq_of_mul_eq_one_right heq).symm
  have hpow : ∀ k : Fin 12, evalList (tInvPowPoly k) α = (α⁻¹) ^ k.val := by
    have haux : ∀ n (hn : n < 12), evalList (tInvPowPoly ⟨n, hn⟩) α = (α⁻¹) ^ n := by
      intro n
      induction n with
      | zero =>
        intro hn
        have h0 := evalList_eq_of_polyEq check_tInvPow_0 α
        have hfin : (⟨0, hn⟩ : Fin 12) = 0 := rfl
        rw [hfin, h0]; simp
      | succ n ih =>
        intro hn
        have hstep := evalList_eq_of_polyModEq (check_tInvPow_step ⟨n, by omega⟩) α hfα
        rw [evalList_polyMul, hti] at hstep
        have hs : (⟨n + 1, hn⟩ : Fin 12) = (⟨n, by omega⟩ : Fin 11).succ := rfl
        have hc : (⟨n, by omega⟩ : Fin 11).castSucc = ⟨n, by omega⟩ := rfl
        rw [hs, hstep, hc, ih (by omega), pow_succ]
    exact fun k => haux k.val k.isLt
  have heval12 : evalList (evalAtTInv12 (uPoly j)) α = evalList (uPoly j) α⁻¹ := by
    rw [evalAtTInv12, evalList_foldl_polyAdd, evalList_nil, zero_add]
    have hsum : ((List.finRange 12).map (fun k =>
        evalList (polyScale ((uPoly j).getD k.val 0) (tInvPowPoly k)) α)).sum =
        ∑ k : Fin 12, (((uPoly j).getD k.val 0 : Int) : ℂ) * (α⁻¹) ^ k.val := by
      rw [← Fin.sum_univ_def]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [evalList_polyScale, hpow k]
    rw [hsum]
    have hlen : (uPoly j).length ≤ 12 := by fin_cases j <;> decide
    have hhorner : ∀ (l : List Int) (m : ℕ), l.length ≤ m →
        ∑ k : Fin m, ((l.getD k.val 0 : Int) : ℂ) * (α⁻¹) ^ k.val = evalList l α⁻¹ := by
      intro l
      induction l with
      | nil => intro m _; simp
      | cons a l ih =>
        intro m hm
        cases m with
        | zero => simp at hm
        | succ m =>
          rw [Fin.sum_univ_succ]
          simp only [List.getD_cons_zero, Fin.val_zero, pow_zero, mul_one,
            List.getD_cons_succ, Fin.val_succ, pow_succ', evalList_cons]
          have hpull : (∑ k : Fin m, ((l.getD k.val 0 : Int) : ℂ) * (α⁻¹ * (α⁻¹) ^ k.val)) =
              α⁻¹ * ∑ k : Fin m, ((l.getD k.val 0 : Int) : ℂ) * (α⁻¹) ^ k.val := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
          rw [hpull, ih m (by simpa using hm)]
    exact hhorner (uPoly j) 12 hlen
  have hgal := evalList_eq_of_polyModEq (check_galois_inv_all j) α hfα
  rw [heval12] at hgal
  rw [← pointY_eq_inv hα j]
  unfold pointX pointY
  rw [hgal]

/-- **Proposition 1(3)**: every complex root `α` of `f₁₃` produces a cyclic 13-root `pointZ α`. -/
theorem cyclicSystem_pointZ_eq_zero {α : ℂ} (hα : Polynomial.eval α f13Complex = 0)
    (s : Fin 12) : cyclicSystem (pointZ α) s = 0 := by
  have hfα : evalList fPoly α = 0 := by rw [evalList_fPoly_eq_eval_complex]; exact hα
  have hD : (denom : ℂ) ≠ 0 := by norm_num [denom]
  have heq := evalList_eq_zero_of_polyModZero (check_corr_all s) α hfα
  rw [corrSum, evalList_foldl_polyAdd, evalList_nil, zero_add] at heq
  have hsum_eq : (∑ j : Fin 13, evalList (uPoly (j + s.succ)) α * evalList (vPoly j) α) = 0 := by
    have hfin : (List.finRange 13).map (fun j => evalList (polyMul (uPoly (fin13Add j.val (s.val + 1))) (vPoly j)) α) =
                (List.finRange 13).map (fun j => evalList (uPoly (j + s.succ)) α * evalList (vPoly j) α) := by
      congr 1; ext j; rw [evalList_polyMul, fin13Add_eq]
    rw [hfin] at heq
    simpa [Fin.sum_univ_def] using heq
  simp only [cyclicSystem, cyclicF, extendOne_pointZ]
  have hrewrite : (∑ j : Fin 13, pointX α (j + s.succ) / pointX α j) =
      (∑ j : Fin 13, evalList (uPoly (j + s.succ)) α * evalList (vPoly j) α) / ((denom : ℂ) * (denom : ℂ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [div_eq_mul_inv, ← pointY_eq_inv hα j]
    unfold pointX pointY
    ring
  rw [hrewrite, hsum_eq, zero_div]

/-! ### Exact Logarithmic Jacobian Rank 10, Corank 2, Right/Left Nullspaces, and Resultant -/

theorem logJacobian_entry_eq_jPoly {α : ℂ} (hα : Polynomial.eval α f13Complex = 0)
    (s k : Fin 12) :
    logJacobian (pointX α) s k = evalList (jPoly s k) α / (jDenom : ℂ) := by
  have hfα : evalList fPoly α = 0 := by rw [evalList_fPoly_eq_eval_complex]; exact hα
  have hD : (denom : ℂ) ≠ 0 := by norm_num [denom]
  have heq := evalList_eq_of_polyModEq (check_jPoly_match s k) α hfα
  rw [jEntryRaw, evalList_polySub, evalList_polyMul, evalList_polyMul, evalList_polyScale] at heq
  have hkp : (⟨k.val + 1, by omega⟩ : Fin 13) = k.succ := rfl
  have hkval : k.val + 1 = k.succ.val := rfl
  rw [hkp, fin13Sub_eq, hkval, fin13Add_eq] at heq
  unfold logJacobian
  rw [div_eq_mul_inv, div_eq_mul_inv, ← pointY_eq_inv hα (k.succ - s.succ),
    ← pointY_eq_inv hα k.succ]
  unfold pointX pointY
  change evalList (uPoly k.succ) α / (denom : ℂ) * (evalList (vPoly (k.succ - s.succ)) α / (denom : ℂ)) -
    evalList (uPoly (k.succ + s.succ)) α / (denom : ℂ) * (evalList (vPoly k.succ) α / (denom : ℂ)) =
    evalList (jPoly s k) α / (jDenom : ℂ)
  have hjD : (jDenom : ℂ) = (denom : ℂ) := by norm_num [jDenom, denom]
  rw [hjD]
  have hcomb : evalList (uPoly k.succ) α / (denom : ℂ) * (evalList (vPoly (k.succ - s.succ)) α / (denom : ℂ)) -
      evalList (uPoly (k.succ + s.succ)) α / (denom : ℂ) * (evalList (vPoly k.succ) α / (denom : ℂ)) =
      (evalList (uPoly k.succ) α * evalList (vPoly (k.succ - s.succ)) α -
       evalList (uPoly (k.succ + s.succ)) α * evalList (vPoly k.succ) α) / ((denom : ℂ) * (denom : ℂ)) := by
    ring
  rw [hcomb, heq]
  field_simp [hD]

/-- Canonical even right-kernel basis vectors `E⁽¹⁾, E⁽²⁾` from Remark 3. -/
def e1Full (α : ℂ) (j : Fin 13) : ℂ := evalList (e1Poly j) α / (denom : ℂ)
def e2Full (α : ℂ) (j : Fin 13) : ℂ := evalList (e2Poly j) α / (denom : ℂ)
def e1Vec (α : ℂ) (k : Fin 12) : ℂ := e1Full α k.succ
def e2Vec (α : ℂ) (k : Fin 12) : ℂ := e2Full α k.succ

/-- Canonical even left-kernel basis vectors `L⁽¹⁾, L⁽²⁾`. -/
def l1Vec (α : ℂ) (s : Fin 12) : ℂ := evalList (l1Poly s) α / (denom : ℂ)
def l2Vec (α : ℂ) (s : Fin 12) : ℂ := evalList (l2Poly s) α / (denom : ℂ)

theorem e1_e2_normalization (α : ℂ) :
    e1Full α 0 = 0 ∧ e1Full α 1 = 1 ∧ e1Full α 2 = 0 ∧
    e2Full α 0 = 0 ∧ e2Full α 1 = 0 ∧ e2Full α 2 = 1 ∧
    (∀ j : Fin 13, e1Full α (-j) = e1Full α j) ∧
    (∀ j : Fin 13, e2Full α (-j) = e2Full α j) ∧
    e2Full α 3 = -(e1Full α 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold e1Full; simp [e1Poly, evalList, denom]
  · unfold e1Full; simp only [e1Poly, evalList, denom]; norm_num
  · unfold e1Full; simp [e1Poly, evalList, denom]
  · unfold e2Full; simp [e2Poly, evalList, denom]
  · unfold e2Full; simp [e2Poly, evalList, denom]
  · unfold e2Full; simp only [e2Poly, evalList, denom]; norm_num
  · intro j; fin_cases j <;> rfl
  · intro j; fin_cases j <;> rfl
  · unfold e2Full e1Full
    have heq := evalList_eq_of_polyEq check_e2_3_eq_neg_e1_5 α
    rw [evalList_polyNeg] at heq
    rw [heq, neg_div]

theorem e1_e2_in_ker_logJacobian {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) :
    logJacobian (pointX α) *ᵥ e1Vec α = 0 ∧ logJacobian (pointX α) *ᵥ e2Vec α = 0 := by
  have hfα : evalList fPoly α = 0 := by rw [evalList_fPoly_eq_eval_complex]; exact hα
  have haux : ∀ (vPoly : Fin 13 → List Int) (hchk : ∀ s : Fin 12, polyModZero (mulJVec vPoly s) = true),
      logJacobian (pointX α) *ᵥ (fun k : Fin 12 => evalList (vPoly k.succ) α / (denom : ℂ)) = 0 := by
    intro vPoly hchk
    ext s
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hmul : (∑ k : Fin 12, logJacobian (pointX α) s k * (evalList (vPoly k.succ) α / (denom : ℂ))) =
        (∑ k : Fin 12, evalList (jPoly s k) α * evalList (vPoly k.succ) α) / ((jDenom : ℂ) * (denom : ℂ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [logJacobian_entry_eq_jPoly hα s k]; ring
    rw [hmul]
    have h0 := evalList_eq_zero_of_polyModZero (hchk s) α hfα
    rw [mulJVec, evalList_foldl_polyAdd, evalList_nil, zero_add] at h0
    have hfin : (∑ k : Fin 12, evalList (jPoly s k) α * evalList (vPoly k.succ) α) = 0 := by
      have hconv : (∑ k : Fin 12, evalList (jPoly s k) α * evalList (vPoly k.succ) α) =
          ((List.finRange 12).map (fun k => evalList (polyMul (jPoly s k) (vPoly k.succ)) α)).sum := by
        rw [← Fin.sum_univ_def]
        exact Finset.sum_congr rfl (fun k _ => (evalList_polyMul (jPoly s k) (vPoly k.succ) α).symm)
      rw [hconv]; exact h0
    rw [hfin, zero_div]
  exact ⟨haux e1Poly check_e1_ker, haux e2Poly check_e2_ker⟩

theorem l1_l2_in_left_ker_logJacobian {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) :
    l1Vec α ᵥ* logJacobian (pointX α) = 0 ∧ l2Vec α ᵥ* logJacobian (pointX α) = 0 := by
  have hfα : evalList fPoly α = 0 := by rw [evalList_fPoly_eq_eval_complex]; exact hα
  have haux : ∀ (lPoly : Fin 12 → List Int) (hchk : ∀ k : Fin 12, polyModZero (mulVecJ lPoly k) = true),
      (fun s : Fin 12 => evalList (lPoly s) α / (denom : ℂ)) ᵥ* logJacobian (pointX α) = 0 := by
    intro lPoly hchk
    ext k
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    have hmul : (∑ s : Fin 12, (evalList (lPoly s) α / (denom : ℂ)) * logJacobian (pointX α) s k) =
        (∑ s : Fin 12, evalList (lPoly s) α * evalList (jPoly s k) α) / ((denom : ℂ) * (jDenom : ℂ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [logJacobian_entry_eq_jPoly hα s k]; ring
    rw [hmul]
    have h0 := evalList_eq_zero_of_polyModZero (hchk k) α hfα
    rw [mulVecJ, evalList_foldl_polyAdd, evalList_nil, zero_add] at h0
    have hfin : (∑ s : Fin 12, evalList (lPoly s) α * evalList (jPoly s k) α) = 0 := by
      have hconv : (∑ s : Fin 12, evalList (lPoly s) α * evalList (jPoly s k) α) =
          ((List.finRange 12).map (fun s => evalList (polyMul (lPoly s) (jPoly s k)) α)).sum := by
        rw [← Fin.sum_univ_def]
        exact Finset.sum_congr rfl (fun s _ => (evalList_polyMul (lPoly s) (jPoly s k) α).symm)
      rw [hconv]; exact h0
    rw [hfin, zero_div]
  exact ⟨haux l1Poly check_l1_ker, haux l2Poly check_l2_ker⟩

theorem linearIndependent_e1_e2 (α : ℂ) :
    LinearIndependent ℂ ![e1Vec α, e2Vec α] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hn := e1_e2_normalization α
  have h0 : g 0 = 0 := by
    have := congrFun hg 0
    simpa [Fin.sum_univ_two, e1Vec, e2Vec, hn.2.1, hn.2.2.2.2.1] using this
  have h1 : g 1 = 0 := by
    have := congrFun hg 1
    simpa [Fin.sum_univ_two, e1Vec, e2Vec, hn.2.2.1, hn.2.2.2.2.2.1] using this
  intro i; fin_cases i
  · exact h0
  · exact h1

theorem linearIndependent_l1_l2 (α : ℂ) :
    LinearIndependent ℂ ![l1Vec α, l2Vec α] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hl10 : l1Vec α 0 = 1 := by unfold l1Vec; simp only [l1Poly, evalList, denom]; norm_num
  have hl11 : l1Vec α 1 = 0 := by unfold l1Vec; simp [l1Poly, evalList, denom]
  have hl20 : l2Vec α 0 = 0 := by unfold l2Vec; simp [l2Poly, evalList, denom]
  have hl21 : l2Vec α 1 = 1 := by unfold l2Vec; simp only [l2Poly, evalList, denom]; norm_num
  have h0 : g 0 = 0 := by
    have := congrFun hg 0; simpa [Fin.sum_univ_two, hl10, hl20] using this
  have h1 : g 1 = 0 := by
    have := congrFun hg 1; simpa [Fin.sum_univ_two, hl11, hl21] using this
  intro i; fin_cases i
  · exact h0
  · exact h1

/-- Explicit 10×10 inverse matrix `M(α)` for the submatrix `J[0..9, 2..11]` of `logJacobian`. -/
def invSubMat (α : ℂ) : Matrix (Fin 10) (Fin 10) ℂ :=
  fun r c => evalList (invSubPoly r c) α / (invSubDenom : ℂ)

def jSubMat (α : ℂ) : Matrix (Fin 10) (Fin 10) ℂ :=
  fun r c => logJacobian (pointX α) ⟨r.val, by omega⟩ ⟨c.val + 2, by omega⟩

theorem invSubMat_mul_jSubMat {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) :
    invSubMat α * jSubMat α = 1 := by
  have hfα : evalList fPoly α = 0 := by rw [evalList_fPoly_eq_eval_complex]; exact hα
  have hMD : (invSubDenom : ℂ) * (jDenom : ℂ) ≠ 0 := by norm_num [invSubDenom, jDenom]
  ext r c
  simp only [Matrix.mul_apply, invSubMat, jSubMat, Matrix.one_apply]
  have hsum : (∑ m : Fin 10, evalList (invSubPoly r m) α / (invSubDenom : ℂ) *
      logJacobian (pointX α) ⟨m.val, by omega⟩ ⟨c.val + 2, by omega⟩) =
      (∑ m : Fin 10, evalList (invSubPoly r m) α *
        evalList (jPoly ⟨m.val, by omega⟩ ⟨c.val + 2, by omega⟩) α) /
        ((invSubDenom : ℂ) * (jDenom : ℂ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [logJacobian_entry_eq_jPoly hα ⟨m.val, by omega⟩ ⟨c.val + 2, by omega⟩]
    ring
  rw [hsum]
  have heq := evalList_eq_of_polyModEq (check_invSub_all r c) α hfα
  rw [invSubMulJSubEntry, evalList_foldl_polyAdd, evalList_nil, zero_add] at heq
  have hmap : ((List.finRange 10).map (fun m =>
      evalList (polyMul (invSubPoly r m) (jPoly ⟨m.val, by omega⟩ ⟨c.val + 2, by omega⟩)) α)).sum =
      ∑ m : Fin 10, evalList (invSubPoly r m) α *
        evalList (jPoly ⟨m.val, by omega⟩ ⟨c.val + 2, by omega⟩) α := by
    rw [← Fin.sum_univ_def]
    congr 1; ext m; rw [evalList_polyMul]
  rw [hmap] at heq
  rw [heq]
  by_cases hrc : r = c
  · subst hrc
    simp only [beq_self_eq_true, ↓reduceIte, evalList_cons, evalList_nil, mul_zero, add_zero,
      Int.cast_mul]
    exact div_self hMD
  · have hbeq : (r == c) = false := beq_false_of_ne hrc
    simp [hrc, hbeq]

private theorem matrix_rank_eq_finrank_range {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Matrix.rank A = Module.finrank ℂ (LinearMap.range A.mulVecLin) := by
  rw [Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun ℂ (Fin m)) (Pi.basisFun ℂ (Fin n))]
  congr 1

/-- **Theorem 2(1): Exact Rank 10 and Corank 2 of the 12×12 Logarithmic Jacobian, Complex
    Jacobian, and Mathlib Fréchet Derivative, with Canonical Kernel Basis `{E⁽¹⁾, E⁽²⁾}`**. -/
theorem exact_rank10_corank2 {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) :
    Matrix.rank (logJacobian (pointX α)) = 10 ∧
    Module.finrank ℂ (LinearMap.ker (logJacobian (pointX α)).mulVecLin) = 2 ∧
    LinearMap.ker (logJacobian (pointX α)).mulVecLin = Submodule.span ℂ {e1Vec α, e2Vec α} ∧
    Matrix.rank (cyclicJacobian (pointZ α)) = 10 ∧
    Module.finrank ℂ (LinearMap.ker (fderiv ℂ (cyclicSystem (m := 12)) (pointZ α)).toLinearMap) = 2 := by
  set J := logJacobian (pointX α)
  -- Step 1: finrank (ker J) ≥ 2 from linear independence of {e1Vec α, e2Vec α}
  have hsub_ker : Submodule.span ℂ ({e1Vec α, e2Vec α} : Set (Fin 12 → ℂ)) ≤ LinearMap.ker J.mulVecLin := by
    rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · exact (e1_e2_in_ker_logJacobian hα).1
    · exact (e1_e2_in_ker_logJacobian hα).2
  have hspan_dim : Module.finrank ℂ (Submodule.span ℂ ({e1Vec α, e2Vec α} : Set (Fin 12 → ℂ))) = 2 := by
    have hrange : Set.range ![e1Vec α, e2Vec α] = {e1Vec α, e2Vec α} := by
      ext v; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [← hrange, finrank_span_eq_card (linearIndependent_e1_e2 α), Fintype.card_fin]
  have hker_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.ker J.mulVecLin) := by
    rw [← hspan_dim]
    exact Submodule.finrank_mono hsub_ker
  -- Step 2: rank J ≥ 10 from invertibility of the 10×10 submatrix J_sub
  have hrk_ge10 : 10 ≤ Module.finrank ℂ (LinearMap.range J.mulVecLin) := by
    let ι : (Fin 10 → ℂ) →ₗ[ℂ] (Fin 12 → ℂ) :=
      { toFun := fun v k => if h : 2 ≤ k.val then v ⟨k.val - 2, by omega⟩ else 0
        map_add' := fun u v => by ext k; by_cases h : 2 ≤ k.val <;> simp [h]
        map_smul' := fun r v => by ext k; by_cases h : 2 ≤ k.val <;> simp [h] }
    let π : (Fin 12 → ℂ) →ₗ[ℂ] (Fin 10 → ℂ) :=
      { toFun := fun w r => w ⟨r.val, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcomp : π.comp (J.mulVecLin.comp ι) = (jSubMat α).mulVecLin := by
      apply LinearMap.ext; intro v; ext r
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
      simp only [Matrix.mulVec, dotProduct, π, ι, LinearMap.coe_mk, AddHom.coe_mk, jSubMat]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, show ¬ (2 ≤ 0) by decide, show ¬ (2 ≤ 1) by decide,
        ↓reduceDIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have hge : 2 ≤ m.val + 2 := by omega
      simp only [hge, ↓reduceDIte]
      rfl
    have hsurj_sub : Function.Surjective (jSubMat α).mulVecLin := by
      intro w
      refine ⟨(invSubMat α) *ᵥ w, ?_⟩
      change (jSubMat α) *ᵥ ((invSubMat α) *ᵥ w) = w
      have hdet : IsUnit (jSubMat α).det := by
        have hdet_mul := congrArg Matrix.det (invSubMat_mul_jSubMat hα)
        rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
        exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at hdet_mul; exact zero_ne_one hdet_mul)
      have hinv_eq : invSubMat α = (jSubMat α)⁻¹ := by
        calc invSubMat α = invSubMat α * (jSubMat α * (jSubMat α)⁻¹) := by
                rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
          _ = (invSubMat α * jSubMat α) * (jSubMat α)⁻¹ := by rw [Matrix.mul_assoc]
          _ = (jSubMat α)⁻¹ := by rw [invSubMat_mul_jSubMat hα, Matrix.one_mul]
      have hright : jSubMat α * invSubMat α = 1 := by
        rw [hinv_eq]; exact Matrix.mul_nonsing_inv _ hdet
      rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]
    have hsurj : Function.Surjective (π.comp (J.mulVecLin.comp ι)) := by
      rw [hcomp]; exact hsurj_sub
    have hle1 : 10 ≤ Module.finrank ℂ (LinearMap.range (π.comp (J.mulVecLin.comp ι))) := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]; simp
    have hle2 : Module.finrank ℂ (LinearMap.range (π.comp (J.mulVecLin.comp ι))) ≤
        Module.finrank ℂ (LinearMap.range J.mulVecLin) := by
      have h1 : Module.finrank ℂ (LinearMap.range (π.comp (J.mulVecLin.comp ι))) ≤
          Module.finrank ℂ (LinearMap.range (J.mulVecLin.comp ι)) := by
        rw [LinearMap.range_comp]
        exact Submodule.finrank_map_le π _
      have h2 : Module.finrank ℂ (LinearMap.range (J.mulVecLin.comp ι)) ≤
          Module.finrank ℂ (LinearMap.range J.mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_comp_le_range ι J.mulVecLin)
      exact le_trans h1 h2
    exact le_trans hle1 hle2
  -- Step 3: Rank-nullity squeeze: rank J + finrank (ker J) = 12 => rank = 10, corank = 2!
  have hrn := LinearMap.finrank_range_add_finrank_ker J.mulVecLin
  have h12 : Module.finrank ℂ (Fin 12 → ℂ) = 12 := by simp
  rw [h12] at hrn
  have hrk_range : Module.finrank ℂ (LinearMap.range J.mulVecLin) = 10 := by omega
  have hrk : Matrix.rank J = 10 := by rw [matrix_rank_eq_finrank_range]; exact hrk_range
  have hker : Module.finrank ℂ (LinearMap.ker J.mulVecLin) = 2 := by omega
  have hker_eq : LinearMap.ker J.mulVecLin = Submodule.span ℂ {e1Vec α, e2Vec α} :=
    (Submodule.eq_of_le_of_finrank_eq hsub_ker (by rw [hspan_dim, hker])).symm
  -- Step 4: Transfer to cyclicJacobian and fderiv ℂ cyclicSystem via invertible diagonal scaling!
  have hz_ne : ∀ k : Fin 12, pointZ α k ≠ 0 := fun k => pointX_ne_zero hα k.succ
  have hJ_eq : J = cyclicJacobian (pointZ α) * Matrix.diagonal (pointZ α) := by
    have := logJacobian_eq_cyclicJacobian_mul_diagonal (pointZ α) hz_ne
    rwa [extendOne_pointZ] at this
  let dEquiv : (Fin 12 → ℂ) ≃ₗ[ℂ] (Fin 12 → ℂ) :=
    { toFun := fun v k => pointZ α k * v k
      invFun := fun v k => (pointZ α k)⁻¹ * v k
      map_add' := fun u v => by ext k; simp [mul_add]
      map_smul' := fun r v => by ext k; simp; ring
      left_inv := fun v => by ext k; simp [inv_mul_cancel_left₀ (hz_ne k)]
      right_inv := fun v => by ext k; simp [mul_inv_cancel_left₀ (hz_ne k)] }
  have hmul_lin : J.mulVecLin = (cyclicJacobian (pointZ α)).mulVecLin.comp dEquiv.toLinearMap := by
    apply LinearMap.ext; intro v; ext s
    rw [hJ_eq]
    simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal, dEquiv]
  have hrk_cyc_range : Module.finrank ℂ (LinearMap.range (cyclicJacobian (pointZ α)).mulVecLin) = 10 := by
    have hr : LinearMap.range J.mulVecLin = LinearMap.range (cyclicJacobian (pointZ α)).mulVecLin := by
      rw [hmul_lin, LinearMap.range_comp_of_range_eq_top _ dEquiv.range]
    rw [← hr]; exact hrk_range
  have hrk_cyc : Matrix.rank (cyclicJacobian (pointZ α)) = 10 := by
    rw [matrix_rank_eq_finrank_range]; exact hrk_cyc_range
  have hker_cyc : Module.finrank ℂ (LinearMap.ker (cyclicJacobian (pointZ α)).mulVecLin) = 2 := by
    have hrn' := LinearMap.finrank_range_add_finrank_ker (cyclicJacobian (pointZ α)).mulVecLin
    rw [h12, hrk_cyc_range] at hrn'
    omega
  have hker_fderiv : Module.finrank ℂ (LinearMap.ker (fderiv ℂ (cyclicSystem (m := 12)) (pointZ α)).toLinearMap) = 2 := by
    have hfderiv : fderiv ℂ (cyclicSystem (m := 12)) (pointZ α) = cyclicJacobianCLM (pointZ α) :=
      (hasFDerivAt_cyclicSystem (pointZ α) hz_ne).fderiv
    rw [hfderiv]
    have hker_eq' : LinearMap.ker (cyclicJacobianCLM (pointZ α)).toLinearMap =
        LinearMap.ker (cyclicJacobian (pointZ α)).mulVecLin := by
      ext v
      simp [LinearMap.mem_ker, cyclicJacobianCLM_apply]
    rw [hker_eq']; exact hker_cyc
  exact ⟨hrk, hker, hker_eq, hrk_cyc, hker_fderiv⟩

/-- Exact 3×3 reduced logarithmic Jacobian matrix of `(C₁, C₂, C₄)` at `(t, b, c)(α)`. -/
def reducedJacobian3 (α : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun r c => evalList (j3EntryPoly r c) α / ((denom : ℂ) * (denom : ℂ))

/-- **Theorem 2(1) Supplement**: the 3×3 reduced logarithmic Jacobian has exact rank 2 and corank 1. -/
theorem reduced_jacobian3_rank2_corank1 {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) :
    Matrix.rank (reducedJacobian3 α) = 2 ∧
    Module.finrank ℂ (LinearMap.ker (reducedJacobian3 α).mulVecLin) = 1 := by
  have hfα : evalList fPoly α = 0 := by rw [evalList_fPoly_eq_eval_complex]; exact hα
  have hD : (denom : ℂ) ≠ 0 := by norm_num [denom]
  have hJD : (j3InvDenom : ℂ) * (denom : ℂ) * (denom : ℂ) ≠ 0 := by norm_num [j3InvDenom, denom]
  -- Nonzero kernel vector e3
  let v3 : Fin 3 → ℂ := fun c => evalList (e3Poly c) α / (e3Denom : ℂ)
  have hv3_ne : v3 ≠ 0 := by
    intro h0
    have h2 := congrFun h0 2
    have hval : v3 2 = 1 := by
      simp only [v3, e3Poly, e3Denom, evalList]; norm_num
    rw [hval] at h2; exact one_ne_zero h2
  have hv3_ker : reducedJacobian3 α *ᵥ v3 = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, reducedJacobian3, v3]
    have hsum : (∑ c : Fin 3, evalList (j3EntryPoly r c) α / ((denom : ℂ) * (denom : ℂ)) *
        (evalList (e3Poly c) α / (e3Denom : ℂ))) =
        (∑ c : Fin 3, evalList (j3EntryPoly r c) α * evalList (e3Poly c) α) /
          ((denom : ℂ) * (denom : ℂ) * (e3Denom : ℂ)) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun c _ => by ring)
    rw [hsum]
    have h0 := evalList_eq_zero_of_polyModZero (check_j3_ker r) α hfα
    rw [evalList_foldl_polyAdd, evalList_nil, zero_add] at h0
    have hmap : ((List.finRange 3).map (fun c => evalList (polyMul (j3EntryPoly r c) (e3Poly c)) α)).sum =
        ∑ c : Fin 3, evalList (j3EntryPoly r c) α * evalList (e3Poly c) α := by
      rw [← Fin.sum_univ_def]; congr 1; ext c; rw [evalList_polyMul]
    rw [hmap] at h0; rw [h0, zero_div]
  have hker_ge1 : 1 ≤ Module.finrank ℂ (LinearMap.ker (reducedJacobian3 α).mulVecLin) := by
    have hne_bot : LinearMap.ker (reducedJacobian3 α).mulVecLin ≠ ⊥ := by
      intro hbot
      have hmem : v3 ∈ LinearMap.ker (reducedJacobian3 α).mulVecLin := hv3_ker
      rw [hbot, Submodule.mem_bot] at hmem
      exact hv3_ne hmem
    exact Nat.pos_of_ne_zero (fun h0 => hne_bot (Submodule.finrank_eq_zero.mp h0))
  -- 2×2 top-left submatrix invertible via j3InvPoly
  let M2 : Matrix (Fin 2) (Fin 2) ℂ := fun r c => evalList (j3InvPoly r c) α / (j3InvDenom : ℂ)
  let J2 : Matrix (Fin 2) (Fin 2) ℂ := fun r c => reducedJacobian3 α r.castSucc c.castSucc
  have hM2J2 : M2 * J2 = 1 := by
    ext r c
    rw [Matrix.mul_apply]
    simp only [M2, J2, reducedJacobian3, Matrix.one_apply]
    have hsum : (∑ m : Fin 2, evalList (j3InvPoly r m) α / (j3InvDenom : ℂ) *
        (evalList (j3EntryPoly m.castSucc c.castSucc) α / ((denom : ℂ) * (denom : ℂ)))) =
        (∑ m : Fin 2, evalList (j3InvPoly r m) α * evalList (j3EntryPoly m.castSucc c.castSucc) α) /
          ((j3InvDenom : ℂ) * (denom : ℂ) * (denom : ℂ)) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun m _ => by ring)
    rw [hsum]
    have heq := evalList_eq_of_polyModEq (check_j3_sub_inv r c) α hfα
    rw [evalList_foldl_polyAdd, evalList_nil, zero_add] at heq
    have hmap : ((List.finRange 2).map (fun m =>
        evalList (polyMul (j3InvPoly r m) (j3EntryPoly m.castSucc c.castSucc)) α)).sum =
        ∑ m : Fin 2, evalList (j3InvPoly r m) α * evalList (j3EntryPoly m.castSucc c.castSucc) α := by
      rw [← Fin.sum_univ_def]; congr 1; ext m; rw [evalList_polyMul]
    rw [hmap] at heq; rw [heq]
    by_cases hrc : r = c
    · subst hrc
      simp only [beq_self_eq_true, ↓reduceIte, evalList_cons, evalList_nil, mul_zero, add_zero,
        Int.cast_mul]
      exact div_self hJD
    · have hbeq : (r == c) = false := beq_false_of_ne hrc
      simp [hrc, hbeq]
  have hrk_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.range (reducedJacobian3 α).mulVecLin) := by
    let ι : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun v k => if h : k.val < 2 then v ⟨k.val, h⟩ else 0
        map_add' := fun u v => by ext k; fin_cases k <;> simp
        map_smul' := fun r v => by ext k; fin_cases k <;> simp }
    let π : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun w r => w r.castSucc
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcomp : π.comp ((reducedJacobian3 α).mulVecLin.comp ι) = J2.mulVecLin := by
      apply LinearMap.ext; intro v; ext r
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
      simp only [Matrix.mulVec, dotProduct, π, ι, LinearMap.coe_mk, AddHom.coe_mk, J2,
        Fin.sum_univ_three, Fin.sum_univ_two]
      simp
    have hsurj : Function.Surjective (π.comp ((reducedJacobian3 α).mulVecLin.comp ι)) := by
      rw [hcomp]
      intro w
      refine ⟨M2 *ᵥ w, ?_⟩
      change J2 *ᵥ (M2 *ᵥ w) = w
      have hdet : IsUnit J2.det := by
        have hdet_mul := congrArg Matrix.det hM2J2
        rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
        exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at hdet_mul; exact zero_ne_one hdet_mul)
      have hM2inv : M2 = J2⁻¹ := by
        calc M2 = M2 * (J2 * J2⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
          _ = (M2 * J2) * J2⁻¹ := by rw [Matrix.mul_assoc]
          _ = J2⁻¹ := by rw [hM2J2, Matrix.one_mul]
      have hright : J2 * M2 = 1 := by rw [hM2inv]; exact Matrix.mul_nonsing_inv _ hdet
      rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]
    have h1 : 2 ≤ Module.finrank ℂ (LinearMap.range (π.comp ((reducedJacobian3 α).mulVecLin.comp ι))) := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]; simp
    have h2 : Module.finrank ℂ (LinearMap.range (π.comp ((reducedJacobian3 α).mulVecLin.comp ι))) ≤
        Module.finrank ℂ (LinearMap.range (reducedJacobian3 α).mulVecLin) := by
      have ha : Module.finrank ℂ (LinearMap.range (π.comp ((reducedJacobian3 α).mulVecLin.comp ι))) ≤
          Module.finrank ℂ (LinearMap.range ((reducedJacobian3 α).mulVecLin.comp ι)) := by
        rw [LinearMap.range_comp]; exact Submodule.finrank_map_le π _
      have hb : Module.finrank ℂ (LinearMap.range ((reducedJacobian3 α).mulVecLin.comp ι)) ≤
          Module.finrank ℂ (LinearMap.range (reducedJacobian3 α).mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_comp_le_range ι (reducedJacobian3 α).mulVecLin)
      exact le_trans ha hb
    exact le_trans h1 h2
  have hrn := LinearMap.finrank_range_add_finrank_ker (reducedJacobian3 α).mulVecLin
  have h3 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
  rw [h3] at hrn
  rw [matrix_rank_eq_finrank_range]
  exact ⟨by omega, by omega⟩

/-! ### Lyapunov–Schmidt Quadratic Forms `Q₁, Q₂`, Nonzero Resultant, and Multiplicity 4 -/

/-- Exact Lyapunov–Schmidt quadratic form coefficients `(a_m, b_m, c_m)` defined directly
    from the second-order Taylor expansion Eq. (12) of Paper 1. -/
def lsQuadAA (m : Fin 2) (α : ℂ) : ℂ :=
  let L := if m = 0 then l1Vec α else l2Vec α
  ∑ s : Fin 12, L s * ∑ j : Fin 13,
    (pointX α (j + s.succ) / pointX α j) * (e1Full α (j + s.succ) - e1Full α j) ^ 2

def lsQuadAB (m : Fin 2) (α : ℂ) : ℂ :=
  let L := if m = 0 then l1Vec α else l2Vec α
  ∑ s : Fin 12, L s * ∑ j : Fin 13,
    (pointX α (j + s.succ) / pointX α j) *
      (2 * (e1Full α (j + s.succ) - e1Full α j) * (e2Full α (j + s.succ) - e2Full α j))

def lsQuadBB (m : Fin 2) (α : ℂ) : ℂ :=
  let L := if m = 0 then l1Vec α else l2Vec α
  ∑ s : Fin 12, L s * ∑ j : Fin 13,
    (pointX α (j + s.succ) / pointX α j) * (e2Full α (j + s.succ) - e2Full α j) ^ 2

theorem lsQuad_eq_qCoeffPoly {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) (m : Fin 2) :
    lsQuadAA m α = evalList (qCoeffPoly m 0) α / (qDenom : ℂ) ∧
    lsQuadAB m α = evalList (qCoeffPoly m 1) α / (qDenom : ℂ) ∧
    lsQuadBB m α = evalList (qCoeffPoly m 2) α / (qDenom : ℂ) := by
  have hfα : evalList fPoly α = 0 := by rw [evalList_fPoly_eq_eval_complex]; exact hα
  have hD : (denom : ℂ) ≠ 0 := by norm_num [denom]
  have hqD : (qDenom : ℂ) ≠ 0 := by norm_num [qDenom]
  have hsD : (sQuadDenom : ℂ) = (denom : ℂ) := by norm_num [sQuadDenom, denom]
  -- First match the 3 inner sums S_s^{(idx)} with sQuadPoly idx s / sQuadDenom
  have hinner : ∀ (idx : Fin 3) (s : Fin 12),
      (∑ j : Fin 13, (pointX α (j + s.succ) / pointX α j) *
        match idx.val with
        | 0 => (e1Full α (j + s.succ) - e1Full α j) ^ 2
        | 1 => 2 * (e1Full α (j + s.succ) - e1Full α j) * (e2Full α (j + s.succ) - e2Full α j)
        | _ => (e2Full α (j + s.succ) - e2Full α j) ^ 2) =
      evalList (sQuadPoly idx s) α / (sQuadDenom : ℂ) := by
    intro idx s
    have hchk := evalList_eq_of_polyModEq (check_sQuad_all idx s) α hfα
    rw [sQuadSumRaw, evalList_foldl_polyAdd, evalList_nil, zero_add, evalList_polyScale] at hchk
    have hsum_raw :
        (∑ j : Fin 13, (pointX α (j + s.succ) / pointX α j) *
          match idx.val with
          | 0 => (e1Full α (j + s.succ) - e1Full α j) ^ 2
          | 1 => 2 * (e1Full α (j + s.succ) - e1Full α j) * (e2Full α (j + s.succ) - e2Full α j)
          | _ => (e2Full α (j + s.succ) - e2Full α j) ^ 2) =
        ((List.finRange 13).map (fun j =>
          let js := fin13Add j.val (s.val + 1)
          let ratio := polyMulMod (uPoly js) (vPoly j)
          let d1 := polySub (e1Poly js) (e1Poly j)
          let d2 := polySub (e2Poly js) (e2Poly j)
          let qterm := match idx.val with
            | 0 => polyMulMod d1 d1
            | 1 => polyScale 2 (polyMulMod d1 d2)
            | _ => polyMulMod d2 d2
          evalList (polyMul ratio qterm) α)).sum / ((denom : ℂ) ^ 4) := by
      rw [← Fin.sum_univ_def, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [div_eq_mul_inv, ← pointY_eq_inv hα j]
      fin_cases idx
      · change (pointX α (j + s.succ) * pointY α j) * (e1Full α (j + s.succ) - e1Full α j) ^ 2 =
          evalList (polyMul (polyMulMod (uPoly (fin13Add j.val (s.val + 1))) (vPoly j))
            (polyMulMod (polySub (e1Poly (fin13Add j.val (s.val + 1))) (e1Poly j))
                        (polySub (e1Poly (fin13Add j.val (s.val + 1))) (e1Poly j)))) α / ((denom : ℂ) ^ 4)
        rw [evalList_polyMul, evalList_polyMulMod _ _ α hfα, evalList_polyMulMod _ _ α hfα, fin13Add_eq]
        simp only [evalList_polySub, pointX, pointY, e1Full, e2Full]; ring
      · change (pointX α (j + s.succ) * pointY α j) *
            (2 * (e1Full α (j + s.succ) - e1Full α j) * (e2Full α (j + s.succ) - e2Full α j)) =
          evalList (polyMul (polyMulMod (uPoly (fin13Add j.val (s.val + 1))) (vPoly j))
            (polyScale 2 (polyMulMod (polySub (e1Poly (fin13Add j.val (s.val + 1))) (e1Poly j))
                                     (polySub (e2Poly (fin13Add j.val (s.val + 1))) (e2Poly j))))) α / ((denom : ℂ) ^ 4)
        rw [evalList_polyMul, evalList_polyMulMod _ _ α hfα, evalList_polyScale,
            evalList_polyMulMod _ _ α hfα, fin13Add_eq]
        simp only [evalList_polySub, pointX, pointY, e1Full, e2Full, Int.cast_ofNat]; ring
      · change (pointX α (j + s.succ) * pointY α j) * (e2Full α (j + s.succ) - e2Full α j) ^ 2 =
          evalList (polyMul (polyMulMod (uPoly (fin13Add j.val (s.val + 1))) (vPoly j))
            (polyMulMod (polySub (e2Poly (fin13Add j.val (s.val + 1))) (e2Poly j))
                        (polySub (e2Poly (fin13Add j.val (s.val + 1))) (e2Poly j)))) α / ((denom : ℂ) ^ 4)
        rw [evalList_polyMul, evalList_polyMulMod _ _ α hfα, evalList_polyMulMod _ _ α hfα, fin13Add_eq]
        simp only [evalList_polySub, pointX, pointY, e1Full, e2Full]; ring
    rw [hsum_raw]
    fin_cases idx <;>
    · calc _ = (((denom ^ 3 : ℤ) : ℂ) * evalList (sQuadPoly _ s) α) / ((denom : ℂ) ^ 4) :=
            congrArg (· / ((denom : ℂ) ^ 4)) hchk
        _ = evalList (sQuadPoly _ s) α / (sQuadDenom : ℂ) := by
            rw [hsD]; simp only [Int.cast_pow]; field_simp [hD]
  -- Now contract with L^{(m)} using check_q_all
  have hcontract : ∀ idx : Fin 3,
      (∑ s : Fin 12, (if m = 0 then l1Vec α else l2Vec α) s *
        (evalList (sQuadPoly idx s) α / (sQuadDenom : ℂ))) =
      evalList (qCoeffPoly m idx) α / (qDenom : ℂ) := by
    intro idx
    have hchk := evalList_eq_of_polyModEq (check_q_all m idx) α hfα
    rw [evalList_polyScale, evalList_polyScale, qContractSum, evalList_foldl_polyAdd,
      evalList_nil, zero_add] at hchk
    have hl_eq : ∀ s : Fin 12,
        (if m = 0 then l1Vec α else l2Vec α) s =
        evalList ((if m.val == 0 then l1Poly else l2Poly) s) α / (denom : ℂ) := by
      intro s; fin_cases m <;> rfl
    have hsum : (∑ s : Fin 12, (if m = 0 then l1Vec α else l2Vec α) s *
        (evalList (sQuadPoly idx s) α / (sQuadDenom : ℂ))) =
        ((List.finRange 12).map (fun s =>
          evalList (polyMul ((if m.val == 0 then l1Poly else l2Poly) s) (sQuadPoly idx s)) α)).sum /
          ((denom : ℂ) * (sQuadDenom : ℂ)) := by
      rw [← Fin.sum_univ_def, Finset.sum_div]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [hl_eq s, evalList_polyMul]
      ring
    rw [hsum]
    have hsD_ne : (sQuadDenom : ℂ) ≠ 0 := by rw [hsD]; exact hD
    have hmul : (qDenom : ℂ) * ((List.finRange 12).map (fun s =>
        evalList (polyMul ((if m.val == 0 then l1Poly else l2Poly) s) (sQuadPoly idx s)) α)).sum =
        ((denom : ℂ) * (sQuadDenom : ℂ)) * evalList (qCoeffPoly m idx) α := by
      simpa [Int.cast_mul] using hchk
    field_simp [hD, hsD_ne, hqD]
    linear_combination hmul
  refine ⟨?_, ?_, ?_⟩
  · unfold lsQuadAA
    have h0 : ∀ s : Fin 12,
        (∑ j : Fin 13, (pointX α (j + s.succ) / pointX α j) * (e1Full α (j + s.succ) - e1Full α j) ^ 2) =
        evalList (sQuadPoly 0 s) α / (sQuadDenom : ℂ) := fun s => hinner 0 s
    simp_rw [h0]
    exact hcontract 0
  · unfold lsQuadAB
    have h1 : ∀ s : Fin 12,
        (∑ j : Fin 13, (pointX α (j + s.succ) / pointX α j) *
          (2 * (e1Full α (j + s.succ) - e1Full α j) * (e2Full α (j + s.succ) - e2Full α j))) =
        evalList (sQuadPoly 1 s) α / (sQuadDenom : ℂ) := fun s => hinner 1 s
    simp_rw [h1]
    exact hcontract 1
  · unfold lsQuadBB
    have h2 : ∀ s : Fin 12,
        (∑ j : Fin 13, (pointX α (j + s.succ) / pointX α j) * (e2Full α (j + s.succ) - e2Full α j) ^ 2) =
        evalList (sQuadPoly 2 s) α / (sQuadDenom : ℂ) := fun s => hinner 2 s
    simp_rw [h2]
    exact hcontract 2

/-- **Theorem 2(2a): Non-Vanishing Lyapunov–Schmidt Resultant** for EVERY root `α` of `f₁₃`. -/
theorem lyapunov_schmidt_resultant_ne_zero {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) :
    quadResultant (lsQuadAA 0 α) (lsQuadAB 0 α) (lsQuadBB 0 α)
      (lsQuadAA 1 α) (lsQuadAB 1 α) (lsQuadBB 1 α) ≠ 0 := by
  have hfα : evalList fPoly α = 0 := by rw [evalList_fPoly_eq_eval_complex]; exact hα
  have hqD : (qDenom : ℂ) ≠ 0 := by norm_num [qDenom]
  have hrD : (resDenom : ℂ) ≠ 0 := by norm_num [resDenom]
  rcases lsQuad_eq_qCoeffPoly hα 0 with ⟨ha1, hb1, hc1⟩
  rcases lsQuad_eq_qCoeffPoly hα 1 with ⟨ha2, hb2, hc2⟩
  rw [ha1, hb1, hc1, ha2, hb2, hc2]
  have hres_eq :
      quadResultant
        (evalList (qCoeffPoly 0 0) α / (qDenom : ℂ))
        (evalList (qCoeffPoly 0 1) α / (qDenom : ℂ))
        (evalList (qCoeffPoly 0 2) α / (qDenom : ℂ))
        (evalList (qCoeffPoly 1 0) α / (qDenom : ℂ))
        (evalList (qCoeffPoly 1 1) α / (qDenom : ℂ))
        (evalList (qCoeffPoly 1 2) α / (qDenom : ℂ)) =
      evalList resPoly α / (resDenom : ℂ) := by
    have hmatch := evalList_eq_of_polyModEq check_res_match α hfα
    rw [evalList_polyScale, evalList_polyScale] at hmatch
    have hrfq : evalList resFromQ α =
        quadResultant
          (evalList (qCoeffPoly 0 0) α) (evalList (qCoeffPoly 0 1) α) (evalList (qCoeffPoly 0 2) α)
          (evalList (qCoeffPoly 1 0) α) (evalList (qCoeffPoly 1 1) α) (evalList (qCoeffPoly 1 2) α) := by
      simp only [resFromQ, evalList_polySub, evalList_polyMul, evalList_polyRed _ α hfα, quadResultant]
      ring
    rw [hrfq] at hmatch
    unfold quadResultant at hmatch ⊢
    field_simp [hqD, hrD]
    have hmatch' : (resDenom : ℂ) *
        ((evalList (qCoeffPoly 0 0) α * evalList (qCoeffPoly 1 2) α -
          evalList (qCoeffPoly 1 0) α * evalList (qCoeffPoly 0 2) α) ^ 2 -
        (evalList (qCoeffPoly 0 0) α * evalList (qCoeffPoly 1 1) α -
          evalList (qCoeffPoly 1 0) α * evalList (qCoeffPoly 0 1) α) *
        (evalList (qCoeffPoly 0 1) α * evalList (qCoeffPoly 1 2) α -
          evalList (qCoeffPoly 1 1) α * evalList (qCoeffPoly 0 2) α)) =
        (qDenom : ℂ) ^ 4 * evalList resPoly α := by
      simpa [Int.cast_pow] using hmatch
    linear_combination hmatch'
  rw [hres_eq]
  intro h0
  have hres0 : evalList resPoly α = 0 := (div_eq_zero_iff.mp h0).resolve_right hrD
  have hinv := evalList_eq_of_polyModEq check_res_inv α hfα
  rw [evalList_polyMul, hres0, zero_mul] at hinv
  simp only [evalList_cons, evalList_nil, mul_zero, add_zero] at hinv
  have hconst_ne : (resConst : ℂ) ≠ 0 := by norm_num [resConst]
  exact hconst_ne hinv.symm

/-- **Theorem 2(2b): Exact Local Intersection Multiplicity 4** for EVERY complex root `α` of `f₁₃`:
    both the homogeneous quadratic quotient `ℂ[u, v]/(Q₁, Q₂)` AND every formal power series
    Lyapunov–Schmidt quotient `ℂ[[u, v]]/(F₁, F₂)` with `F_m = (1/2) Q_m + O(3)` have exact
    complex vector-space dimension 4! -/
theorem exact_local_multiplicity_four {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) :
    Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸
      Ideal.span ({quadMvPoly (lsQuadAA 0 α) (lsQuadAB 0 α) (lsQuadBB 0 α),
                   quadMvPoly (lsQuadAA 1 α) (lsQuadAB 1 α) (lsQuadBB 1 α)} :
        Set (MvPolynomial (Fin 2) ℂ))) = 4 ∧
    ∀ (F₁ F₂ : MvPowerSeries (Fin 2) ℂ),
      HasOrderAtLeast 3 (F₁ - MvPowerSeries.C (1 / 2 : ℂ) *
        quadPS (lsQuadAA 0 α) (lsQuadAB 0 α) (lsQuadBB 0 α)) →
      HasOrderAtLeast 3 (F₂ - MvPowerSeries.C (1 / 2 : ℂ) *
        quadPS (lsQuadAA 1 α) (lsQuadAB 1 α) (lsQuadBB 1 α)) →
      Module.finrank ℂ (MvPowerSeries (Fin 2) ℂ ⧸
        Ideal.span ({F₁, F₂} : Set (MvPowerSeries (Fin 2) ℂ))) = 4 := by
  have hres := lyapunov_schmidt_resultant_ne_zero hα
  refine ⟨finrank_mvPolynomial_quotient_eq_four hres, fun F₁ F₂ hF₁ hF₂ => ?_⟩
  exact finrank_mvPowerSeries_quotient_eq_four (by norm_num : (1 / 2 : ℂ) ≠ 0) hres hF₁ hF₂

/-- Existence of a singular cyclic 13-root of exact rank 10 and corank 2.
    See `Cyclic13.LocalElimination.exists_isolated_singular_cyclic_13_root_mult4` in
    `Cyclic13.LocalElimination` for the unified theorem including
    topological isolation in `ℂ¹²` and exact 12-variable local multiplicity 4. -/
theorem exists_singular_cyclic_13_root :
    Nat.Prime 13 ∧
    ∃ z : Fin 12 → ℂ,
      (∀ k : Fin 12, z k ≠ 0) ∧
      (∀ s : Fin 12, cyclicSystem z s = 0) ∧
      Matrix.rank (cyclicJacobian z) = 10 ∧
      Module.finrank ℂ (LinearMap.ker (fderiv ℂ (cyclicSystem (m := 12)) z).toLinearMap) = 2 ∧
      Matrix.det (cyclicJacobian z) = 0 ∧
      ¬ Function.Injective (fderiv ℂ (cyclicSystem (m := 12)) z) := by
  refine ⟨by decide, ?_⟩
  have hdeg_pos : 0 < f13Complex.degree := by
    rw [Polynomial.degree_eq_natDegree f13Complex_monic.ne_zero, f13Complex_natDegree]
    decide
  rcases Complex.exists_root hdeg_pos with ⟨α, hα⟩
  have hrc := exact_rank10_corank2 hα
  have hz_ne : ∀ k : Fin 12, pointZ α k ≠ 0 := fun k => pointX_ne_zero hα k.succ
  have hnotinj : ¬ Function.Injective (fderiv ℂ (cyclicSystem (m := 12)) (pointZ α)) := by
    intro hinj
    have hker0 : LinearMap.ker (fderiv ℂ (cyclicSystem (m := 12)) (pointZ α)).toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    have := hrc.2.2.2.2
    rw [hker0, finrank_bot] at this
    omega
  have hdet : Matrix.det (cyclicJacobian (pointZ α)) = 0 := by
    by_contra hne
    have hfderiv : fderiv ℂ (cyclicSystem (m := 12)) (pointZ α) = cyclicJacobianCLM (pointZ α) :=
      (hasFDerivAt_cyclicSystem (pointZ α) hz_ne).fderiv
    apply hnotinj
    rw [hfderiv]
    intro u v huv
    rw [cyclicJacobianCLM_apply, cyclicJacobianCLM_apply] at huv
    have hunit : IsUnit (cyclicJacobian (pointZ α)).det := isUnit_iff_ne_zero.mpr hne
    have hmul := congrArg (fun w => (cyclicJacobian (pointZ α))⁻¹ *ᵥ w) huv
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using hmul
  exact ⟨pointZ α, hz_ne, cyclicSystem_pointZ_eq_zero hα, hrc.2.2.2.1, hrc.2.2.2.2, hdet, hnotinj⟩

/-- **Disproof of Prime-Length Simplicity** via Mathlib's Complex Fréchet Derivative. -/
theorem prime_cyclic_simple_disproved_fderiv :
    ¬ (∀ (p : ℕ), Nat.Prime p →
        ∀ (z : Fin (p - 1) → ℂ), (∀ k, z k ≠ 0) →
        (∀ s : Fin (p - 1), cyclicSystem z s = 0) →
        Function.Bijective (fderiv ℂ (cyclicSystem (m := p - 1)) z)) := by
  intro hall
  rcases exists_singular_cyclic_13_root with ⟨h13, z, hz_ne, hcorr, _, _, _, hnotinj⟩
  exact hnotinj (hall 13 h13 z hz_ne hcorr).1

end ComplexRootAndMultiplicity

end

end Cyclic13.SingularRoot
