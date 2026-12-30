import Cyclic13.Data
import Cyclic13.PolyCheck
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Palindromicity, Irreducibility over `ℚ`, and 12 Distinct Complex Roots of `f₁₃(t)`

Proves Proposition 1(1) of the paper completely without `sorry` or `native_decide`:
1. Generic evaluation bridge (`evalList`, `evalList_polyRed`) over any `CommRing R`.
2. `f13_palindromic`: `f13Rat.reverse = f13Rat` and `t ^ 12 * eval t⁻¹ f₁₃ = eval t f₁₃`.
3. `f13Mod7_irreducible`: irreducibility of `f₁₃ mod 7` in `(ZMod 7)[X]` via Rabin's test
   (using kernel-verified `X^{7^{12}} ≡ X` and Bézout coprimality with `X^{7^6} - X` and
   `X^{7^4} - X` modulo `f₁₃` over `𝔽₇`).
4. `f13Int_irreducible` and `f13_irreducible_rat`: irreducibility over `ℤ` (by monic lifting)
   and over `ℚ` (by Gauss's lemma).
5. `f13_twelve_distinct_roots`: `f₁₃` is separable with 12 distinct complex roots.
-/

namespace Cyclic13.Irreducibility

open BigOperators Polynomial
open Cyclic13.Data
open Cyclic13.PolyCheck

section GenericPolyEval

variable {R : Type*} [CommRing R]

/-- Evaluate a low-degree-first integer coefficient list at `α : R`. -/
def evalList : List Int → R → R
  | [], _ => 0
  | a :: p, α => (a : R) + α * evalList p α

@[simp] theorem evalList_nil (α : R) : evalList [] α = 0 := rfl
@[simp] theorem evalList_cons (a : Int) (p : List Int) (α : R) :
    evalList (a :: p) α = (a : R) + α * evalList p α := rfl

theorem evalList_polyAdd (p q : List Int) (α : R) :
    evalList (polyAdd p q) α = evalList p α + evalList q α := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b q =>
      simp only [polyAdd, evalList_cons, Int.cast_add, ih]
      ring

theorem evalList_polyNeg (p : List Int) (α : R) :
    evalList (polyNeg p) α = -evalList p α := by
  induction p with
  | nil => simp [polyNeg]
  | cons a p ih =>
    change evalList ((-a) :: polyNeg p) α = -evalList (a :: p) α
    simp only [evalList_cons, Int.cast_neg, ih]
    ring

theorem evalList_polySub (p q : List Int) (α : R) :
    evalList (polySub p q) α = evalList p α - evalList q α := by
  rw [polySub, evalList_polyAdd, evalList_polyNeg, sub_eq_add_neg]

theorem evalList_polyScale (c : Int) (p : List Int) (α : R) :
    evalList (polyScale c p) α = (c : R) * evalList p α := by
  induction p with
  | nil => simp [polyScale]
  | cons a p ih =>
    change evalList ((c * a) :: polyScale c p) α = (c : R) * evalList (a :: p) α
    simp only [evalList_cons, Int.cast_mul, ih]
    ring

theorem evalList_polyMul (p q : List Int) (α : R) :
    evalList (polyMul p q) α = evalList p α * evalList q α := by
  induction p with
  | nil => simp [polyMul]
  | cons a p ih =>
    simp only [polyMul, evalList_polyAdd, evalList_polyScale, evalList_cons, Int.cast_zero, zero_add, ih]
    ring

theorem evalList_polyTrim (p : List Int) (α : R) :
    evalList (polyTrim p) α = evalList p α := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyTrim]
    cases h : polyTrim p with
    | nil =>
      have hp0 : evalList p α = 0 := by rw [← ih, h]; rfl
      by_cases ha : a = 0
      · subst ha; simp [hp0]
      · have hbeq : (a == 0) = false := beq_false_of_ne ha
        simp [hbeq, hp0]
    | cons b t =>
      simp only [evalList_cons]
      rw [← ih, h]
      rfl

theorem evalList_eq_of_polyEq {p q : List Int} (h : polyEq p q = true) (α : R) :
    evalList p α = evalList q α := by
  have htrim : polyTrim p = polyTrim q := by simpa [polyEq] using h
  rw [← evalList_polyTrim p α, ← evalList_polyTrim q α, htrim]

theorem evalList_foldl_polyAdd {ι : Type*} (l : List ι) (g : ι → List Int) (acc : List Int) (α : R) :
    evalList (l.foldl (fun a x => polyAdd a (g x)) acc) α =
    evalList acc α + (l.map (fun x => evalList (g x) α)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalList_polyAdd]
    ring

/-- Evaluate a high-degree-first integer coefficient list at `α : R`. -/
def evalRev : List Int → R → R
  | [], _ => 0
  | c :: r, α => (c : R) * α ^ r.length + evalRev r α

theorem evalRev_append (p q : List Int) (α : R) :
    evalRev (p ++ q) α = evalRev p α * α ^ q.length + evalRev q α := by
  induction p with
  | nil => simp [evalRev]
  | cons c p ih =>
    simp only [List.cons_append, evalRev, List.length_append, ih, pow_add]
    ring

theorem evalRev_reverse (p : List Int) (α : R) :
    evalRev p.reverse α = evalList p α := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.reverse_cons, evalRev_append, ih]
    simp only [evalRev, List.length_singleton, List.length_nil, pow_zero, pow_one, mul_one, add_zero,
      evalList_cons]
    ring

private theorem subHeadScaled_length (c : Int) (as rest : List Int) (h : as.length ≤ rest.length) :
    (subHeadScaled c as rest).length = rest.length := by
  induction as generalizing rest with
  | nil => simp [subHeadScaled]
  | cons x xs ih =>
    cases rest with
    | nil => simp at h
    | cons y ys => simp [subHeadScaled, ih ys (by simpa using h)]

theorem evalRev_subHeadScaled (c : Int) (as rest : List Int) (h : as.length ≤ rest.length) (α : R) :
    evalRev (subHeadScaled c as rest) α =
    evalRev rest α - (c : R) * α ^ (rest.length - as.length) * evalRev as α := by
  induction as generalizing rest with
  | nil => simp [subHeadScaled, evalRev]
  | cons a as ih =>
    cases rest with
    | nil => simp at h
    | cons b bs =>
      have hlen : as.length ≤ bs.length := by simpa using h
      have hsub_len : (subHeadScaled c as bs).length = bs.length :=
        subHeadScaled_length c as bs hlen
      simp only [subHeadScaled, evalRev, hsub_len, Int.cast_sub, Int.cast_mul, ih bs hlen,
        List.length_cons, Nat.succ_sub_succ_eq_sub]
      have hpow : α ^ (bs.length - as.length) * α ^ as.length = α ^ bs.length := by
        rw [← pow_add, Nat.sub_add_cancel hlen]
      calc ((b : R) - (c : R) * (a : R)) * α ^ bs.length +
            (evalRev bs α - (c : R) * α ^ (bs.length - as.length) * evalRev as α)
          = ((b : R) * α ^ bs.length + evalRev bs α) -
            (c : R) * (a : R) * (α ^ (bs.length - as.length) * α ^ as.length) -
            (c : R) * α ^ (bs.length - as.length) * evalRev as α := by rw [hpow]; ring
        _ = (b : R) * α ^ bs.length + evalRev bs α -
            (c : R) * α ^ (bs.length - as.length) * ((a : R) * α ^ as.length + evalRev as α) := by ring

theorem evalRev_fTailRev_add_pow12 (α : R) :
    α ^ 12 + evalRev fTailRev α = evalList fPoly α := by
  simp only [fTailRev, fPoly, evalRev, evalList, List.length_cons, List.length_nil]
  norm_num
  ring

theorem evalRev_polyRedRev (fuel : Nat) (r : List Int) (α : R) (hf : evalList fPoly α = 0) :
    evalRev (polyRedRev fuel r) α = evalRev r α := by
  induction fuel generalizing r with
  | zero => rfl
  | succ fuel ih =>
    cases r with
    | nil => rfl
    | cons c rest =>
      simp only [polyRedRev]
      split_ifs with hlt
      · rfl
      · have hge : 12 ≤ rest.length := by omega
        rw [ih _]
        rw [evalRev_subHeadScaled c fTailRev rest (by simpa [fTailRev] using hge) α]
        simp only [evalRev, show fTailRev.length = 12 from rfl]
        have hpow : α ^ rest.length = α ^ (rest.length - 12) * α ^ 12 := by
          rw [← pow_add, Nat.sub_add_cancel hge]
        have hf' : α ^ 12 + evalRev fTailRev α = 0 := by
          rw [evalRev_fTailRev_add_pow12, hf]
        calc evalRev rest α - (c : R) * α ^ (rest.length - 12) * evalRev fTailRev α
            = (c : R) * (α ^ (rest.length - 12) * α ^ 12) + evalRev rest α -
              (c : R) * α ^ (rest.length - 12) * (α ^ 12 + evalRev fTailRev α) := by ring
          _ = (c : R) * α ^ rest.length + evalRev rest α := by rw [← hpow, hf']; ring

theorem evalList_polyRed (p : List Int) (α : R) (hf : evalList fPoly α = 0) :
    evalList (polyRed p) α = evalList p α := by
  rw [polyRed, evalList_polyTrim, ← evalRev_reverse, List.reverse_reverse,
    evalRev_polyRedRev _ _ α hf, evalRev_reverse]

theorem evalList_polyMulMod (p q : List Int) (α : R) (hf : evalList fPoly α = 0) :
    evalList (polyMulMod p q) α = evalList p α * evalList q α := by
  rw [polyMulMod, evalList_polyRed _ α hf, evalList_polyMul]

theorem evalList_eq_of_polyModEq {p q : List Int} (h : polyModEq p q = true)
    (α : R) (hf : evalList fPoly α = 0) :
    evalList p α = evalList q α := by
  have h0 := evalList_eq_of_polyEq h α
  rw [evalList_polyRed _ α hf, evalList_polySub, evalList_nil] at h0
  exact sub_eq_zero.mp h0

theorem evalList_eq_zero_of_polyModZero {p : List Int} (h : polyModZero p = true)
    (α : R) (hf : evalList fPoly α = 0) :
    evalList p α = 0 := by
  have h0 := evalList_eq_of_polyEq h α
  rw [evalList_polyRed _ α hf, evalList_nil] at h0
  exact h0

end GenericPolyEval

section PolynomialDefinitions

/-- The monic degree-12 palindromic integer polynomial `f₁₃(t) ∈ ℤ[X]`. -/
noncomputable def f13Int : ℤ[X] :=
  C 1 + C 1 * X + C (-12) * X ^ 2 + C (-12) * X ^ 3 + C 14 * X ^ 4 +
  C 1 * X ^ 5 + C 1 * X ^ 6 + C 1 * X ^ 7 + C 14 * X ^ 8 +
  C (-12) * X ^ 9 + C (-12) * X ^ 10 + C 1 * X ^ 11 + X ^ 12

/-- `f₁₃(t)` over `ℚ[X]`. -/
noncomputable def f13Rat : ℚ[X] := f13Int.map (Int.castRingHom ℚ)

/-- `f₁₃(t)` over `ℂ[X]`. -/
noncomputable def f13Complex : ℂ[X] := f13Int.map (Int.castRingHom ℂ)

/-- `f₁₃(t)` reduced modulo 7 in `(ZMod 7)[X]`. -/
noncomputable def f13Mod7 : (ZMod 7)[X] := f13Int.map (Int.castRingHom (ZMod 7))

theorem f13Complex_eq_map_rat : f13Complex = f13Rat.map (algebraMap ℚ ℂ) := by
  rw [f13Complex, f13Rat, Polynomial.map_map]
  exact congrArg (fun f => f13Int.map f) (RingHom.ext_int _ _)

theorem evalList_fPoly_eq_aeval {R : Type*} [CommRing R] (α : R) :
    evalList fPoly α = Polynomial.aeval α f13Int := by
  simp only [fPoly, f13Int, evalList, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat,
    aeval_X, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  ring

theorem evalList_fPoly_eq_eval_rat (α : ℚ) :
    evalList fPoly α = Polynomial.eval α f13Rat := by
  rw [evalList_fPoly_eq_aeval, f13Rat, Polynomial.eval_map, Polynomial.aeval_def]
  exact congrArg (fun f => Polynomial.eval₂ f α f13Int) (RingHom.ext_int _ _)

theorem evalList_fPoly_eq_eval_complex (α : ℂ) :
    evalList fPoly α = Polynomial.eval α f13Complex := by
  rw [evalList_fPoly_eq_aeval, f13Complex, Polynomial.eval_map, Polynomial.aeval_def]
  exact congrArg (fun f => Polynomial.eval₂ f α f13Int) (RingHom.ext_int _ _)

theorem f13Int_coeff (k : ℕ) :
    f13Int.coeff k =
      match k with
      | 0 => 1 | 1 => 1 | 2 => -12 | 3 => -12 | 4 => 14 | 5 => 1
      | 6 => 1 | 7 => 1 | 8 => 14 | 9 => -12 | 10 => -12 | 11 => 1 | 12 => 1
      | _ => 0 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    simp [f13Int, Polynomial.coeff_one, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  | n + 13 =>
    have h0 : n + 13 ≠ 0 := by omega
    have h1 : n + 13 ≠ 1 := by omega
    have h2 : n + 13 ≠ 2 := by omega
    have h3 : n + 13 ≠ 3 := by omega
    have h4 : n + 13 ≠ 4 := by omega
    have h5 : n + 13 ≠ 5 := by omega
    have h6 : n + 13 ≠ 6 := by omega
    have h7 : n + 13 ≠ 7 := by omega
    have h8 : n + 13 ≠ 8 := by omega
    have h9 : n + 13 ≠ 9 := by omega
    have h10 : n + 13 ≠ 10 := by omega
    have h11 : n + 13 ≠ 11 := by omega
    have h12 : n + 13 ≠ 12 := by omega
    simp [f13Int, Polynomial.coeff_one, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem f13Int_natDegree : f13Int.natDegree = 12 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [f13Int_coeff]
    match n, hn with
    | m + 13, _ => rfl
  · rw [f13Int_coeff 12]; decide

theorem f13Int_monic : f13Int.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, f13Int_natDegree, f13Int_coeff 12]
  rfl

theorem f13Rat_monic : f13Rat.Monic := f13Int_monic.map _
theorem f13Rat_natDegree : f13Rat.natDegree = 12 := by
  rw [f13Rat, f13Int_monic.natDegree_map, f13Int_natDegree]

theorem f13Complex_monic : f13Complex.Monic := f13Int_monic.map _
theorem f13Complex_natDegree : f13Complex.natDegree = 12 := by
  rw [f13Complex, f13Int_monic.natDegree_map, f13Int_natDegree]

theorem f13Mod7_monic : f13Mod7.Monic := f13Int_monic.map _
theorem f13Mod7_natDegree : f13Mod7.natDegree = 12 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [f13Mod7, f13Int_monic.natDegree_map, f13Int_natDegree]

/-- **Palindromicity of `f₁₃(t)`**: `f13Rat.reverse = f13Rat`, and `t¹² f₁₃(t⁻¹) = f₁₃(t)`
    for every nonzero element `t` of any field. -/
theorem f13_palindromic :
    f13Rat.reverse = f13Rat ∧
    ∀ {F : Type*} [Field F] (t : F), t ≠ 0 →
      t ^ 12 * Polynomial.aeval t⁻¹ f13Int = Polynomial.aeval t f13Int := by
  constructor
  · ext n
    rw [Polynomial.coeff_reverse, f13Rat_natDegree]
    by_cases hle : n ≤ 12
    · rw [Polynomial.revAt_le hle, f13Rat, Polynomial.coeff_map, Polynomial.coeff_map,
        f13Int_coeff, f13Int_coeff]
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
      | m + 13 => omega
    · have hgt : 12 < n := by omega
      rw [Polynomial.revAt_eq_self_of_lt hgt]
  · intro F _ t ht
    simp only [f13Int, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat, aeval_C, aeval_X,
      eq_intCast, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
    field_simp [ht]
    ring

end PolynomialDefinitions

section RabinMod7

/-- Evaluate a `List Nat` polynomial in any `CommRing` of characteristic 7 (e.g. an extension of `ZMod 7`). -/
def evalList7 {E : Type*} [CommRing E] [Algebra (ZMod 7) E] : List Nat → E → E
  | [], _ => 0
  | a :: p, α => algebraMap (ZMod 7) E (a : ZMod 7) + α * evalList7 p α

@[simp] theorem evalList7_nil {E : Type*} [CommRing E] [Algebra (ZMod 7) E] (α : E) :
    evalList7 [] α = 0 := rfl
@[simp] theorem evalList7_cons {E : Type*} [CommRing E] [Algebra (ZMod 7) E]
    (a : Nat) (p : List Nat) (α : E) :
    evalList7 (a :: p) α = algebraMap (ZMod 7) E (a : ZMod 7) + α * evalList7 p α := rfl

private theorem zmod7_nat_mod (n : Nat) : ((n % 7 : Nat) : ZMod 7) = (n : ZMod 7) := by
  rw [ZMod.natCast_mod]

private theorem zmod7_sub_mod (a b : Nat) :
    (((a % 7 + 7 - b % 7) % 7 : Nat) : ZMod 7) = (a : ZMod 7) - (b : ZMod 7) := by
  rw [zmod7_nat_mod]
  have hle : b % 7 ≤ a % 7 + 7 := by omega
  rw [Nat.cast_sub hle, Nat.cast_add, zmod7_nat_mod, zmod7_nat_mod]
  have h7 : ((7 : Nat) : ZMod 7) = 0 := by decide
  rw [h7, add_zero]

theorem evalList7_polyAdd7 {E : Type*} [CommRing E] [Algebra (ZMod 7) E]
    (p q : List Nat) (α : E) :
    evalList7 (polyAdd7 p q) α = evalList7 p α + evalList7 q α := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => simp [polyAdd7]
    | cons b q ih =>
      simp only [polyAdd7, List.map_cons, evalList7_cons, zmod7_nat_mod] at *
      rw [ih]; simp
  | cons a p ih =>
    cases q with
    | nil =>
      simp only [polyAdd7, List.map_cons, evalList7_cons, zmod7_nat_mod, evalList7_nil, add_zero]
      congr 1; congr 1
      clear ih
      induction p with
      | nil => rfl
      | cons x xs ih2 =>
        simp only [List.map_cons, evalList7_cons, zmod7_nat_mod, ih2]
    | cons b q =>
      simp only [polyAdd7, evalList7_cons, zmod7_nat_mod, Nat.cast_add, map_add, ih]
      ring

theorem evalList7_polySub7 {E : Type*} [CommRing E] [Algebra (ZMod 7) E]
    (p q : List Nat) (α : E) :
    evalList7 (polySub7 p q) α = evalList7 p α - evalList7 q α := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => simp [polySub7]
    | cons b q ih =>
      simp only [polySub7, List.map_cons, evalList7_cons, evalList7_nil, zero_sub] at *
      have hneg : (((7 - b % 7) % 7 : Nat) : ZMod 7) = -(b : ZMod 7) := by
        simpa using zmod7_sub_mod 0 b
      rw [hneg, map_neg, ih]; ring
  | cons a p ih =>
    cases q with
    | nil =>
      simp only [polySub7, List.map_cons, evalList7_cons, zmod7_nat_mod, evalList7_nil, sub_zero]
      congr 1; congr 1
      clear ih
      induction p with
      | nil => rfl
      | cons x xs ih2 => simp only [List.map_cons, evalList7_cons, zmod7_nat_mod, ih2]
    | cons b q =>
      simp only [polySub7, evalList7_cons, zmod7_sub_mod, map_sub, ih]
      ring

theorem evalList7_polyScale7 {E : Type*} [CommRing E] [Algebra (ZMod 7) E]
    (c : Nat) (p : List Nat) (α : E) :
    evalList7 (polyScale7 c p) α = algebraMap (ZMod 7) E (c : ZMod 7) * evalList7 p α := by
  induction p with
  | nil => simp [polyScale7]
  | cons a p ih =>
    change evalList7 (((c * a) % 7) :: polyScale7 c p) α = _
    simp only [evalList7_cons, zmod7_nat_mod, Nat.cast_mul, map_mul, ih]
    ring

theorem evalList7_polyMul7 {E : Type*} [CommRing E] [Algebra (ZMod 7) E]
    (p q : List Nat) (α : E) :
    evalList7 (polyMul7 p q) α = evalList7 p α * evalList7 q α := by
  induction p with
  | nil => simp [polyMul7]
  | cons a p ih =>
    simp only [polyMul7, evalList7_polyAdd7, evalList7_polyScale7, evalList7_cons,
      Nat.cast_zero, map_zero, zero_add, ih]
    ring

theorem evalList7_polyTrim7 {E : Type*} [CommRing E] [Algebra (ZMod 7) E]
    (p : List Nat) (α : E) :
    evalList7 (polyTrim7 p) α = evalList7 p α := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyTrim7]
    cases h : polyTrim7 p with
    | nil =>
      have hp0 : evalList7 p α = 0 := by rw [← ih, h]; rfl
      by_cases ha : a % 7 = 0
      · have hcast : (a : ZMod 7) = 0 := by rw [← zmod7_nat_mod, ha]; rfl
        simp [ha, hp0, hcast]
      · have hbeq : (a % 7 == 0) = false := beq_false_of_ne ha
        simp [hbeq, hp0, zmod7_nat_mod]
    | cons b t =>
      simp only [evalList7_cons, zmod7_nat_mod]
      rw [← ih, h]; rfl

def evalRev7 {E : Type*} [CommRing E] [Algebra (ZMod 7) E] : List Nat → E → E
  | [], _ => 0
  | c :: r, α => algebraMap (ZMod 7) E (c : ZMod 7) * α ^ r.length + evalRev7 r α

theorem evalRev7_append {E : Type*} [CommRing E] [Algebra (ZMod 7) E]
    (p q : List Nat) (α : E) :
    evalRev7 (p ++ q) α = evalRev7 p α * α ^ q.length + evalRev7 q α := by
  induction p with
  | nil => simp [evalRev7]
  | cons c p ih =>
    simp only [List.cons_append, evalRev7, List.length_append, ih, pow_add]
    ring

theorem evalRev7_reverse {E : Type*} [CommRing E] [Algebra (ZMod 7) E]
    (p : List Nat) (α : E) :
    evalRev7 p.reverse α = evalList7 p α := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.reverse_cons, evalRev7_append, ih]
    simp only [evalRev7, List.length_singleton, List.length_nil, pow_zero, pow_one, mul_one,
      add_zero, evalList7_cons]
    ring

private theorem subHeadScaled7_length (c : Nat) (as rest : List Nat) (h : as.length ≤ rest.length) :
    (subHeadScaled7 c as rest).length = rest.length := by
  induction as generalizing rest with
  | nil => simp [subHeadScaled7]
  | cons x xs ih =>
    cases rest with
    | nil => simp at h
    | cons y ys => simp [subHeadScaled7, ih ys (by simpa using h)]

theorem evalRev7_subHeadScaled7 {E : Type*} [CommRing E] [Algebra (ZMod 7) E]
    (c : Nat) (as rest : List Nat) (h : as.length ≤ rest.length) (α : E) :
    evalRev7 (subHeadScaled7 c as rest) α =
    evalRev7 rest α - algebraMap (ZMod 7) E (c : ZMod 7) * α ^ (rest.length - as.length) * evalRev7 as α := by
  induction as generalizing rest with
  | nil => simp [subHeadScaled7, evalRev7]
  | cons a as ih =>
    cases rest with
    | nil => simp at h
    | cons b bs =>
      have hlen : as.length ≤ bs.length := by simpa using h
      have hsub_len : (subHeadScaled7 c as bs).length = bs.length :=
        subHeadScaled7_length c as bs hlen
      simp only [subHeadScaled7, evalRev7, hsub_len, zmod7_sub_mod, Nat.cast_mul, map_sub, map_mul,
        ih bs hlen, List.length_cons, Nat.succ_sub_succ_eq_sub]
      have hpow : α ^ (bs.length - as.length) * α ^ as.length = α ^ bs.length := by
        rw [← pow_add, Nat.sub_add_cancel hlen]
      calc (algebraMap (ZMod 7) E (b : ZMod 7) -
              algebraMap (ZMod 7) E (c : ZMod 7) * algebraMap (ZMod 7) E (a : ZMod 7)) * α ^ bs.length +
            (evalRev7 bs α - algebraMap (ZMod 7) E (c : ZMod 7) * α ^ (bs.length - as.length) * evalRev7 as α)
          = (algebraMap (ZMod 7) E (b : ZMod 7) * α ^ bs.length + evalRev7 bs α) -
            algebraMap (ZMod 7) E (c : ZMod 7) * algebraMap (ZMod 7) E (a : ZMod 7) *
              (α ^ (bs.length - as.length) * α ^ as.length) -
            algebraMap (ZMod 7) E (c : ZMod 7) * α ^ (bs.length - as.length) * evalRev7 as α := by
              rw [hpow]; ring
        _ = algebraMap (ZMod 7) E (b : ZMod 7) * α ^ bs.length + evalRev7 bs α -
            algebraMap (ZMod 7) E (c : ZMod 7) * α ^ (bs.length - as.length) *
              (algebraMap (ZMod 7) E (a : ZMod 7) * α ^ as.length + evalRev7 as α) := by ring

theorem evalRev7_fTailRev7_add_pow12 {E : Type*} [CommRing E] [Algebra (ZMod 7) E] (α : E) :
    α ^ 12 + evalRev7 fTailRev7 α = Polynomial.aeval α f13Mod7 := by
  have hf : f13Mod7 = C 1 + C 1 * X + C 2 * X ^ 2 + C 2 * X ^ 3 + C 0 * X ^ 4 +
      C 1 * X ^ 5 + C 1 * X ^ 6 + C 1 * X ^ 7 + C 0 * X ^ 8 +
      C 2 * X ^ 9 + C 2 * X ^ 10 + C 1 * X ^ 11 + X ^ 12 := by
    simp only [f13Mod7, f13Int, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    have h12 : (Int.castRingHom (ZMod 7)) (-12 : ℤ) = (2 : ZMod 7) := by decide
    have h14 : (Int.castRingHom (ZMod 7)) (14 : ℤ) = (0 : ZMod 7) := by decide
    have h1 : (Int.castRingHom (ZMod 7)) (1 : ℤ) = (1 : ZMod 7) := by decide
    rw [h12, h14, h1]
  rw [hf]
  simp only [fTailRev7, evalRev7, List.length_cons, List.length_nil,
    map_add, map_mul, map_pow, aeval_C, aeval_X, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    map_zero, map_one]
  ring

theorem evalRev7_polyRedRev7 {E : Type*} [CommRing E] [Algebra (ZMod 7) E]
    (fuel : Nat) (r : List Nat) (α : E) (hf : Polynomial.aeval α f13Mod7 = 0) :
    evalRev7 (polyRedRev7 fuel r) α = evalRev7 r α := by
  induction fuel generalizing r with
  | zero => rfl
  | succ fuel ih =>
    cases r with
    | nil => rfl
    | cons c rest =>
      simp only [polyRedRev7]
      split_ifs with hlt
      · rfl
      · have hge : 12 ≤ rest.length := by omega
        rw [ih _]
        rw [evalRev7_subHeadScaled7 (c % 7) fTailRev7 rest (by simpa [fTailRev7] using hge) α]
        simp only [evalRev7, show fTailRev7.length = 12 from rfl, zmod7_nat_mod]
        have hpow : α ^ rest.length = α ^ (rest.length - 12) * α ^ 12 := by
          rw [← pow_add, Nat.sub_add_cancel hge]
        have hf' : α ^ 12 + evalRev7 fTailRev7 α = 0 := by
          rw [evalRev7_fTailRev7_add_pow12, hf]
        calc evalRev7 rest α - algebraMap (ZMod 7) E (c : ZMod 7) * α ^ (rest.length - 12) * evalRev7 fTailRev7 α
            = algebraMap (ZMod 7) E (c : ZMod 7) * (α ^ (rest.length - 12) * α ^ 12) + evalRev7 rest α -
              algebraMap (ZMod 7) E (c : ZMod 7) * α ^ (rest.length - 12) * (α ^ 12 + evalRev7 fTailRev7 α) := by ring
          _ = algebraMap (ZMod 7) E (c : ZMod 7) * α ^ rest.length + evalRev7 rest α := by
              rw [← hpow, hf']; ring

theorem evalList7_polyRed7 {E : Type*} [CommRing E] [Algebra (ZMod 7) E]
    (p : List Nat) (α : E) (hf : Polynomial.aeval α f13Mod7 = 0) :
    evalList7 (polyRed7 p) α = evalList7 p α := by
  rw [polyRed7, evalList7_polyTrim7, ← evalRev7_reverse, List.reverse_reverse,
    evalRev7_polyRedRev7 _ _ α hf, evalRev7_reverse]

theorem evalList7_polyPow7Mod7 {E : Type*} [CommRing E] [Algebra (ZMod 7) E]
    (p : List Nat) (α : E) (hf : Polynomial.aeval α f13Mod7 = 0) :
    evalList7 (polyPow7Mod7 p) α = (evalList7 p α) ^ 7 := by
  simp only [polyPow7Mod7, polyMulMod7, evalList7_polyRed7 _ α hf, evalList7_polyMul7]
  ring

theorem evalList7_rabinXPow7 {E : Type*} [CommRing E] [Algebra (ZMod 7) E]
    (α : E) (hf : Polynomial.aeval α f13Mod7 = 0) :
    ∀ k : Fin 13, evalList7 (rabinXPow7 k) α = α ^ (7 ^ k.val) := by
  have haux : ∀ n (hn : n < 13), evalList7 (rabinXPow7 ⟨n, hn⟩) α = α ^ (7 ^ n) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 : (⟨0, hn⟩ : Fin 13) = 0 := rfl
      rw [h0, ← evalList7_polyTrim7, check_rabin_0]
      simp
    | succ n ih =>
      intro hn
      have hstep := check_rabin_step ⟨n, by omega⟩
      have heval := congrArg (fun p => evalList7 p α) hstep
      rw [evalList7_polyPow7Mod7 _ α hf, evalList7_polyTrim7] at heval
      have hs : (⟨n + 1, hn⟩ : Fin 13) = (⟨n, by omega⟩ : Fin 12).succ := rfl
      have hc : (⟨n, by omega⟩ : Fin 12).castSucc = ⟨n, by omega⟩ := rfl
      rw [hs, ← heval, hc, ih (by omega), ← pow_mul, pow_succ]
  exact fun k => haux k.val k.isLt

/-- Elementary number-theoretic helper: if `q ≥ 2` and `(q^d - 1) ∣ (q^n - 1)`, then `d ∣ n`. -/
private theorem dvd_of_pow_sub_one_dvd {q d n : ℕ} (hq : 2 ≤ q) (hd : 0 < d)
    (hdvd : q ^ d - 1 ∣ q ^ n - 1) : d ∣ n := by
  set r := n % d
  set k := n / d
  have hdiv : d * k + r = n := Nat.div_add_mod n d
  have hr_lt : r < d := Nat.mod_lt n hd
  have hqr_dvd : q ^ d - 1 ∣ q ^ r - 1 := by
    have hpow_dvd : ∀ m : ℕ, q ^ d - 1 ∣ q ^ (d * m) - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hpos1 : 1 ≤ q ^ (d * m) := Nat.one_le_pow _ _ (by omega)
        have hpos2 : 1 ≤ q ^ d := Nat.one_le_pow _ _ (by omega)
        have hpos12 : 1 ≤ q ^ (d * m) * q ^ d := Nat.mul_pos hpos1 hpos2
        have heq : q ^ (d * (m + 1)) - 1 = (q ^ (d * m) - 1) * q ^ d + (q ^ d - 1) := by
          rw [mul_add, mul_one, pow_add]
          zify [hpos1, hpos2, hpos12]
          ring
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl
    have hpos_dk : 1 ≤ q ^ (d * k) := Nat.one_le_pow _ _ (by omega)
    have hpos_r : 1 ≤ q ^ r := Nat.one_le_pow _ _ (by omega)
    have hpos_prod : 1 ≤ q ^ (d * k) * q ^ r := Nat.mul_pos hpos_dk hpos_r
    have hdecomp : q ^ n - 1 = (q ^ (d * k) - 1) * q ^ r + (q ^ r - 1) := by
      rw [← hdiv, pow_add]
      zify [hpos_dk, hpos_r, hpos_prod]
      ring
    rw [hdecomp] at hdvd
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (hpow_dvd k) _)).mp hdvd
  have hqr_lt : q ^ r - 1 < q ^ d - 1 := by
    have hlt : q ^ r < q ^ d := Nat.pow_lt_pow_right (by omega) hr_lt
    have hpos : 1 ≤ q ^ r := Nat.one_le_pow _ _ (by omega)
    omega
  have hqr0 : q ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hqr_dvd hqr_lt
  have hr0 : r = 0 := by
    by_contra hne
    have : 2 ≤ q ^ r := le_trans hq (Nat.le_self_pow hne q)
    omega
  exact Nat.dvd_of_mod_eq_zero hr0

/-- **Rabin's Irreducibility Test over `𝔽₇`**: `f₁₃(t) mod 7` is irreducible in `(ZMod 7)[X]`. -/
theorem f13Mod7_irreducible : Irreducible f13Mod7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hdeg : f13Mod7.natDegree = 12 := f13Mod7_natDegree
  have hne0 : f13Mod7 ≠ 0 := f13Mod7_monic.ne_zero
  have hnotunit : ¬ IsUnit f13Mod7 := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨g, hgirr, hgdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotunit hne0
  have hg_pos : 0 < g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    have hgC : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc_ne : g.coeff 0 ≠ 0 := by
      intro hc; apply hgirr.ne_zero; rw [hgC, hc, map_zero]
    exact hgirr.not_isUnit (hgC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc_ne))
  have hg_le : g.natDegree ≤ 12 := by
    rw [← hdeg]
    exact Polynomial.natDegree_le_of_dvd hgdvd hne0
  have : Fact (Irreducible g) := ⟨hgirr⟩
  let E := AdjoinRoot g
  let α : E := AdjoinRoot.root g
  have hfα : Polynomial.aeval α f13Mod7 = 0 := by
    rcases hgdvd with ⟨q, hq⟩
    rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hα12 : α ^ (7 ^ 12) = α := by
    have h12 := evalList7_rabinXPow7 α hfα 12
    rw [← evalList7_polyTrim7, check_rabin_12] at h12
    simpa [evalList7] using h12.symm
  have : CharP E 7 := charP_of_injective_algebraMap (algebraMap (ZMod 7) E).injective 7
  have hfrobn : ∀ m : ℕ, ∀ x y : E, (x + y) ^ (7 ^ m) = x ^ (7 ^ m) + y ^ (7 ^ m) := by
    intro m
    induction m with
    | zero => intro x y; simp
    | succ m ih =>
      intro x y
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_char]
  have hfix_zmod : ∀ (c : ZMod 7), (algebraMap (ZMod 7) E c) ^ (7 ^ 12) = algebraMap (ZMod 7) E c := by
    intro c
    rw [← map_pow]
    congr 1
    have h7 : c ^ 7 = c := by simp [ZMod.card]
    have hiter : ∀ m : ℕ, c ^ (7 ^ m) = c := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_mul, ih, h7]
    exact hiter 12
  have hfix_all : ∀ x : E, x ^ (7 ^ 12) = x := by
    intro x
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← AdjoinRoot.aeval_eq]
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, hfrobn 12, ih₁, ih₂]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, mul_pow, hfix_zmod a, ← pow_mul, mul_comm n, pow_mul, hα12]
  set hpb := AdjoinRoot.powerBasis hgirr.ne_zero
  have : Module.Finite (ZMod 7) E := hpb.finite
  have : Finite E := Module.finite_of_finite (ZMod 7)
  let : Fintype E := Fintype.ofFinite E
  have hfinrank : Module.finrank (ZMod 7) E = g.natDegree := by
    rw [hpb.finrank]; exact AdjoinRoot.powerBasis_dim hgirr.ne_zero
  have hcardE : Fintype.card E = 7 ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod 7) (V := E), ZMod.card, hfinrank]
  have hdvd12 : g.natDegree ∣ 12 := by
    obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Eˣ)
    have hζ_pow : ζ ^ (7 ^ 12 - 1) = 1 := by
      ext
      have hne : (ζ : E) ≠ 0 := ζ.ne_zero
      have h1 : (ζ : E) ^ (7 ^ 12) = (ζ : E) := hfix_all ζ
      have h2 : (ζ : E) ^ (7 ^ 12 - 1) * (ζ : E) = 1 * (ζ : E) := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow 12 7 (by decide)), h1, one_mul]
      exact mul_right_cancel₀ hne h2
    have hord_dvd : orderOf ζ ∣ 7 ^ 12 - 1 := orderOf_dvd_of_pow_eq_one hζ_pow
    have hord_eq : orderOf ζ = Fintype.card Eˣ := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card]
    rw [hord_eq, Fintype.card_units, hcardE] at hord_dvd
    exact dvd_of_pow_sub_one_dvd (by decide) hg_pos hord_dvd
  have hpow_m : ∀ m : ℕ, g.natDegree ∣ m → α ^ (7 ^ m) = α := by
    intro m ⟨k, hk⟩
    rw [hk]
    have hαd : α ^ (7 ^ g.natDegree) = α := by
      simpa [hcardE] using FiniteField.pow_card α
    clear hk m
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_add, mul_one, pow_add, pow_mul, ih, hαd]
  have hd12 : g.natDegree = 12 := by
    by_contra hne12
    have hcases : g.natDegree ∣ 6 ∨ g.natDegree ∣ 4 := by
      rcases hdvd12 with ⟨k, hk⟩
      match hdv : g.natDegree with
      | 1 => left; exact ⟨6, by decide⟩
      | 2 => left; exact ⟨3, by decide⟩
      | 3 => left; exact ⟨2, by decide⟩
      | 4 => right; exact ⟨1, by decide⟩
      | 6 => left; exact ⟨1, by decide⟩
      | 0 | 5 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 =>
        rw [hdv] at hk hg_pos hne12
        omega
    rcases hcases with hd6 | hd4
    · have hα6 : α ^ (7 ^ 6) = α := hpow_m 6 hd6
      have hbez := congrArg (fun p => evalList7 p α) check_rabin_bezout6
      rw [evalList7_polyRed7 _ α hfα, evalList7_polyMul7, evalList7_polySub7,
        evalList7_rabinXPow7 α hfα 6] at hbez
      change evalList7 rabinBezout6 α * (α ^ (7 ^ 6) - evalList7 [0, 1] α) = evalList7 [1] α at hbez
      rw [hα6] at hbez
      simp [evalList7] at hbez
    · have hα4 : α ^ (7 ^ 4) = α := hpow_m 4 hd4
      have hbez := congrArg (fun p => evalList7 p α) check_rabin_bezout4
      rw [evalList7_polyRed7 _ α hfα, evalList7_polyMul7, evalList7_polySub7,
        evalList7_rabinXPow7 α hfα 4] at hbez
      change evalList7 rabinBezout4 α * (α ^ (7 ^ 4) - evalList7 [0, 1] α) = evalList7 [1] α at hbez
      rw [hα4] at hbez
      simp [evalList7] at hbez
  rcases hgdvd with ⟨q, hq⟩
  have hq_ne0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hne0 hq
  have hq_deg : q.natDegree = 0 := by
    have hsum := Polynomial.natDegree_mul hgirr.ne_zero hq_ne0
    rw [← hq, hdeg, hd12] at hsum
    omega
  have hq_unit : IsUnit q := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    have hc : q.coeff 0 ≠ 0 := by
      intro h0; apply hq_ne0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, h0, map_zero]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  rw [hq]
  exact (associated_mul_unit_right g q hq_unit).irreducible hgirr

/-- **Irreducibility over `ℤ`**: lifted from irreducibility modulo 7 via monicity. -/
theorem f13Int_irreducible : Irreducible f13Int := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact f13Int_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 7)) f13Int f13Mod7_irreducible

/-- **Proposition 1(1): Irreducibility of `f₁₃(t)` over `ℚ`** via Gauss's lemma. -/
theorem f13_irreducible_rat : Irreducible f13Rat :=
  (f13Int_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp f13Int_irreducible

/-- `f₁₃(t)` has 12 distinct complex roots (separability in char 0 + algebraic closure of `ℂ`). -/
theorem f13_twelve_distinct_roots :
    f13Complex.roots.Nodup ∧ f13Complex.roots.card = 12 := by
  have hsep_rat : f13Rat.Separable := f13_irreducible_rat.separable
  have hsep_c : f13Complex.Separable := by
    rw [f13Complex_eq_map_rat]
    exact hsep_rat.map
  have hnodup : f13Complex.roots.Nodup := Polynomial.nodup_roots hsep_c
  have hsplit : f13Complex.Splits := IsAlgClosed.splits f13Complex
  have hcard : f13Complex.roots.card = 12 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit, f13Complex_natDegree]
  exact ⟨hnodup, hcard⟩

end RabinMod7

end Cyclic13.Irreducibility
