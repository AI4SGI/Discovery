import Cyclic13.SingularRoot
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# End-to-End 12-Variable Local Elimination, Multiplicity 4, and Isolation

This module connects the reduced bivariate multiplicity-4 algebra in
`Cyclic13.Multiplicity` and the rank-10 / corank-2 Jacobian analysis in
`Cyclic13.SingularRoot` directly to the actual 12-variable cyclic-13 system
`cyclicSystem` at every root `α : ℂ` of `f₁₃`:

1. **Shifted 12-variable polynomial and power-series systems**:
   - `shiftedCyclicPoly α s : MvPolynomial (Fin 12) ℂ` (cleared-denominator polynomial system
     whose vanishing locus near `pointZ α` coincides with `cyclicSystem (pointZ α + y) s = 0`).
   - `shiftedCyclicPS α s : MvPowerSeries (Fin 12) ℂ` (formal Taylor series of
     `cyclicSystem (pointZ α + y) s`, equal to `(denomPS α)⁻¹ * shiftedCyclicPoly α s`).
   - Exact evaluation, constant term `0`, linear part matching `cyclicJacobian (pointZ α)`,
     and ideal equality in `MvPowerSeries (Fin 12) ℂ`.
2. **Formal Implicit Function Theorem & Quotient Elimination**:
   - Linear coordinate splitting `ℂ¹² ≃ ℂ¹⁰ ⊕ ℂ²` adapted to `ker J = span{E⁽¹⁾, E⁽²⁾}` and
     codomain splitting via the verified 10×10 inverse block `invSubMat α` and left-kernel
     basis `{L⁽¹⁾, L⁽²⁾}`.
   - Constructive degree-by-degree Picard elimination producing `φ : Fin 10 → MvPowerSeries (Fin 2) ℂ`
     with `order ≥ 2`, a `ℂ`-algebra isomorphism
     `MvPowerSeries (Fin 12) ℂ ⧸ Ideal.span (range shiftedCyclicPoly α) ≃ₐ[ℂ] MvPowerSeries (Fin 2) ℂ ⧸ Ideal.span {F₀, F₁}`,
     and exact matching of the quadratic leading terms `(1/2) Q_m` (`lsQuadAA/AB/BB`).
   - Deduction of **`cyclic13_local_multiplicity_four`**: exact local intersection multiplicity `4`
     for the 12-variable system.
3. **Topological Isolation (`cyclic13_root_isolated`)**:
   - Purely algebraic norm estimates in adapted coordinates combined with the nonsingular
     Sylvester cubic decomposition (`cubicDecomp_spec`) prove that `pointZ α` is topologically
     isolated among all solutions of `cyclicSystem w = 0` in `ℂ¹²`.
4. **Unified End-to-End Theorem (`exists_isolated_singular_cyclic_13_root_mult4`)**.
-/

namespace Cyclic13.LocalElimination

open scoped BigOperators Matrix
open Cyclic13.Data
open Cyclic13.Irreducibility
open Cyclic13.Multiplicity
open Cyclic13.SingularRoot
open MvPowerSeries

/-! ## Section 1: Formal Power Series Implicit Elimination -/

section FormalElimination

/-- Convenience helper identifying `algebraMap ℂ (MvPowerSeries σ ℂ)` with `MvPowerSeries.C`. -/
private lemma algebraMap_eq_C {σ : Type*} (c : ℂ) :
    algebraMap ℂ (MvPowerSeries σ ℂ) c = MvPowerSeries.C c := rfl

/-- Convenience helper: `substAlgHom` fixes scalar constants `MvPowerSeries.C c`. -/
private lemma substAlgHom_C' {σ τ : Type*} {a : σ → MvPowerSeries τ ℂ} (ha : HasSubst a) (c : ℂ) :
    MvPowerSeries.substAlgHom ha (MvPowerSeries.C c) = MvPowerSeries.C c :=
  AlgHom.commutes (MvPowerSeries.substAlgHom ha) c

/-- Convenience helper for `MvPolynomial` coercion as a ring hom. -/
private lemma coe_mvPoly_eq {σ : Type*} (p : MvPolynomial σ ℂ) :
    (p : MvPowerSeries σ ℂ) = MvPolynomial.coeToMvPowerSeries.ringHom p := rfl

/-- Convenience: order ≥ `n` in `ℕ∞` implies coefficients of degree `< n` vanish. -/
private lemma coeff_eq_zero_of_nat_le_order {σ : Type*} {f : MvPowerSeries σ ℂ} {n : ℕ}
    (hf : (n : ℕ∞) ≤ f.order) {d : σ →₀ ℕ} (hd : d.degree < n) :
    MvPowerSeries.coeff d f = 0 :=
  MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) hf)

/-- Order ≥ `n` is closed under subtraction. -/
private lemma nat_le_order_sub {σ : Type*} {f g : MvPowerSeries σ ℂ} {n : ℕ}
    (hf : (n : ℕ∞) ≤ f.order) (hg : (n : ℕ∞) ≤ g.order) :
    (n : ℕ∞) ≤ (f - g).order := by
  rw [sub_eq_add_neg]
  refine le_trans ?_ MvPowerSeries.min_order_le_add
  rw [MvPowerSeries.order_neg]
  exact le_min hf hg

/-- Order ≥ `n` is closed under addition. -/
private lemma nat_le_order_add {σ : Type*} {f g : MvPowerSeries σ ℂ} {n : ℕ}
    (hf : (n : ℕ∞) ≤ f.order) (hg : (n : ℕ∞) ≤ g.order) :
    (n : ℕ∞) ≤ (f + g).order :=
  le_trans (le_min hf hg) MvPowerSeries.min_order_le_add

/-- Order ≥ `n` is closed under finite sums. -/
private lemma nat_le_order_sum {σ ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ ℂ) {n : ℕ}
    (hf : ∀ i ∈ s, (n : ℕ∞) ≤ (f i).order) :
    (n : ℕ∞) ≤ (∑ i ∈ s, f i).order := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _; simp
  · intro a t ha ih hf
    rw [Finset.sum_insert ha]
    exact nat_le_order_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Order ≥ `n` is preserved under left multiplication by any power series. -/
private lemma nat_le_order_mul_left {σ : Type*} (g : MvPowerSeries σ ℂ) {f : MvPowerSeries σ ℂ}
    {n : ℕ} (hf : (n : ℕ∞) ≤ f.order) :
    (n : ℕ∞) ≤ (g * f).order := by
  have h0 : (0 : ℕ∞) ≤ g.order := bot_le
  exact le_trans (by simpa using add_le_add h0 hf) MvPowerSeries.le_order_mul

/-- Order ≥ `n` is preserved under right multiplication by any power series. -/
private lemma nat_le_order_mul_right {σ : Type*} {f : MvPowerSeries σ ℂ} (g : MvPowerSeries σ ℂ)
    {n : ℕ} (hf : (n : ℕ∞) ≤ f.order) :
    (n : ℕ∞) ≤ (f * g).order := by
  rw [mul_comm]; exact nat_le_order_mul_left g hf

/-- Order of a product of series of orders ≥ `m` and ≥ `n` is ≥ `m + n`. -/
private lemma nat_add_le_order_mul {σ : Type*} {f g : MvPowerSeries σ ℂ} {m n : ℕ}
    (hf : (m : ℕ∞) ≤ f.order) (hg : (n : ℕ∞) ≤ g.order) :
    ((m + n : ℕ) : ℕ∞) ≤ (f * g).order := by
  rw [Nat.cast_add]
  exact le_trans (add_le_add hf hg) MvPowerSeries.le_order_mul

/-- Every indeterminate `X s` has order ≥ 1. -/
private lemma one_le_order_X {σ : Type*} (s : σ) :
    (1 : ℕ∞) ≤ (MvPowerSeries.X s : MvPowerSeries σ ℂ).order := by
  rw [MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]
  exact MvPowerSeries.constantCoeff_X s

/-- Order ≥ 1 implies constant coefficient 0. -/
private lemma constantCoeff_eq_zero_of_one_le_order {σ : Type*} {f : MvPowerSeries σ ℂ}
    (hf : (1 : ℕ∞) ≤ f.order) :
    MvPowerSeries.constantCoeff f = 0 :=
  MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mp hf

/-- Any `a : σ → MvPowerSeries τ ℂ` on a finite index set with order ≥ 1 satisfies `HasSubst`. -/
private lemma hasSubst_of_one_le_order {σ τ : Type*} [Finite σ]
    {a : σ → MvPowerSeries τ ℂ} (ha : ∀ s, (1 : ℕ∞) ≤ (a s).order) :
    MvPowerSeries.HasSubst a :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s =>
    constantCoeff_eq_zero_of_one_le_order (ha s)

/-- Substitution of order ≥ 1 series preserves order ≥ `n`. -/
private lemma nat_le_order_subst {σ τ : Type*} [Finite σ]
    {f : MvPowerSeries σ ℂ} {a : σ → MvPowerSeries τ ℂ} {n : ℕ}
    (hf : (n : ℕ∞) ≤ f.order) (ha : ∀ s, (1 : ℕ∞) ≤ (a s).order) :
    (n : ℕ∞) ≤ (f.subst a).order := by
  have hsub := hasSubst_of_one_le_order ha
  have hinf : (1 : ℕ∞) ≤ ⨅ s, (a s).order := le_iInf ha
  have hmul : (n : ℕ∞) ≤ (⨅ s, (a s).order) * f.order := by
    calc (n : ℕ∞) = 1 * (n : ℕ∞) := (one_mul _).symm
      _ ≤ (⨅ s, (a s).order) * f.order := mul_le_mul' hinf hf
  exact le_trans hmul (MvPowerSeries.le_order_subst hsub f)

/-- Contraction lemma: if `f` has order ≥ 2 and `a, b` have order ≥ 1 with
    `order (a s - b s) ≥ N`, then `order (f.subst a - f.subst b) ≥ N + 1`. -/
private lemma order_subst_sub_subst_ge {σ τ : Type*} [Finite σ] [DecidableEq σ]
    {f : MvPowerSeries σ ℂ} (hf : (2 : ℕ∞) ≤ f.order)
    {a b : σ → MvPowerSeries τ ℂ}
    (ha : ∀ s, (1 : ℕ∞) ≤ (a s).order) (hb : ∀ s, (1 : ℕ∞) ≤ (b s).order)
    {N : ℕ} (hab : ∀ s, (N : ℕ∞) ≤ (a s - b s).order) :
    ((N + 1 : ℕ) : ℕ∞) ≤ (f.subst a - f.subst b).order := by
  have hsa := hasSubst_of_one_le_order ha
  have hsb := hasSubst_of_one_le_order hb
  refine MvPowerSeries.nat_le_order fun e he => ?_
  rw [map_sub, sub_eq_zero, MvPowerSeries.coeff_subst hsa, MvPowerSeries.coeff_subst hsb]
  refine finsum_congr fun d => ?_
  by_cases hd : d.degree < 2
  · have hcf : MvPowerSeries.coeff d f = 0 := coeff_eq_zero_of_nat_le_order hf hd
    simp [hcf]
  · push Not at hd
    congr 1
    let S : Finset (Σ _ : σ, ℕ) := d.support.sigma (fun s => Finset.range (d s))
    have hprod : ∀ (c : σ → MvPowerSeries τ ℂ),
        d.prod (fun s k => (c s) ^ k) = ∏ p ∈ S, c p.1 := by
      intro c
      rw [Finsupp.prod, Finset.prod_sigma]
      refine Finset.prod_congr rfl fun s _ => ?_
      simp [Finset.prod_const]
    have hcard : S.card = d.degree := by
      simp only [S, Finset.card_sigma, Finset.card_range]
      rfl
    have hord := MvPowerSeries.add_nsmul_le_order_prod_sub_prod (s := S) (n := (N : ℕ∞))
      (k := (1 : ℕ∞)) (a := fun p => a p.1) (b := fun p => b p.1)
      (fun p _ => ha p.1) (fun p _ => hb p.1) (fun p _ => hab p.1)
    rw [← hprod a, ← hprod b, hcard] at hord
    have hle : ((N + 1 : ℕ) : ℕ∞) ≤ (N : ℕ∞) + (d.degree - 1) • (1 : ℕ∞) := by
      have h1 : (1 : ℕ) ≤ d.degree - 1 := by omega
      have hcast : ((N + 1 : ℕ) : ℕ∞) = (N : ℕ∞) + ((1 : ℕ) : ℕ∞) := by push_cast; rfl
      rw [hcast]
      refine add_le_add (le_refl _) ?_
      have hns : (d.degree - 1) • (1 : ℕ∞) = ((d.degree - 1 : ℕ) : ℕ∞) := by simp
      rw [hns]
      exact Nat.cast_le.mpr h1
    exact MvPowerSeries.coeff_eq_of_lt_order_sub
      (lt_of_lt_of_le (Nat.cast_lt.mpr he) (le_trans hle hord))

/-- Picard iteration solving `W_i + R_i(W, η) = 0` degree by degree. -/
private noncomputable def picardSeq (R : Fin 10 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) :
    ℕ → Fin 10 → MvPowerSeries (Fin 2) ℂ
  | 0, _ => 0
  | k + 1, i => -(R i).subst (Sum.elim (picardSeq R k) MvPowerSeries.X)

private lemma two_le_order_picardSeq {R : Fin 10 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ}
    (hR : ∀ i, (2 : ℕ∞) ≤ (R i).order) :
    ∀ k i, (2 : ℕ∞) ≤ (picardSeq R k i).order
  | 0, _ => by simp [picardSeq]
  | k + 1, i => by
    simp only [picardSeq, MvPowerSeries.order_neg]
    refine nat_le_order_subst (hR i) fun s => ?_
    cases s with
    | inl j => exact le_trans (by norm_num : (1 : ℕ∞) ≤ 2) (two_le_order_picardSeq hR k j)
    | inr m => exact one_le_order_X m

private lemma order_picardSeq_step {R : Fin 10 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ}
    (hR : ∀ i, (2 : ℕ∞) ≤ (R i).order) :
    ∀ k i, ((k + 2 : ℕ) : ℕ∞) ≤ (picardSeq R (k + 1) i - picardSeq R k i).order
  | 0, i => by
    simpa [picardSeq] using two_le_order_picardSeq hR 1 i
  | k + 1, i => by
    have hneg : picardSeq R (k + 2) i - picardSeq R (k + 1) i =
        -((R i).subst (Sum.elim (picardSeq R (k + 1)) MvPowerSeries.X) -
          (R i).subst (Sum.elim (picardSeq R k) MvPowerSeries.X)) := by
      simp [picardSeq, sub_eq_add_neg, add_comm]
    rw [hneg, MvPowerSeries.order_neg]
    refine order_subst_sub_subst_ge (hR i) ?_ ?_ ?_
    · intro s; cases s with
      | inl j => exact le_trans (by norm_num : (1 : ℕ∞) ≤ 2) (two_le_order_picardSeq hR (k + 1) j)
      | inr m => exact one_le_order_X m
    · intro s; cases s with
      | inl j => exact le_trans (by norm_num : (1 : ℕ∞) ≤ 2) (two_le_order_picardSeq hR k j)
      | inr m => exact one_le_order_X m
    · intro s; cases s with
      | inl j => simpa using order_picardSeq_step hR k j
      | inr m => simp

private lemma coeff_picardSeq_stable {R : Fin 10 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ}
    (hR : ∀ i, (2 : ℕ∞) ≤ (R i).order) (i : Fin 10) (e : Fin 2 →₀ ℕ)
    {k m : ℕ} (hkm : k ≤ m) (he : e.degree < k + 2) :
    MvPowerSeries.coeff e (picardSeq R m i) = MvPowerSeries.coeff e (picardSeq R k i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : ((k + d + 2 : ℕ) : ℕ∞) ≤
        (picardSeq R (k + d + 1) i - picardSeq R (k + d) i).order :=
      order_picardSeq_step hR (k + d) i
    have hlt : (e.degree : ℕ∞) <
        (picardSeq R (k + d + 1) i - picardSeq R (k + d) i).order :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hstep
    rw [show k + (d + 1) = k + d + 1 by omega,
      MvPowerSeries.coeff_eq_of_lt_order_sub hlt, ih]

/-- Formal implicit solution `φ : Fin 10 → MvPowerSeries (Fin 2) ℂ` of `W_i + R_i(W, η) = 0`. -/
private noncomputable def picardLimit (R : Fin 10 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ)
    (i : Fin 10) : MvPowerSeries (Fin 2) ℂ :=
  fun e => MvPowerSeries.coeff e (picardSeq R e.degree i)

private lemma coeff_picardLimit_eq_seq {R : Fin 10 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ}
    (hR : ∀ i, (2 : ℕ∞) ≤ (R i).order) (i : Fin 10) (e : Fin 2 →₀ ℕ)
    {k : ℕ} (hk : e.degree ≤ k) :
    MvPowerSeries.coeff e (picardLimit R i) = MvPowerSeries.coeff e (picardSeq R k i) := by
  change MvPowerSeries.coeff e (picardSeq R e.degree i) = MvPowerSeries.coeff e (picardSeq R k i)
  exact (coeff_picardSeq_stable hR i e hk (by omega)).symm

private lemma two_le_order_picardLimit {R : Fin 10 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ}
    (hR : ∀ i, (2 : ℕ∞) ≤ (R i).order) (i : Fin 10) :
    (2 : ℕ∞) ≤ (picardLimit R i).order := by
  refine MvPowerSeries.nat_le_order fun e he => ?_
  change MvPowerSeries.coeff e (picardSeq R e.degree i) = 0
  exact coeff_eq_zero_of_nat_le_order (two_le_order_picardSeq hR e.degree i) he

private lemma order_picardLimit_sub_seq {R : Fin 10 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ}
    (hR : ∀ i, (2 : ℕ∞) ≤ (R i).order) (k : ℕ) (i : Fin 10) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (picardLimit R i - picardSeq R k i).order := by
  refine MvPowerSeries.nat_le_order fun e he => ?_
  rw [map_sub, coeff_picardLimit_eq_seq hR i e (k := k) (by omega), sub_self]

private lemma picardLimit_solves {R : Fin 10 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ}
    (hR : ∀ i, (2 : ℕ∞) ≤ (R i).order) (i : Fin 10) :
    (MvPowerSeries.X (Sum.inl i) + R i).subst (Sum.elim (picardLimit R) MvPowerSeries.X) = 0 := by
  have hphi1 : ∀ s : Fin 10 ⊕ Fin 2,
      (1 : ℕ∞) ≤ (Sum.elim (picardLimit R) (MvPowerSeries.X (R := ℂ)) s).order := by
    intro s; cases s with
    | inl j => exact le_trans (by norm_num : (1 : ℕ∞) ≤ 2) (two_le_order_picardLimit hR j)
    | inr m => exact one_le_order_X m
  have hsub := hasSubst_of_one_le_order hphi1
  rw [MvPowerSeries.subst_add hsub, MvPowerSeries.subst_X hsub]
  ext e
  simp only [Sum.elim_inl, map_add, map_zero]
  set k := e.degree
  have h1 : MvPowerSeries.coeff e (picardLimit R i) =
      -MvPowerSeries.coeff e ((R i).subst (Sum.elim (picardSeq R k) MvPowerSeries.X)) := by
    rw [coeff_picardLimit_eq_seq hR i e (k := k + 1) (by omega)]
    simp [picardSeq]
  have hord := order_subst_sub_subst_ge (b := Sum.elim (picardSeq R k) MvPowerSeries.X) (N := k + 1)
    (hR i) hphi1
    (fun s => by
      cases s with
      | inl j => exact le_trans (by norm_num : (1 : ℕ∞) ≤ 2) (two_le_order_picardSeq hR k j)
      | inr m => exact one_le_order_X m)
    (fun s => by
      cases s with
      | inl j => simpa using order_picardLimit_sub_seq hR k j
      | inr m => simp)
  have h2 : MvPowerSeries.coeff e ((R i).subst (Sum.elim (picardLimit R) MvPowerSeries.X)) =
      MvPowerSeries.coeff e ((R i).subst (Sum.elim (picardSeq R k) MvPowerSeries.X)) :=
    MvPowerSeries.coeff_eq_of_lt_order_sub (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hord)
  rw [h1, h2, neg_add_cancel]

/-- Coefficient of `g * X s` at exponent `e`. -/
private lemma coeff_mul_X_eq {σ : Type*} [DecidableEq σ]
    (g : MvPowerSeries σ ℂ) (s : σ) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (g * MvPowerSeries.X s) =
      if e s = 0 then 0 else MvPowerSeries.coeff (e - Finsupp.single s 1) g := by
  rw [MvPowerSeries.coeff_mul]
  by_cases hes : e s = 0
  · simp only [hes, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [MvPowerSeries.coeff_X]
    split_ifs with hps
    · exfalso
      have hadd := Finset.mem_antidiagonal.mp hp
      have hval := congrArg (fun f : σ →₀ ℕ => f s) hadd
      simp only [add_apply, hps, Finsupp.single_eq_same] at hval
      omega
    · ring
  · simp only [hes, ↓reduceIte]
    have hmem : (e - Finsupp.single s 1, Finsupp.single s 1) ∈ Finset.antidiagonal e := by
      rw [Finset.mem_antidiagonal]
      ext t
      by_cases ht : t = s
      · subst ht; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [add_apply, Finsupp.tsub_apply, Ne.symm ht]
    rw [Finset.sum_eq_single (e - Finsupp.single s 1, Finsupp.single s 1)]
    · simp [MvPowerSeries.coeff_X]
    · intro p hp hne
      rw [MvPowerSeries.coeff_X]
      split_ifs with hps
      · exfalso
        apply hne
        have hadd := Finset.mem_antidiagonal.mp hp
        ext t
        · have hval := congrArg (fun f : σ →₀ ℕ => f t) hadd
          simp only [add_apply, hps] at hval
          simp only [Finsupp.tsub_apply]
          omega
        · exact congrArg (fun f : σ →₀ ℕ => f t) hps
      · ring
    · intro hnot; exact absurd hmem hnot

/-- Explicit division quotient along the `i`-th left coordinate `X (Sum.inl i)`. -/
private noncomputable def divLeftCoord (f : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) (i : Fin 10) :
    MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ :=
  fun d => if ∀ j : Fin 10, j < i → d (Sum.inl j) = 0 then
    MvPowerSeries.coeff (d + Finsupp.single (Sum.inl i) 1) f
  else 0

private lemma coeff_divLeftCoord (f : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) (i : Fin 10)
    (d : Fin 10 ⊕ Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (divLeftCoord f i) =
      if ∀ j : Fin 10, j < i → d (Sum.inl j) = 0 then
        MvPowerSeries.coeff (d + Finsupp.single (Sum.inl i) 1) f
      else 0 := rfl

private lemma constantCoeff_divLeftCoord (f : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) (i : Fin 10) :
    MvPowerSeries.constantCoeff (divLeftCoord f i) =
      MvPowerSeries.coeff (Finsupp.single (Sum.inl i) 1) f := by
  change MvPowerSeries.coeff 0 (divLeftCoord f i) = _
  rw [coeff_divLeftCoord]
  simp

private lemma divLeftCoord_sum_eq {f : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ}
    (hf0 : ∀ d : Fin 10 ⊕ Fin 2 →₀ ℕ, (∀ i : Fin 10, d (Sum.inl i) = 0) →
      MvPowerSeries.coeff d f = 0) :
    ∑ i : Fin 10, divLeftCoord f i * MvPowerSeries.X (Sum.inl i) = f := by
  ext e
  rw [map_sum]
  by_cases hall : ∀ i : Fin 10, e (Sum.inl i) = 0
  · rw [hf0 e hall]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_mul_X_eq]
    simp [hall i]
  · push Not at hall
    let S : Finset (Fin 10) := Finset.univ.filter fun i => e (Sum.inl i) ≠ 0
    have hSne : S.Nonempty := by
      rcases hall with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ : Fin 10 := S.min' hSne
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
    have hi₀_ne : e (Sum.inl i₀) ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_min : ∀ j : Fin 10, j < i₀ → e (Sum.inl j) = 0 := by
      intro j hj
      by_contra hne
      have hjmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      exact not_le_of_gt hj (Finset.min'_le S j hjmem)
    rw [Finset.sum_eq_single i₀]
    · rw [coeff_mul_X_eq]
      simp only [hi₀_ne, ↓reduceIte, coeff_divLeftCoord]
      have hcond : ∀ j : Fin 10, j < i₀ →
          (e - Finsupp.single (Sum.inl i₀ : Fin 10 ⊕ Fin 2) (1 : ℕ)) (Sum.inl j) = 0 := by
        intro j hj
        rw [Finsupp.tsub_apply, Finsupp.single_apply]
        have hne : (Sum.inl j : Fin 10 ⊕ Fin 2) ≠ Sum.inl i₀ := by
          intro h; exact ne_of_lt hj (Sum.inl.inj h)
        simp [hne, hi₀_min j hj]
      split_ifs
      have hcancel : e - Finsupp.single (Sum.inl i₀ : Fin 10 ⊕ Fin 2) (1 : ℕ) +
          Finsupp.single (Sum.inl i₀ : Fin 10 ⊕ Fin 2) (1 : ℕ) = e := by
        ext s
        by_cases hs : s = Sum.inl i₀
        · subst hs; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [add_apply, Finsupp.tsub_apply, Ne.symm hs]
      rw [hcancel]
    · intro i _ hi_ne
      rw [coeff_mul_X_eq]
      by_cases hei : e (Sum.inl i) = 0
      · simp [hei]
      · simp only [hei, ↓reduceIte, coeff_divLeftCoord]
        have hi₀_lt : i₀ < i :=
          lt_of_le_of_ne (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩))
            hi_ne.symm
        have hnot : ¬ ∀ j : Fin 10, j < i →
            (e - Finsupp.single (Sum.inl i : Fin 10 ⊕ Fin 2) (1 : ℕ)) (Sum.inl j) = 0 := by
          intro hcond
          have h0 := hcond i₀ hi₀_lt
          rw [Finsupp.tsub_apply, Finsupp.single_apply] at h0
          have hne' : (Sum.inl i₀ : Fin 10 ⊕ Fin 2) ≠ Sum.inl i := by
            intro h; exact hi_ne (Sum.inl.inj h).symm
          simp only [hne', ↓reduceIte, tsub_zero] at h0
          exact hi₀_ne h0
        simp only [hnot, ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot

/-- Canonical inclusion `ℂ[[η]] →ₐ[ℂ] ℂ[[W, η]]`. -/
private noncomputable def inclRightAlgHom :
    MvPowerSeries (Fin 2) ℂ →ₐ[ℂ] MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ :=
  MvPowerSeries.substAlgHom (a := fun m : Fin 2 =>
      (MvPowerSeries.X (Sum.inr m) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ))
    (hasSubst_of_one_le_order fun m => one_le_order_X (Sum.inr m))

/-- Canonical zero-projection `ℂ[[W, η]] →ₐ[ℂ] ℂ[[η]]` setting `W = 0`. -/
private noncomputable def projZeroAlgHom :
    MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ :=
  MvPowerSeries.substAlgHom (a := Sum.elim (fun _ : Fin 10 => (0 : MvPowerSeries (Fin 2) ℂ))
      (MvPowerSeries.X (R := ℂ)))
    (hasSubst_of_one_le_order (a := Sum.elim (fun _ : Fin 10 => (0 : MvPowerSeries (Fin 2) ℂ))
      (MvPowerSeries.X (R := ℂ))) fun s => by
      cases s with
      | inl _ => simp
      | inr m => exact one_le_order_X m)

private lemma projZero_comp_inclRight :
    projZeroAlgHom.comp inclRightAlgHom = AlgHom.id ℂ (MvPowerSeries (Fin 2) ℂ) := by
  have h1 : MvPowerSeries.HasSubst (fun m : Fin 2 =>
      (MvPowerSeries.X (Sum.inr m) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ)) :=
    hasSubst_of_one_le_order fun m => one_le_order_X (Sum.inr m)
  have h2 : MvPowerSeries.HasSubst (Sum.elim (fun _ : Fin 10 => (0 : MvPowerSeries (Fin 2) ℂ))
      (MvPowerSeries.X (R := ℂ))) :=
    hasSubst_of_one_le_order (a := Sum.elim (fun _ : Fin 10 => (0 : MvPowerSeries (Fin 2) ℂ))
      (MvPowerSeries.X (R := ℂ))) fun s => by
      cases s with
      | inl _ => simp
      | inr m => exact one_le_order_X m
  refine AlgHom.ext fun f => ?_
  simp only [AlgHom.comp_apply, AlgHom.id_apply, projZeroAlgHom, inclRightAlgHom,
    MvPowerSeries.substAlgHom_apply]
  rw [MvPowerSeries.subst_comp_subst_apply h1 h2 f]
  have heq : (fun m : Fin 2 =>
      MvPowerSeries.subst (Sum.elim (fun _ : Fin 10 => (0 : MvPowerSeries (Fin 2) ℂ))
        (MvPowerSeries.X (R := ℂ)))
        (MvPowerSeries.X (Sum.inr m) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ)) = MvPowerSeries.X := by
    funext m
    rw [MvPowerSeries.subst_X h2]
    rfl
  rw [heq, MvPowerSeries.subst_self, id_eq]

private lemma coeff_projZero_eq (g : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) (d : Fin 10 ⊕ Fin 2 →₀ ℕ)
    (hd : ∀ i : Fin 10, d (Sum.inl i) = 0) :
    MvPowerSeries.coeff (Finsupp.comapDomain Sum.inr d (fun _ _ _ _ h => Sum.inr.inj h))
      (projZeroAlgHom g) = MvPowerSeries.coeff d g := by
  let sub0 : Fin 10 ⊕ Fin 2 → MvPowerSeries (Fin 2) ℂ :=
    Sum.elim (fun _ => 0) MvPowerSeries.X
  have h2 : MvPowerSeries.HasSubst sub0 :=
    hasSubst_of_one_le_order (a := sub0) fun s => by
      cases s with
      | inl _ => simp [sub0]
      | inr m => exact one_le_order_X m
  set e : Fin 2 →₀ ℕ := Finsupp.comapDomain Sum.inr d (fun _ _ _ _ h => Sum.inr.inj h)
  have hpg : projZeroAlgHom g = MvPowerSeries.subst sub0 g := by
    unfold projZeroAlgHom
    rw [MvPowerSeries.substAlgHom_apply]
  rw [hpg, MvPowerSeries.coeff_subst h2]
  have hterm : ∀ n : Fin 10 ⊕ Fin 2 →₀ ℕ,
      MvPowerSeries.coeff n g * MvPowerSeries.coeff e
        (n.prod fun s k => (sub0 s) ^ k) =
      if n = d then MvPowerSeries.coeff d g else 0 := by
    intro n
    by_cases hn_left : ∀ i : Fin 10, n (Sum.inl i) = 0
    · have hprod : n.prod (fun s k => (sub0 s) ^ k) =
          MvPowerSeries.monomial (Finsupp.comapDomain Sum.inr n
            (fun _ _ _ _ h => Sum.inr.inj h)) (1 : ℂ) := by
        rw [Finsupp.prod]
        have hsub : n.support ⊆ Finset.univ.image Sum.inr := by
          intro s hs
          cases s with
          | inl i =>
            exfalso; exact (Finsupp.mem_support_iff.mp hs) (hn_left i)
          | inr m => exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩
        have hprod_eq : ∏ s ∈ n.support, (sub0 s) ^ n s =
            ∏ m : Fin 2, (MvPowerSeries.X m : MvPowerSeries (Fin 2) ℂ) ^ n (Sum.inr m) := by
          rw [Finset.prod_subset hsub]
          · rw [Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]
            rfl
          · intro s _ hs
            have h0 : n s = 0 := Finsupp.notMem_support_iff.mp hs
            rw [h0, pow_zero]
        rw [hprod_eq]
        have hmon : ∀ (a : Fin 2 →₀ ℕ),
            ∏ m : Fin 2, (MvPowerSeries.X m : MvPowerSeries (Fin 2) ℂ) ^ a m =
            MvPowerSeries.monomial a (1 : ℂ) := by
          intro a
          rw [Fin.prod_univ_two]
          have hpow : ∀ (m : Fin 2) (k : ℕ),
              (MvPowerSeries.X m : MvPowerSeries (Fin 2) ℂ) ^ k =
              MvPowerSeries.monomial (Finsupp.single m k) (1 : ℂ) := by
            intro m k
            induction k with
            | zero => simp [MvPowerSeries.monomial_zero_eq_C_apply]
            | succ k ih =>
              rw [pow_succ, ih, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one,
                ← Finsupp.single_add]
          rw [hpow 0, hpow 1, MvPowerSeries.monomial_mul_monomial, mul_one]
          have hsupp : Finsupp.single (0 : Fin 2) (a 0) + Finsupp.single (1 : Fin 2) (a 1) = a := by
            ext m; fin_cases m <;> simp
          rw [hsupp]
        exact hmon (Finsupp.comapDomain Sum.inr n (fun _ _ _ _ h => Sum.inr.inj h))
      rw [hprod, MvPowerSeries.coeff_monomial]
      split_ifs with heq hnd hnd
      · subst hnd; simp
      · exfalso; apply hnd
        ext s; cases s with
        | inl i => rw [hn_left i, hd i]
        | inr m => exact (congrArg (fun f : Fin 2 →₀ ℕ => f m) heq).symm
      · exfalso; apply heq; subst hnd; rfl
      · simp
    · push Not at hn_left
      rcases hn_left with ⟨i, hi⟩
      have hprod0 : n.prod (fun s k => (sub0 s) ^ k) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) ?_
        simp [sub0, zero_pow hi]
      have hnd : n ≠ d := fun h => hi (h ▸ hd i)
      rw [hprod0, map_zero, mul_zero]
      simp [hnd]
  simp only [smul_eq_mul]
  rw [finsum_congr hterm]
  have hsingle := finsum_eq_single (f := fun x : Fin 10 ⊕ Fin 2 →₀ ℕ =>
      if x = d then MvPowerSeries.coeff d g else 0) d (fun n hne => by simp [hne])
  simpa using hsingle

/-- Shear automorphism `Ψ : ℂ[[W, η]] ≃ₐ[ℂ] ℂ[[W, η]]` sending `W_i ↦ W_i + ι(φ_i)` and `η_m ↦ η_m`. -/
private noncomputable def shearAlgEquiv (φ : Fin 10 → MvPowerSeries (Fin 2) ℂ)
    (hφ : ∀ i, (2 : ℕ∞) ≤ (φ i).order) :
    MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ ≃ₐ[ℂ] MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ := by
  let fwd : Fin 10 ⊕ Fin 2 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ :=
    Sum.elim (fun i => MvPowerSeries.X (Sum.inl i) + inclRightAlgHom (φ i))
      (fun m => MvPowerSeries.X (Sum.inr m))
  let bwd : Fin 10 ⊕ Fin 2 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ :=
    Sum.elim (fun i => MvPowerSeries.X (Sum.inl i) - inclRightAlgHom (φ i))
      (fun m => MvPowerSeries.X (Sum.inr m))
  have hincl_ord : ∀ i, (2 : ℕ∞) ≤ (inclRightAlgHom (φ i)).order := fun i => by
    rw [inclRightAlgHom, MvPowerSeries.substAlgHom_apply]
    exact nat_le_order_subst (hφ i) fun m => one_le_order_X (Sum.inr m)
  have hfwd_ord : ∀ s, (1 : ℕ∞) ≤ (fwd s).order := by
    intro s; cases s with
    | inl i =>
      exact nat_le_order_add (one_le_order_X (Sum.inl i))
        (le_trans (by norm_num : (1 : ℕ∞) ≤ 2) (hincl_ord i))
    | inr m => exact one_le_order_X (Sum.inr m)
  have hbwd_ord : ∀ s, (1 : ℕ∞) ≤ (bwd s).order := by
    intro s; cases s with
    | inl i =>
      exact nat_le_order_sub (one_le_order_X (Sum.inl i))
        (le_trans (by norm_num : (1 : ℕ∞) ≤ 2) (hincl_ord i))
    | inr m => exact one_le_order_X (Sum.inr m)
  have hfwd := hasSubst_of_one_le_order hfwd_ord
  have hbwd := hasSubst_of_one_le_order hbwd_ord
  have hincl_sub : MvPowerSeries.HasSubst (fun m : Fin 2 =>
      (MvPowerSeries.X (Sum.inr m) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ)) :=
    hasSubst_of_one_le_order fun m => one_le_order_X (Sum.inr m)
  have hfix_fwd : ∀ p : MvPowerSeries (Fin 2) ℂ,
      MvPowerSeries.substAlgHom hfwd (inclRightAlgHom p) = inclRightAlgHom p := by
    intro p
    simp only [inclRightAlgHom, MvPowerSeries.substAlgHom_apply]
    rw [MvPowerSeries.subst_comp_subst_apply hincl_sub hfwd p]
    congr 1; funext m; rw [MvPowerSeries.subst_X hfwd]; rfl
  have hfix_bwd : ∀ p : MvPowerSeries (Fin 2) ℂ,
      MvPowerSeries.substAlgHom hbwd (inclRightAlgHom p) = inclRightAlgHom p := by
    intro p
    simp only [inclRightAlgHom, MvPowerSeries.substAlgHom_apply]
    rw [MvPowerSeries.subst_comp_subst_apply hincl_sub hbwd p]
    congr 1; funext m; rw [MvPowerSeries.subst_X hbwd]; rfl
  refine AlgEquiv.ofAlgHom (MvPowerSeries.substAlgHom hfwd) (MvPowerSeries.substAlgHom hbwd) ?_ ?_
  · refine AlgHom.ext fun f => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPowerSeries.substAlgHom_apply]
    rw [MvPowerSeries.subst_comp_subst_apply hbwd hfwd f]
    have heq : (fun s => MvPowerSeries.subst fwd (bwd s)) = MvPowerSeries.X := by
      funext s; cases s with
      | inl i =>
        simp only [bwd, Sum.elim_inl, MvPowerSeries.subst_sub hfwd, MvPowerSeries.subst_X hfwd]
        dsimp only [fwd, Sum.elim_inl]
        rw [← MvPowerSeries.substAlgHom_apply hfwd, hfix_fwd]; ring
      | inr m =>
        simp only [bwd, Sum.elim_inr, MvPowerSeries.subst_X hfwd]; rfl
    rw [heq, MvPowerSeries.subst_self, id_eq]
  · refine AlgHom.ext fun f => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPowerSeries.substAlgHom_apply]
    rw [MvPowerSeries.subst_comp_subst_apply hfwd hbwd f]
    have heq : (fun s => MvPowerSeries.subst bwd (fwd s)) = MvPowerSeries.X := by
      funext s; cases s with
      | inl i =>
        simp only [fwd, Sum.elim_inl, MvPowerSeries.subst_add hbwd, MvPowerSeries.subst_X hbwd]
        dsimp only [bwd, Sum.elim_inl]
        rw [← MvPowerSeries.substAlgHom_apply hbwd, hfix_bwd]; ring
      | inr m =>
        simp only [fwd, Sum.elim_inr, MvPowerSeries.subst_X hbwd]; rfl
    rw [heq, MvPowerSeries.subst_self, id_eq]

/-- General formal elimination theorem: given 10 regular series `H_i = W_i + R_i` with
    `order(R_i) ≥ 2` and 2 auxiliary series `G_m`, substituting the Picard solution `φ` yields
    a `ℂ`-algebra isomorphism
    `ℂ[[W, η]] / (H, G) ≃ₐ[ℂ] ℂ[[η]] / (F)` where `F_m = G_m(φ(η), η)`. -/
private noncomputable def formal_elimination_equiv
    (R : Fin 10 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ)
    (hR : ∀ i, (2 : ℕ∞) ≤ (R i).order)
    (G : Fin 2 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) :
    (MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ ⧸
      Ideal.span (Set.range (fun i : Fin 10 => MvPowerSeries.X (Sum.inl i) + R i) ∪
                  Set.range G)) ≃ₐ[ℂ]
    (MvPowerSeries (Fin 2) ℂ ⧸
      Ideal.span (Set.range fun m : Fin 2 =>
        (G m).subst (Sum.elim (picardLimit R) MvPowerSeries.X))) := by
  let φ := picardLimit R
  have hφ : ∀ i, (2 : ℕ∞) ≤ (φ i).order := two_le_order_picardLimit hR
  let Ψ := shearAlgEquiv φ hφ
  let H : Fin 10 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ := fun i => MvPowerSeries.X (Sum.inl i) + R i
  let H' : Fin 10 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ := fun i => Ψ (H i)
  let G' : Fin 2 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ := fun m => Ψ (G m)
  let F : Fin 2 → MvPowerSeries (Fin 2) ℂ := fun m =>
    (G m).subst (Sum.elim φ MvPowerSeries.X)
  -- Key composition identity: projZeroAlgHom (Ψ f) = f.subst (Sum.elim φ X)
  have hincl_ord : ∀ i, (2 : ℕ∞) ≤ (inclRightAlgHom (φ i)).order := fun i => by
    rw [inclRightAlgHom, MvPowerSeries.substAlgHom_apply]
    exact nat_le_order_subst (hφ i) fun m => one_le_order_X (Sum.inr m)
  have hfwd_ord : ∀ s, (1 : ℕ∞) ≤ (Sum.elim
      (fun i => MvPowerSeries.X (Sum.inl i) + inclRightAlgHom (φ i))
      (fun m => MvPowerSeries.X (Sum.inr m)) s).order := by
    intro s; cases s with
    | inl i =>
      exact nat_le_order_add (one_le_order_X (Sum.inl i))
        (le_trans (by norm_num : (1 : ℕ∞) ≤ 2) (hincl_ord i))
    | inr m => exact one_le_order_X (Sum.inr m)
  have hfwd := hasSubst_of_one_le_order hfwd_ord
  have hproj_sub : MvPowerSeries.HasSubst (Sum.elim (fun _ : Fin 10 => (0 : MvPowerSeries (Fin 2) ℂ))
      (MvPowerSeries.X (R := ℂ))) :=
    hasSubst_of_one_le_order (a := Sum.elim (fun _ : Fin 10 => (0 : MvPowerSeries (Fin 2) ℂ))
      (MvPowerSeries.X (R := ℂ))) fun s => by
      cases s with
      | inl _ => simp
      | inr m => exact one_le_order_X m
  have hproj_Ψ : ∀ f : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ,
      projZeroAlgHom (Ψ f) = f.subst (Sum.elim φ MvPowerSeries.X) := by
    intro f
    change projZeroAlgHom (MvPowerSeries.substAlgHom hfwd f) = _
    simp only [projZeroAlgHom, MvPowerSeries.substAlgHom_apply]
    rw [MvPowerSeries.subst_comp_subst_apply hfwd hproj_sub f]
    congr 1; funext s; cases s with
    | inl i =>
      simp only [Sum.elim_inl, MvPowerSeries.subst_add hproj_sub, MvPowerSeries.subst_X hproj_sub,
        zero_add]
      simpa [projZeroAlgHom, MvPowerSeries.substAlgHom_apply] using
        AlgHom.congr_fun projZero_comp_inclRight (φ i)
    | inr m =>
      simp only [Sum.elim_inr, MvPowerSeries.subst_X hproj_sub]
  -- Every H' i vanishes when W = 0
  have hH'_zero : ∀ i d, (∀ j : Fin 10, d (Sum.inl j) = 0) → MvPowerSeries.coeff d (H' i) = 0 := by
    intro i d hd
    rw [← coeff_projZero_eq (H' i) d hd, hproj_Ψ (H i), picardLimit_solves hR i, map_zero]
  -- Define 10×10 matrix A with H' k = ∑ i, A k i * X (inl i)
  let A : Matrix (Fin 10) (Fin 10) (MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) :=
    fun k i => divLeftCoord (H' k) i
  have hH'_eq : ∀ k : Fin 10, H' k = ∑ i : Fin 10, A k i * MvPowerSeries.X (Sum.inl i) :=
    fun k => (divLeftCoord_sum_eq (hH'_zero k)).symm
  -- Constant term matrix A.map constantCoeff = 1
  have hA_const : (MvPowerSeries.constantCoeff (σ := Fin 10 ⊕ Fin 2) (R := ℂ)).mapMatrix A = 1 := by
    ext k i
    change MvPowerSeries.constantCoeff (divLeftCoord (H' k) i) = if k = i then 1 else 0
    rw [constantCoeff_divLeftCoord]
    have hH'_decomp : H' k - MvPowerSeries.X (Sum.inl k) =
        inclRightAlgHom (φ k) + (R k).subst (Sum.elim
          (fun j => MvPowerSeries.X (Sum.inl j) + inclRightAlgHom (φ j))
          (fun m => MvPowerSeries.X (Sum.inr m))) := by
      change MvPowerSeries.substAlgHom hfwd (MvPowerSeries.X (Sum.inl k) + R k) -
        MvPowerSeries.X (Sum.inl k) = _
      rw [map_add, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_apply]
      simp only [Sum.elim_inl]
      ring
    have hord2 : (2 : ℕ∞) ≤ (H' k - MvPowerSeries.X (Sum.inl k)).order := by
      rw [hH'_decomp]
      exact nat_le_order_add (hincl_ord k) (nat_le_order_subst (hR k) hfwd_ord)
    have hdeg1 : (Finsupp.single (Sum.inl i : Fin 10 ⊕ Fin 2) 1).degree < 2 := by
      rw [Finsupp.degree_single]; decide
    have hdiff0 := coeff_eq_zero_of_nat_le_order hord2 hdeg1
    rw [map_sub, sub_eq_zero] at hdiff0
    rw [hdiff0, MvPowerSeries.coeff_X]
    by_cases hki : k = i
    · subst hki; simp
    · have hne : Finsupp.single (Sum.inl i : Fin 10 ⊕ Fin 2) 1 ≠
          Finsupp.single (Sum.inl k : Fin 10 ⊕ Fin 2) 1 := by
        intro h
        have := congrArg (fun f : Fin 10 ⊕ Fin 2 →₀ ℕ => f (Sum.inl i)) h
        simp only [Finsupp.single_eq_same] at this
        have hne' : (Sum.inl i : Fin 10 ⊕ Fin 2) ≠ Sum.inl k := fun h' => hki (Sum.inl.inj h').symm
        simp only [Finsupp.single_apply, hne', ↓reduceIte] at this
        omega
      simp [hki, hne]
  -- Hence det A is a unit, so every X (inl j) lies in Ideal.span (range H')
  have hdet_unit : IsUnit A.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have hmap := RingHom.map_det (MvPowerSeries.constantCoeff (σ := Fin 10 ⊕ Fin 2) (R := ℂ)) A
    rw [hmap, hA_const, Matrix.det_one]
    exact isUnit_one
  let I' : Ideal (MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) :=
    Ideal.span (Set.range H' ∪ Set.range G')
  have hX_mem : ∀ j : Fin 10, MvPowerSeries.X (Sum.inl j) ∈ I' := by
    intro j
    have hadj := Matrix.adjugate_mul A
    have hlin : A.det * MvPowerSeries.X (Sum.inl j) =
        ∑ k : Fin 10, A.adjugate j k * H' k := by
      simp_rw [hH'_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ i : Fin 10,
          ∑ k : Fin 10, A.adjugate j k * (A k i * MvPowerSeries.X (Sum.inl i)) =
          (if j = i then A.det else 0) * MvPowerSeries.X (Sum.inl i) := by
        intro i
        have hmul : ∑ k : Fin 10, A.adjugate j k * (A k i * MvPowerSeries.X (Sum.inl i)) =
            (∑ k : Fin 10, A.adjugate j k * A k i) * MvPowerSeries.X (Sum.inl i) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hmul, ← Matrix.mul_apply, hadj, Matrix.smul_apply, Matrix.one_apply]
        split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hdet_mem : A.det * MvPowerSeries.X (Sum.inl j) ∈ I' := by
      rw [hlin]
      refine Ideal.sum_mem I' fun k _ => Ideal.mul_mem_left I' _ ?_
      exact Ideal.subset_span (Or.inl ⟨k, rfl⟩)
    rcases hdet_unit with ⟨u, hu⟩
    have hmul' := Ideal.mul_mem_left I' (↑u⁻¹ : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) hdet_mem
    rwa [← hu, ← mul_assoc, Units.inv_mul, one_mul] at hmul'
  -- Every g satisfies g - inclRightAlgHom (projZeroAlgHom g) ∈ I'
  have hsub_mem : ∀ g : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ,
      g - inclRightAlgHom (projZeroAlgHom g) ∈ I' := by
    intro g
    have h0 : ∀ d : Fin 10 ⊕ Fin 2 →₀ ℕ, (∀ i : Fin 10, d (Sum.inl i) = 0) →
        MvPowerSeries.coeff d (g - inclRightAlgHom (projZeroAlgHom g)) = 0 := by
      intro d hd
      rw [← coeff_projZero_eq _ d hd, map_sub]
      have hfix := AlgHom.congr_fun projZero_comp_inclRight (projZeroAlgHom g)
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at hfix
      rw [hfix, sub_self, map_zero]
    rw [← divLeftCoord_sum_eq h0]
    exact Ideal.sum_mem I' fun i _ => Ideal.mul_mem_left I' _ (hX_mem i)
  -- Quotient equivalence after shear: ℂ[[W, η]] / I' ≃ₐ[ℂ] ℂ[[η]] / span (range F)
  let J : Ideal (MvPowerSeries (Fin 2) ℂ) := Ideal.span (Set.range F)
  have hfwd_ker : ∀ g ∈ I', ((Ideal.Quotient.mkₐ ℂ J).comp projZeroAlgHom) g = 0 := by
    intro g hg
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hg
    rintro x (⟨i, rfl⟩ | ⟨m, rfl⟩)
    · dsimp only [AlgHom.comp_apply, H', H]
      rw [hproj_Ψ, picardLimit_solves hR i, map_zero]
    · simp only [AlgHom.comp_apply, G', hproj_Ψ (G m), Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨m, rfl⟩
  have hbwd_ker : ∀ p ∈ J, ((Ideal.Quotient.mkₐ ℂ I').comp inclRightAlgHom) p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
    rintro _ ⟨m, rfl⟩
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    have hGm : G' m ∈ I' := Ideal.subset_span (Or.inr ⟨m, rfl⟩)
    have hdiff : G' m - inclRightAlgHom (projZeroAlgHom (G' m)) ∈ I' := hsub_mem (G' m)
    have hprojG : projZeroAlgHom (G' m) = F m := hproj_Ψ (G m)
    rw [hprojG] at hdiff
    have heq : inclRightAlgHom (F m) = G' m - (G' m - inclRightAlgHom (F m)) := by ring
    rw [heq]
    exact I'.sub_mem hGm hdiff
  let toQuot : (MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ ⧸ I') →ₐ[ℂ] (MvPowerSeries (Fin 2) ℂ ⧸ J) :=
    Ideal.Quotient.liftₐ I' ((Ideal.Quotient.mkₐ ℂ J).comp projZeroAlgHom) hfwd_ker
  let ofQuot : (MvPowerSeries (Fin 2) ℂ ⧸ J) →ₐ[ℂ] (MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ ⧸ I') :=
    Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ ℂ I').comp inclRightAlgHom) hbwd_ker
  have hcomp_lr : toQuot.comp ofQuot = AlgHom.id ℂ _ := by
    refine Ideal.Quotient.algHom_ext ℂ ?_
    ext p
    simp only [AlgHom.comp_apply, AlgHom.id_apply, ofQuot, toQuot]
    rw [show (Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ ℂ I').comp inclRightAlgHom) hbwd_ker)
        (Ideal.Quotient.mkₐ ℂ J p) = Ideal.Quotient.mkₐ ℂ I' (inclRightAlgHom p) from
        AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp J _ hbwd_ker) p]
    rw [show (Ideal.Quotient.liftₐ I' ((Ideal.Quotient.mkₐ ℂ J).comp projZeroAlgHom) hfwd_ker)
        (Ideal.Quotient.mkₐ ℂ I' (inclRightAlgHom p)) =
        Ideal.Quotient.mkₐ ℂ J (projZeroAlgHom (inclRightAlgHom p)) from
        AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I' _ hfwd_ker) (inclRightAlgHom p)]
    have hfix := AlgHom.congr_fun projZero_comp_inclRight p
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at hfix
    rw [hfix]
  have hcomp_rl : ofQuot.comp toQuot = AlgHom.id ℂ _ := by
    refine Ideal.Quotient.algHom_ext ℂ ?_
    ext g
    simp only [AlgHom.comp_apply, AlgHom.id_apply, ofQuot, toQuot]
    rw [show (Ideal.Quotient.liftₐ I' ((Ideal.Quotient.mkₐ ℂ J).comp projZeroAlgHom) hfwd_ker)
        (Ideal.Quotient.mkₐ ℂ I' g) = Ideal.Quotient.mkₐ ℂ J (projZeroAlgHom g) from
        AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I' _ hfwd_ker) g]
    rw [show (Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ ℂ I').comp inclRightAlgHom) hbwd_ker)
        (Ideal.Quotient.mkₐ ℂ J (projZeroAlgHom g)) =
        Ideal.Quotient.mkₐ ℂ I' (inclRightAlgHom (projZeroAlgHom g)) from
        AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp J _ hbwd_ker) (projZeroAlgHom g)]
    simp only [Ideal.Quotient.mkₐ_eq_mk]
    rw [Ideal.Quotient.eq]
    have := I'.neg_mem (hsub_mem g)
    simpa [sub_eq_add_neg, add_comm] using this
  let e2 : (MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ ⧸ I') ≃ₐ[ℂ] (MvPowerSeries (Fin 2) ℂ ⧸ J) :=
    AlgEquiv.ofAlgHom toQuot ofQuot hcomp_lr hcomp_rl
  -- Glue with the shear isomorphism Ψ
  let I : Ideal (MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) :=
    Ideal.span (Set.range H ∪ Set.range G)
  have hmapI : I' = I.map (Ψ : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ →+* MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) := by
    simp only [I, I', Ideal.map_span, Set.image_union, ← Set.range_comp]
    rfl
  exact (Ideal.quotientEquivAlg I I' Ψ hmapI).trans e2

end FormalElimination

/-! ## Section 2: Universal Cyclic-13 Ratio Expansions in Any `ℂ`-Algebra -/

section UniversalCyclicExpansion

/-- One-line quadratic remainder identity: if `(1 + a) * u = 1`, then
    `(1 + b) * u = 1 + (b - a) + (a^2 - b * a) * u`. -/
private lemma ratio_quad_identity {A : Type*} [CommRing A] {a b u : A}
    (hu : (1 + a) * u = 1) :
    (1 + b) * u = 1 + (b - a) + (a ^ 2 - b * a) * u := by
  calc (1 + b) * u
      = (1 + (b - a)) * ((1 + a) * u) + (a ^ 2 - b * a) * u := by ring
    _ = (1 + (b - a)) * 1 + (a ^ 2 - b * a) * u := by rw [hu]
    _ = 1 + (b - a) + (a ^ 2 - b * a) * u := by ring

/-- One-line cubic remainder identity: if `(1 + a) * u = 1`, then
    `(1 + b) * u = 1 + (b - a) + (a^2 - b * a) + (b * a^2 - a^3) * u`. -/
private lemma ratio_cubic_identity {A : Type*} [CommRing A] {a b u : A}
    (hu : (1 + a) * u = 1) :
    (1 + b) * u = 1 + (b - a) + (a ^ 2 - b * a) + (b * a ^ 2 - a ^ 3) * u := by
  calc (1 + b) * u
      = (1 + (b - a) + (a ^ 2 - b * a)) * ((1 + a) * u) + (b * a ^ 2 - a ^ 3) * u := by ring
    _ = (1 + (b - a) + (a ^ 2 - b * a)) * 1 + (b * a ^ 2 - a ^ 3) * u := by rw [hu]
    _ = 1 + (b - a) + (a ^ 2 - b * a) + (b * a ^ 2 - a ^ 3) * u := by ring

/-- Reindexing identity: for any `f : Fin 13 → A` with `f 0 = 0`,
    `∑ j : Fin 13, (x (j + s+1) / x j) • (f (j + s+1) - f j) = ∑ k : Fin 12, J_{s,k} • f (k+1)`. -/
private lemma sum_weighted_diff_eq_logJacobian {A : Type*} [CommRing A] [Algebra ℂ A]
    (x : Fin 13 → ℂ) (s : Fin 12) (f : Fin 13 → A) (hf0 : f 0 = 0) :
    ∑ j : Fin 13, algebraMap ℂ A (x (j + s.succ) / x j) * (f (j + s.succ) - f j) =
      ∑ k : Fin 12, algebraMap ℂ A (logJacobian x s k) * f k.succ := by
  have hsplit : ∑ j : Fin 13, algebraMap ℂ A (x (j + s.succ) / x j) * (f (j + s.succ) - f j) =
      (∑ j : Fin 13, algebraMap ℂ A (x (j + s.succ) / x j) * f (j + s.succ)) -
      (∑ j : Fin 13, algebraMap ℂ A (x (j + s.succ) / x j) * f j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  have hreindex : ∑ j : Fin 13, algebraMap ℂ A (x (j + s.succ) / x j) * f (j + s.succ) =
      ∑ k : Fin 13, algebraMap ℂ A (x k / x (k - s.succ)) * f k := by
    refine Fintype.sum_equiv (Equiv.addRight s.succ) _ _ fun j => ?_
    simp [add_sub_cancel_right]
  rw [hreindex, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
  simp only [hf0, mul_zero, sub_self, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [logJacobian, map_sub]
  ring

/-- Universal quadratic expansion of the cyclic-13 sum in any commutative `ℂ`-algebra `A`. -/
private lemma cyclicSum_quad_decomp {A : Type*} [CommRing A] [Algebra ℂ A]
    {α : ℂ} (hα : Polynomial.eval α f13Complex = 0)
    (ξ u : Fin 13 → A) (hξ0 : ξ 0 = 0) (hu : ∀ j, (1 + ξ j) * u j = 1) (s : Fin 12) :
    ∑ j : Fin 13, algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) *
        ((1 + ξ (j + s.succ)) * u j) =
      (∑ k : Fin 12, algebraMap ℂ A (logJacobian (pointX α) s k) * ξ k.succ) +
      ∑ j : Fin 13, algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) *
        ((ξ j ^ 2 - ξ (j + s.succ) * ξ j) * u j) := by
  have hterm : ∀ j : Fin 13,
      algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) * ((1 + ξ (j + s.succ)) * u j) =
      algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) +
      algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) * (ξ (j + s.succ) - ξ j) +
      algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) *
        ((ξ j ^ 2 - ξ (j + s.succ) * ξ j) * u j) := by
    intro j
    rw [ratio_quad_identity (hu j)]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hconst : ∑ j : Fin 13, algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) = 0 := by
    rw [← map_sum]
    have hc0 := cyclicSystem_pointZ_eq_zero hα s
    simpa [cyclicSystem, cyclicF, extendOne_pointZ] using congrArg (algebraMap ℂ A) hc0
  rw [hconst, zero_add, sum_weighted_diff_eq_logJacobian (pointX α) s ξ hξ0]

/-- Universal left-kernel contraction identity in any commutative `ℂ`-algebra `A`:
    both the linear term and the `-(1/2) J ξ²` part vanish identically against `L ∈ ker(Jᵀ)`,
    leaving `(1/2) ∑ L_s ∑ (x_{j+s+1}/x_j) (ξ_{j+s+1} - ξ_j)²` plus the cubic remainder! -/
private lemma leftKernel_cyclicSum_cubic_decomp {A : Type*} [CommRing A] [Algebra ℂ A]
    {α : ℂ} (hα : Polynomial.eval α f13Complex = 0)
    (L : Fin 12 → ℂ) (hL : L ᵥ* logJacobian (pointX α) = 0)
    (ξ u : Fin 13 → A) (hξ0 : ξ 0 = 0) (hu : ∀ j, (1 + ξ j) * u j = 1) :
    ∑ s : Fin 12, algebraMap ℂ A (L s) *
      (∑ j : Fin 13, algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) *
        ((1 + ξ (j + s.succ)) * u j)) =
      algebraMap ℂ A (1 / 2 : ℂ) *
        (∑ s : Fin 12, algebraMap ℂ A (L s) *
          ∑ j : Fin 13, algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) *
            (ξ (j + s.succ) - ξ j) ^ 2) +
      ∑ s : Fin 12, algebraMap ℂ A (L s) *
        ∑ j : Fin 13, algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) *
          ((ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j) := by
  have hsingle : ∀ s : Fin 12,
      ∑ j : Fin 13, algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) *
        ((1 + ξ (j + s.succ)) * u j) =
      (∑ k : Fin 12, algebraMap ℂ A (logJacobian (pointX α) s k) * ξ k.succ) -
      algebraMap ℂ A (1 / 2 : ℂ) *
        (∑ k : Fin 12, algebraMap ℂ A (logJacobian (pointX α) s k) * (ξ k.succ) ^ 2) +
      algebraMap ℂ A (1 / 2 : ℂ) *
        (∑ j : Fin 13, algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) *
          (ξ (j + s.succ) - ξ j) ^ 2) +
      ∑ j : Fin 13, algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) *
        ((ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j) := by
    intro s
    have hterm : ∀ j : Fin 13,
        algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) * ((1 + ξ (j + s.succ)) * u j) =
        algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) +
        algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) * (ξ (j + s.succ) - ξ j) -
        algebraMap ℂ A (1 / 2 : ℂ) *
          (algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) *
            (ξ (j + s.succ) ^ 2 - ξ j ^ 2)) +
        algebraMap ℂ A (1 / 2 : ℂ) *
          (algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) *
            (ξ (j + s.succ) - ξ j) ^ 2) +
        algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) *
          ((ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j) := by
      intro j
      rw [ratio_cubic_identity (hu j)]
      have hhalf : algebraMap ℂ A (1 / 2 : ℂ) + algebraMap ℂ A (1 / 2 : ℂ) = 1 := by
        rw [← map_add]; norm_num
      have hquad : ξ j ^ 2 - ξ (j + s.succ) * ξ j =
          algebraMap ℂ A (1 / 2 : ℂ) * (ξ (j + s.succ) - ξ j) ^ 2 -
          algebraMap ℂ A (1 / 2 : ℂ) * (ξ (j + s.succ) ^ 2 - ξ j ^ 2) := by
        have : (algebraMap ℂ A (1 / 2 : ℂ) + algebraMap ℂ A (1 / 2 : ℂ)) *
            (ξ j ^ 2 - ξ (j + s.succ) * ξ j) =
            algebraMap ℂ A (1 / 2 : ℂ) * (ξ (j + s.succ) - ξ j) ^ 2 -
            algebraMap ℂ A (1 / 2 : ℂ) * (ξ (j + s.succ) ^ 2 - ξ j ^ 2) := by ring
        rwa [hhalf, one_mul] at this
      calc algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) *
            (1 + (ξ (j + s.succ) - ξ j) + (ξ j ^ 2 - ξ (j + s.succ) * ξ j) +
              (ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j)
          = algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) *
            (1 + (ξ (j + s.succ) - ξ j) +
              (algebraMap ℂ A (1 / 2 : ℂ) * (ξ (j + s.succ) - ξ j) ^ 2 -
               algebraMap ℂ A (1 / 2 : ℂ) * (ξ (j + s.succ) ^ 2 - ξ j ^ 2)) +
              (ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j) := by rw [hquad]
        _ = _ := by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    have hconst : ∑ j : Fin 13, algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) = 0 := by
      rw [← map_sum]
      have hc0 := cyclicSystem_pointZ_eq_zero hα s
      simpa [cyclicSystem, cyclicF, extendOne_pointZ] using congrArg (algebraMap ℂ A) hc0
    rw [hconst, zero_add,
      sum_weighted_diff_eq_logJacobian (pointX α) s ξ hξ0,
      sum_weighted_diff_eq_logJacobian (pointX α) s (fun j => ξ j ^ 2) (by simp [hξ0])]
  have hkill : ∀ g : Fin 12 → A,
      ∑ s : Fin 12, algebraMap ℂ A (L s) *
        (∑ k : Fin 12, algebraMap ℂ A (logJacobian (pointX α) s k) * g k) = 0 := by
    intro g
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hfactor : ∑ s : Fin 12, algebraMap ℂ A (L s) *
        (algebraMap ℂ A (logJacobian (pointX α) s k) * g k) =
        algebraMap ℂ A (∑ s : Fin 12, L s * logJacobian (pointX α) s k) * g k := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by rw [map_mul]; ring
    rw [hfactor]
    have hLk : ∑ s : Fin 12, L s * logJacobian (pointX α) s k = 0 := by
      have := congrFun hL k
      simpa [Matrix.vecMul, dotProduct] using this
    rw [hLk, map_zero, zero_mul]
  simp_rw [hsingle, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hkill1 : ∑ s : Fin 12, algebraMap ℂ A (L s) *
      (∑ k : Fin 12, algebraMap ℂ A (logJacobian (pointX α) s k) * ξ k.succ) = 0 :=
    hkill (fun k => ξ k.succ)
  have hkill2 : ∑ s : Fin 12, algebraMap ℂ A (L s) *
      (algebraMap ℂ A (1 / 2 : ℂ) *
        ∑ k : Fin 12, algebraMap ℂ A (logJacobian (pointX α) s k) * (ξ k.succ) ^ 2) = 0 := by
    have hpull : ∑ s : Fin 12, algebraMap ℂ A (L s) *
        (algebraMap ℂ A (1 / 2 : ℂ) *
          ∑ k : Fin 12, algebraMap ℂ A (logJacobian (pointX α) s k) * (ξ k.succ) ^ 2) =
        algebraMap ℂ A (1 / 2 : ℂ) *
          ∑ s : Fin 12, algebraMap ℂ A (L s) *
            ∑ k : Fin 12, algebraMap ℂ A (logJacobian (pointX α) s k) * (ξ k.succ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hpull, hkill (fun k => (ξ k.succ) ^ 2), mul_zero]
  have hpullQ : ∑ s : Fin 12, algebraMap ℂ A (L s) *
      (algebraMap ℂ A (1 / 2 : ℂ) *
        ∑ j : Fin 13, algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) *
          (ξ (j + s.succ) - ξ j) ^ 2) =
      algebraMap ℂ A (1 / 2 : ℂ) *
        ∑ s : Fin 12, algebraMap ℂ A (L s) *
          ∑ j : Fin 13, algebraMap ℂ A (pointX α (j + s.succ) / pointX α j) *
            (ξ (j + s.succ) - ξ j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hkill1, hkill2, sub_zero, zero_add, hpullQ]

end UniversalCyclicExpansion

/-! ## Section 3: Shifted 12-Variable Polynomial & Power-Series Systems -/

section ShiftedSystem

/-- Shifted coordinate polynomial `x_j(α) + y_j` (`x_0 = 1`, `x_{k+1} = pointZ α k + X k`). -/
noncomputable def shiftedCoordPoly (α : ℂ) (j : Fin 13) : MvPolynomial (Fin 12) ℂ :=
  Fin.cases (1 : MvPolynomial (Fin 12) ℂ)
    (fun k => MvPolynomial.C (pointZ α k) + MvPolynomial.X k) j

/-- Common denominator polynomial `∏_{k=0}^{11} (pointZ α k + y_k)`. -/
noncomputable def denomPoly (α : ℂ) : MvPolynomial (Fin 12) ℂ :=
  ∏ k : Fin 12, (MvPolynomial.C (pointZ α k) + MvPolynomial.X k)

/-- Shifted 12-variable cleared-denominator polynomial cyclic-13 system:
    `shiftedCyclicPoly α s` evaluates to `(∏ k, (pointZ α k + y k)) * cyclicSystem (pointZ α + y) s`. -/
noncomputable def shiftedCyclicPoly (α : ℂ) (s : Fin 12) : MvPolynomial (Fin 12) ℂ :=
  ∑ j : Fin 13, shiftedCoordPoly α (j + s.succ) *
    ∏ k ∈ (Finset.univ : Finset (Fin 12)).filter (fun k => k.succ ≠ j),
      (MvPolynomial.C (pointZ α k) + MvPolynomial.X k)

/-- Exact evaluation of `shiftedCoordPoly α j` at any shift `y : Fin 12 → ℂ`. -/
theorem eval_shiftedCoordPoly (α : ℂ) (y : Fin 12 → ℂ) (j : Fin 13) :
    MvPolynomial.eval y (shiftedCoordPoly α j) = extendOne (pointZ α + y) j := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [shiftedCoordPoly, extendOne]
  · simp [shiftedCoordPoly, extendOne]

/-- Exact evaluation of `shiftedCyclicPoly α s` at any shift `y : Fin 12 → ℂ` where all
    shifted coordinates `pointZ α k + y k` are nonzero. -/
theorem eval_shiftedCyclicPoly (α : ℂ) (s : Fin 12) (y : Fin 12 → ℂ)
    (hy : ∀ k : Fin 12, pointZ α k + y k ≠ 0) :
    MvPolynomial.eval y (shiftedCyclicPoly α s) =
      (∏ k : Fin 12, (pointZ α k + y k)) * cyclicSystem (pointZ α + y) s := by
  simp only [shiftedCyclicPoly, map_sum, map_mul, map_prod, eval_shiftedCoordPoly,
    MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
    cyclicSystem, cyclicF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Fin.cases ?_ (fun k₀ => ?_) j
  · have hfilt : (Finset.univ : Finset (Fin 12)).filter (fun k => k.succ ≠ 0) = Finset.univ := by
      ext k; simp [Fin.succ_ne_zero]
    rw [hfilt]
    simp only [extendOne, Fin.cons_zero, div_one]
    ring
  · have hfilt : (Finset.univ : Finset (Fin 12)).filter (fun k => k.succ ≠ k₀.succ) =
        Finset.univ.erase k₀ := by
      ext k; simp [Fin.succ_inj]
    rw [hfilt]
    have hprod : ∏ k : Fin 12, (pointZ α k + y k) =
        (pointZ α k₀ + y k₀) * ∏ k ∈ Finset.univ.erase k₀, (pointZ α k + y k) :=
      (Finset.mul_prod_erase Finset.univ (fun k => pointZ α k + y k) (Finset.mem_univ k₀)).symm
    rw [hprod]
    simp only [extendOne, Fin.cons_succ, Pi.add_apply]
    have hk₀ : pointZ α k₀ + y k₀ ≠ 0 := hy k₀
    field_simp [hk₀]

/-- Equivalence of vanishing loci between `shiftedCyclicPoly α` and `cyclicSystem (pointZ α + y)`. -/
theorem eval_shiftedCyclicPoly_eq_zero_iff (α : ℂ) (s : Fin 12) (y : Fin 12 → ℂ)
    (hy : ∀ k : Fin 12, pointZ α k + y k ≠ 0) :
    MvPolynomial.eval y (shiftedCyclicPoly α s) = 0 ↔ cyclicSystem (pointZ α + y) s = 0 := by
  rw [eval_shiftedCyclicPoly α s y hy, mul_eq_zero]
  have hprod_ne : (∏ k : Fin 12, (pointZ α k + y k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => hy k
  simp [hprod_ne]

/-- Shifted coordinate power series `shiftedCoordPS α j : MvPowerSeries (Fin 12) ℂ`. -/
noncomputable def shiftedCoordPS (α : ℂ) (j : Fin 13) : MvPowerSeries (Fin 12) ℂ :=
  (shiftedCoordPoly α j : MvPowerSeries (Fin 12) ℂ)

/-- Common denominator power series `denomPS α : MvPowerSeries (Fin 12) ℂ`. -/
noncomputable def denomPS (α : ℂ) : MvPowerSeries (Fin 12) ℂ :=
  (denomPoly α : MvPowerSeries (Fin 12) ℂ)

/-- Exact formal Taylor series of `cyclicSystem (pointZ α + y) s` in `MvPowerSeries (Fin 12) ℂ`. -/
noncomputable def shiftedCyclicPS (α : ℂ) (s : Fin 12) : MvPowerSeries (Fin 12) ℂ :=
  ∑ j : Fin 13, shiftedCoordPS α (j + s.succ) * (shiftedCoordPS α j)⁻¹

private lemma constantCoeff_shiftedCoordPS (α : ℂ) (j : Fin 13) :
    MvPowerSeries.constantCoeff (shiftedCoordPS α j) = pointX α j := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [shiftedCoordPS, shiftedCoordPoly, pointX_zero]
  · simp [shiftedCoordPS, shiftedCoordPoly, pointZ, MvPowerSeries.constantCoeff_X]

private lemma shiftedCoordPS_mul_inv {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) (j : Fin 13) :
    shiftedCoordPS α j * (shiftedCoordPS α j)⁻¹ = 1 := by
  have hne : MvPowerSeries.constantCoeff (shiftedCoordPS α j) ≠ 0 := by
    rw [constantCoeff_shiftedCoordPS]; exact pointX_ne_zero hα j
  rw [← MvPowerSeries.invOfUnit_eq _ hne]
  exact MvPowerSeries.mul_invOfUnit _ (Units.mk0 _ hne) rfl

private lemma constantCoeff_denomPS (α : ℂ) :
    MvPowerSeries.constantCoeff (denomPS α) = ∏ k : Fin 12, pointZ α k := by
  rw [denomPS, denomPoly, coe_mvPoly_eq, map_prod, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_add, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  simp [MvPowerSeries.constantCoeff_X]

private lemma isUnit_denomPS {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) :
    IsUnit (denomPS α) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_denomPS]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => pointX_ne_zero hα k.succ)

/-- Exact denominator identity in `MvPowerSeries (Fin 12) ℂ`:
    `denomPS α * shiftedCyclicPS α s = (shiftedCyclicPoly α s : MvPowerSeries (Fin 12) ℂ)`. -/
theorem denomPS_mul_shiftedCyclicPS {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) (s : Fin 12) :
    denomPS α * shiftedCyclicPS α s = (shiftedCyclicPoly α s : MvPowerSeries (Fin 12) ℂ) := by
  rw [shiftedCyclicPS, coe_mvPoly_eq, shiftedCyclicPoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_prod, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  change denomPS α * (shiftedCoordPS α (j + s.succ) * (shiftedCoordPS α j)⁻¹) =
    shiftedCoordPS α (j + s.succ) *
      ∏ k ∈ (Finset.univ : Finset (Fin 12)).filter (fun k => k.succ ≠ j),
        MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.C (pointZ α k) + MvPolynomial.X k)
  rw [mul_left_comm]
  congr 1
  refine Fin.cases ?_ (fun k₀ => ?_) j
  · have hfilt : (Finset.univ : Finset (Fin 12)).filter (fun k => k.succ ≠ 0) = Finset.univ := by
      ext k; simp [Fin.succ_ne_zero]
    rw [hfilt]
    have h0 : shiftedCoordPS α 0 = 1 := by simp [shiftedCoordPS, shiftedCoordPoly]
    have hinv1 : (1 : MvPowerSeries (Fin 12) ℂ)⁻¹ = 1 := by
      have := shiftedCoordPS_mul_inv hα 0
      rwa [h0, one_mul] at this
    rw [h0, hinv1, mul_one, denomPS, denomPoly, coe_mvPoly_eq, map_prod]
  · have hfilt : (Finset.univ : Finset (Fin 12)).filter (fun k => k.succ ≠ k₀.succ) =
        Finset.univ.erase k₀ := by
      ext k; simp [Fin.succ_inj]
    rw [hfilt]
    have hdenom : denomPS α = shiftedCoordPS α k₀.succ *
        ∏ k ∈ Finset.univ.erase k₀,
          MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.C (pointZ α k) + MvPolynomial.X k) := by
      rw [denomPS, denomPoly, coe_mvPoly_eq, map_prod]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      rfl
    rw [hdenom, mul_right_comm, shiftedCoordPS_mul_inv hα k₀.succ, one_mul]

/-- The cleared-denominator polynomial equations and formal Taylor series generate the exact
    same ideal in `MvPowerSeries (Fin 12) ℂ`. -/
theorem ideal_shiftedCyclicPoly_eq_shiftedCyclicPS {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) :
    Ideal.span (Set.range fun s : Fin 12 => (shiftedCyclicPoly α s : MvPowerSeries (Fin 12) ℂ)) =
    Ideal.span (Set.range fun s : Fin 12 => shiftedCyclicPS α s) := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    dsimp only
    rw [← denomPS_mul_shiftedCyclicPS hα s]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    dsimp only
    rcases isUnit_denomPS hα with ⟨u, hu⟩
    have hmem : (shiftedCyclicPoly α s : MvPowerSeries (Fin 12) ℂ) ∈
        Ideal.span (Set.range fun s : Fin 12 => (shiftedCyclicPoly α s : MvPowerSeries (Fin 12) ℂ)) :=
      Ideal.subset_span ⟨s, rfl⟩
    have hmul := Ideal.mul_mem_left _ (↑u⁻¹ : MvPowerSeries (Fin 12) ℂ) hmem
    rwa [← denomPS_mul_shiftedCyclicPS hα s, ← hu, ← mul_assoc, Units.inv_mul, one_mul] at hmul

/-- Constant term of `shiftedCyclicPS α s` is `0`, and its degree-1 linear part equals
    `cyclicJacobian (pointZ α) s k`. -/
theorem constantCoeff_and_linear_shiftedCyclicPS {α : ℂ} (hα : Polynomial.eval α f13Complex = 0)
    (s : Fin 12) :
    MvPowerSeries.constantCoeff (shiftedCyclicPS α s) = 0 ∧
    ∀ k : Fin 12, MvPowerSeries.coeff (Finsupp.single k 1) (shiftedCyclicPS α s) =
      cyclicJacobian (pointZ α) s k := by
  let ξ : Fin 13 → MvPowerSeries (Fin 12) ℂ :=
    Fin.cases 0 (fun k => MvPowerSeries.C (pointZ α k)⁻¹ * MvPowerSeries.X k)
  let u : Fin 13 → MvPowerSeries (Fin 12) ℂ :=
    fun j => MvPowerSeries.C (pointX α j) * (shiftedCoordPS α j)⁻¹
  have hξ0 : ξ 0 = 0 := rfl
  have hcoord : ∀ j : Fin 13, shiftedCoordPS α j = MvPowerSeries.C (pointX α j) * (1 + ξ j) := by
    intro j; refine Fin.cases ?_ (fun k => ?_) j
    · simp [shiftedCoordPS, shiftedCoordPoly, pointX_zero, ξ]
    · have hxk : pointX α k.succ ≠ 0 := pointX_ne_zero hα k.succ
      simp only [shiftedCoordPS, shiftedCoordPoly, Fin.cases_succ, pointZ, ξ,
        MvPolynomial.coe_add, MvPolynomial.coe_C, MvPolynomial.coe_X]
      rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hxk, map_one, one_mul]
  have hu : ∀ j : Fin 13, (1 + ξ j) * u j = 1 := by
    intro j
    calc (1 + ξ j) * u j
        = (MvPowerSeries.C (pointX α j) * (1 + ξ j)) * (shiftedCoordPS α j)⁻¹ := by
            simp only [u]; ring
      _ = shiftedCoordPS α j * (shiftedCoordPS α j)⁻¹ := by rw [← hcoord j]
      _ = 1 := shiftedCoordPS_mul_inv hα j
  have hsum : shiftedCyclicPS α s =
      ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
        ((1 + ξ (j + s.succ)) * u j) := by
    unfold shiftedCyclicPS
    refine Finset.sum_congr rfl fun j _ => ?_
    have hxj : pointX α j ≠ 0 := pointX_ne_zero hα j
    rw [hcoord (j + s.succ)]
    simp only [u]
    calc (MvPowerSeries.C (pointX α (j + s.succ)) * (1 + ξ (j + s.succ))) *
          (shiftedCoordPS α j)⁻¹
        = (MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) * MvPowerSeries.C (pointX α j)) *
            ((1 + ξ (j + s.succ)) * (shiftedCoordPS α j)⁻¹) := by
          rw [← map_mul, div_mul_cancel₀ _ hxj]; ring
      _ = MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
            ((1 + ξ (j + s.succ)) * (MvPowerSeries.C (pointX α j) * (shiftedCoordPS α j)⁻¹)) := by
          ring
  have hdecomp := cyclicSum_quad_decomp (A := MvPowerSeries (Fin 12) ℂ) hα ξ u hξ0 hu s
  simp only [algebraMap_eq_C] at hdecomp
  rw [← hsum] at hdecomp
  have hξ_ord : ∀ j : Fin 13, (1 : ℕ∞) ≤ (ξ j).order := by
    intro j; refine Fin.cases ?_ (fun k => ?_) j
    · simp [ξ]
    · exact nat_le_order_mul_left _ (one_le_order_X k)
  have hR_ord : (2 : ℕ∞) ≤ (∑ j : Fin 13,
      MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
        ((ξ j ^ 2 - ξ (j + s.succ) * ξ j) * u j)).order := by
    refine nat_le_order_sum Finset.univ _ fun j _ => ?_
    refine nat_le_order_mul_left _ (nat_le_order_mul_right _ ?_)
    exact nat_le_order_sub
      (by rw [pow_two]; exact nat_add_le_order_mul (hξ_ord j) (hξ_ord j))
      (nat_add_le_order_mul (hξ_ord (j + s.succ)) (hξ_ord j))
  have hlin_simp : (∑ k : Fin 12, MvPowerSeries.C (logJacobian (pointX α) s k) * ξ k.succ) =
      ∑ k : Fin 12, MvPowerSeries.C (cyclicJacobian (pointZ α) s k) * MvPowerSeries.X k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hzk : pointZ α k ≠ 0 := pointX_ne_zero hα k.succ
    have hJ := congrFun (congrFun (logJacobian_eq_cyclicJacobian_mul_diagonal (pointZ α)
      (fun j => pointX_ne_zero hα j.succ)) s) k
    rw [extendOne_pointZ] at hJ
    simp only [Matrix.mul_diagonal] at hJ
    simp only [ξ, Fin.cases_succ, ← mul_assoc, ← map_mul, hJ, mul_inv_cancel_right₀ hzk]
  rw [hlin_simp] at hdecomp
  refine ⟨?_, ?_⟩
  · rw [hdecomp, map_add, map_sum]
    have h1 : ∑ k : Fin 12, MvPowerSeries.constantCoeff
        (MvPowerSeries.C (cyclicJacobian (pointZ α) s k) * MvPowerSeries.X k) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [MvPowerSeries.constantCoeff_X]
    have h2 : MvPowerSeries.constantCoeff (∑ j : Fin 13,
        MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
          ((ξ j ^ 2 - ξ (j + s.succ) * ξ j) * u j)) = 0 :=
      coeff_eq_zero_of_nat_le_order hR_ord (by simp)
    rw [h1, h2, add_zero]
  · intro k
    rw [hdecomp, map_add, map_sum]
    have h2 : MvPowerSeries.coeff (Finsupp.single k 1) (∑ j : Fin 13,
        MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
          ((ξ j ^ 2 - ξ (j + s.succ) * ξ j) * u j)) = 0 :=
      coeff_eq_zero_of_nat_le_order hR_ord (by rw [Finsupp.degree_single]; decide)
    rw [h2, add_zero, Finset.sum_eq_single k]
    · simp [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
    · intro j _ hjk
      rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
      have hne : Finsupp.single k 1 ≠ Finsupp.single j 1 := by
        intro h
        have := congrArg (fun f : Fin 12 →₀ ℕ => f k) h
        simp [hjk] at this
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot

/-- Constant term and degree-1 Jacobian matching for `shiftedCyclicPoly α s`. -/
theorem constantCoeff_and_linear_shiftedCyclicPoly {α : ℂ} (hα : Polynomial.eval α f13Complex = 0)
    (s : Fin 12) :
    MvPolynomial.constantCoeff (shiftedCyclicPoly α s) = 0 ∧
    ∀ k : Fin 12, (shiftedCyclicPoly α s).coeff (Finsupp.single k 1) =
      (∏ j : Fin 12, pointZ α j) * cyclicJacobian (pointZ α) s k := by
  have hps := constantCoeff_and_linear_shiftedCyclicPS hα s
  have hmul := denomPS_mul_shiftedCyclicPS hα s
  have hdenom0 : MvPowerSeries.constantCoeff (denomPS α) = ∏ j : Fin 12, pointZ α j :=
    constantCoeff_denomPS α
  refine ⟨?_, ?_⟩
  · have h0 := congrArg MvPowerSeries.constantCoeff hmul
    rw [map_mul, hps.1, mul_zero] at h0
    have hcoe0 : MvPowerSeries.constantCoeff (shiftedCyclicPoly α s : MvPowerSeries (Fin 12) ℂ) =
        MvPolynomial.constantCoeff (shiftedCyclicPoly α s) := by
      rw [MvPolynomial.constantCoeff_eq]
      rfl
    rw [← hcoe0, ← h0]
  · intro k
    have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single k 1)) hmul
    rw [MvPowerSeries.coeff_mul] at hcoeff
    have hanti : Finset.antidiagonal (Finsupp.single k 1) =
        {(0, Finsupp.single k 1), (Finsupp.single k 1, 0)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro hab
        have hsum_k := congrArg (fun f : Fin 12 →₀ ℕ => f k) hab
        simp only [add_apply, Finsupp.single_eq_same] at hsum_k
        have hother : ∀ j ≠ k, a j = 0 ∧ b j = 0 := by
          intro j hjk
          have hj := congrArg (fun f : Fin 12 →₀ ℕ => f j) hab
          simp only [add_apply, Finsupp.single_apply, hjk, ↓reduceIte] at hj
          omega
        by_cases ha : a k = 0
        · left
          refine ⟨?_, ?_⟩
          · ext j; by_cases hj : j = k
            · subst hj; exact ha
            · exact (hother j hj).1
          · ext j; by_cases hj : j = k
            · subst hj; simp only [Finsupp.single_eq_same]; omega
            · simp [hj, (hother j hj).2]
        · right
          refine ⟨?_, ?_⟩
          · ext j; by_cases hj : j = k
            · subst hj; simp only [Finsupp.single_eq_same]; omega
            · simp [hj, (hother j hj).1]
          · ext j; by_cases hj : j = k
            · subst hj; simp; omega
            · exact (hother j hj).2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    have hne : ((0 : Fin 12 →₀ ℕ), Finsupp.single k 1) ≠ (Finsupp.single k 1, 0) := by
      intro h
      have := congrArg (fun p => p.1 k) h
      simp at this
    rw [hanti, Finset.sum_pair hne] at hcoeff
    change MvPowerSeries.constantCoeff (denomPS α) *
        MvPowerSeries.coeff (Finsupp.single k 1) (shiftedCyclicPS α s) +
        MvPowerSeries.coeff (Finsupp.single k 1) (denomPS α) *
        MvPowerSeries.constantCoeff (shiftedCyclicPS α s) =
        (shiftedCyclicPoly α s).coeff (Finsupp.single k 1) at hcoeff
    rw [hdenom0, hps.1, hps.2 k, mul_zero, add_zero] at hcoeff
    exact hcoeff.symm

end ShiftedSystem

/-! ## Section 4: Adapted Splitting & 12-Variable Local Multiplicity 4 -/

section LocalMultiplicity4

/-- Extension of the 10 regular variables `W : Fin 10` to `Fin 13` (zero at indices 0, 1, 2). -/
private noncomputable def wExtPS (j : Fin 13) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ :=
  if h : 3 ≤ j.val then MvPowerSeries.X (Sum.inl ⟨j.val - 3, by omega⟩) else 0

/-- Adapted logarithmic perturbation series `ξ_j(W, η) = wExt_j + E⁽¹⁾_j η₀ + E⁽²⁾_j η₁`. -/
private noncomputable def adaptedXiPS (α : ℂ) (j : Fin 13) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ :=
  wExtPS j +
  MvPowerSeries.C (e1Full α j) * MvPowerSeries.X (Sum.inr 0) +
  MvPowerSeries.C (e2Full α j) * MvPowerSeries.X (Sum.inr 1)

private lemma adaptedXiPS_zero (α : ℂ) : adaptedXiPS α 0 = 0 := by
  have hn := e1_e2_normalization α
  simp [adaptedXiPS, wExtPS, hn.1, hn.2.2.2.1]

private lemma adaptedXiPS_one (α : ℂ) : adaptedXiPS α 1 = MvPowerSeries.X (Sum.inr 0) := by
  have hn := e1_e2_normalization α
  simp [adaptedXiPS, wExtPS, hn.2.1, hn.2.2.2.2.1]

private lemma adaptedXiPS_two (α : ℂ) : adaptedXiPS α 2 = MvPowerSeries.X (Sum.inr 1) := by
  have hn := e1_e2_normalization α
  simp [adaptedXiPS, wExtPS, hn.2.2.1, hn.2.2.2.2.2.1]

private lemma adaptedXiPS_ge3 (α : ℂ) (i : Fin 10) :
    adaptedXiPS α ⟨i.val + 3, by omega⟩ =
      MvPowerSeries.X (Sum.inl i) +
      MvPowerSeries.C (e1Vec α ⟨i.val + 2, by omega⟩) * MvPowerSeries.X (Sum.inr 0) +
      MvPowerSeries.C (e2Vec α ⟨i.val + 2, by omega⟩) * MvPowerSeries.X (Sum.inr 1) := by
  have hge : 3 ≤ (⟨i.val + 3, by omega⟩ : Fin 13).val := by simp
  have hsub : (⟨(⟨i.val + 3, by omega⟩ : Fin 13).val - 3, by omega⟩ : Fin 10) = i := by
    ext; simp
  have hsucc : (⟨i.val + 2, by omega⟩ : Fin 12).succ = ⟨i.val + 3, by omega⟩ := by
    ext; simp
  simp [adaptedXiPS, wExtPS, hge, e1Vec, e2Vec, hsucc]

private lemma one_le_order_adaptedXiPS (α : ℂ) (j : Fin 13) :
    (1 : ℕ∞) ≤ (adaptedXiPS α j).order := by
  refine nat_le_order_add (nat_le_order_add ?_ ?_) ?_
  · unfold wExtPS; split_ifs
    · exact one_le_order_X _
    · simp
  · exact nat_le_order_mul_left _ (one_le_order_X (Sum.inr 0))
  · exact nat_le_order_mul_left _ (one_le_order_X (Sum.inr 1))

/-- Linear `ℂ`-algebra isomorphism `MvPowerSeries (Fin 12) ℂ ≃ₐ[ℂ] MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ`
    implementing the adapted coordinate change `y_k = z_k · ξ_{k+1}(W, η)`. -/
private noncomputable def adaptedCoordEquiv {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) :
    MvPowerSeries (Fin 12) ℂ ≃ₐ[ℂ] MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ := by
  let fwd : Fin 12 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ :=
    fun k => MvPowerSeries.C (pointZ α k) * adaptedXiPS α k.succ
  let bwd : Fin 10 ⊕ Fin 2 → MvPowerSeries (Fin 12) ℂ :=
    Sum.elim
      (fun i =>
        MvPowerSeries.C (pointZ α ⟨i.val + 2, by omega⟩)⁻¹ * MvPowerSeries.X ⟨i.val + 2, by omega⟩ -
        MvPowerSeries.C (e1Vec α ⟨i.val + 2, by omega⟩ * (pointZ α 0)⁻¹) * MvPowerSeries.X 0 -
        MvPowerSeries.C (e2Vec α ⟨i.val + 2, by omega⟩ * (pointZ α 1)⁻¹) * MvPowerSeries.X 1)
      (fun m => Fin.cases
        (MvPowerSeries.C (pointZ α 0)⁻¹ * MvPowerSeries.X 0)
        (fun _ => MvPowerSeries.C (pointZ α 1)⁻¹ * MvPowerSeries.X 1) m)
  have hfwd : MvPowerSeries.HasSubst fwd :=
    hasSubst_of_one_le_order fun k => nat_le_order_mul_left _ (one_le_order_adaptedXiPS α k.succ)
  have hbwd : MvPowerSeries.HasSubst bwd :=
    hasSubst_of_one_le_order fun s => by
      cases s with
      | inl i =>
        exact nat_le_order_sub
          (nat_le_order_sub (nat_le_order_mul_left _ (one_le_order_X _))
            (nat_le_order_mul_left _ (one_le_order_X 0)))
          (nat_le_order_mul_left _ (one_le_order_X 1))
      | inr m =>
        fin_cases m <;> exact nat_le_order_mul_left _ (one_le_order_X _)
  have hz0 : pointZ α 0 ≠ 0 := pointX_ne_zero hα 1
  have hz1 : pointZ α 1 ≠ 0 := pointX_ne_zero hα 2
  refine AlgEquiv.ofAlgHom (MvPowerSeries.substAlgHom hfwd) (MvPowerSeries.substAlgHom hbwd) ?_ ?_
  · refine AlgHom.ext fun f => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPowerSeries.substAlgHom_apply]
    rw [MvPowerSeries.subst_comp_subst_apply hbwd hfwd f]
    have heq : (fun s => MvPowerSeries.subst fwd (bwd s)) = MvPowerSeries.X := by
      funext s; cases s with
      | inl i =>
        have hzi : pointZ α ⟨i.val + 2, by omega⟩ ≠ 0 :=
          pointX_ne_zero hα (⟨i.val + 2, by omega⟩ : Fin 12).succ
        have hsucc : (⟨i.val + 2, by omega⟩ : Fin 12).succ = ⟨i.val + 3, by omega⟩ := by
          ext; simp
        simp only [bwd, Sum.elim_inl, MvPowerSeries.subst_sub hfwd, MvPowerSeries.subst_mul hfwd,
          MvPowerSeries.subst_X hfwd, ← MvPowerSeries.substAlgHom_apply hfwd, substAlgHom_C' hfwd]
        dsimp only [fwd]
        have h1s : (1 : Fin 12).succ = 2 := rfl
        rw [hsucc, Fin.succ_zero_eq_one, h1s, adaptedXiPS_ge3, adaptedXiPS_one, adaptedXiPS_two,
          ← mul_assoc, ← map_mul, inv_mul_cancel₀ hzi, map_one, one_mul,
          ← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ hz0, mul_one,
          ← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ hz1, mul_one]
        ring
      | inr m =>
        fin_cases m
        · simp only [bwd, Sum.elim_inr, Fin.zero_eta, Fin.cases_zero, MvPowerSeries.subst_mul hfwd,
            MvPowerSeries.subst_X hfwd, ← MvPowerSeries.substAlgHom_apply hfwd, substAlgHom_C' hfwd]
          dsimp only [fwd]
          rw [Fin.succ_zero_eq_one, adaptedXiPS_one, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hz0,
            map_one, one_mul]
        · dsimp only
          change MvPowerSeries.subst fwd (bwd (Sum.inr 1)) = MvPowerSeries.X (Sum.inr 1)
          have hb1 : bwd (Sum.inr 1) = MvPowerSeries.C (pointZ α 1)⁻¹ * MvPowerSeries.X 1 := rfl
          rw [hb1, MvPowerSeries.subst_mul hfwd, MvPowerSeries.subst_X hfwd,
            ← MvPowerSeries.substAlgHom_apply hfwd, substAlgHom_C' hfwd]
          dsimp only [fwd]
          have h1s : (1 : Fin 12).succ = 2 := rfl
          rw [h1s, adaptedXiPS_two, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hz1, map_one, one_mul]
    rw [heq, MvPowerSeries.subst_self, id_eq]
  · refine AlgHom.ext fun f => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPowerSeries.substAlgHom_apply]
    rw [MvPowerSeries.subst_comp_subst_apply hfwd hbwd f]
    have heq : (fun k => MvPowerSeries.subst bwd (fwd k)) = MvPowerSeries.X := by
      funext k
      have hzk : pointZ α k ≠ 0 := pointX_ne_zero hα k.succ
      have hval : k.val = 0 ∨ k.val = 1 ∨ 2 ≤ k.val := by omega
      rcases hval with hk0 | hk1 | hk2
      · have hk : k = 0 := Fin.ext hk0
        subst hk
        simp only [fwd, Fin.succ_zero_eq_one, adaptedXiPS_one, MvPowerSeries.subst_mul hbwd,
          MvPowerSeries.subst_X hbwd, ← MvPowerSeries.substAlgHom_apply hbwd, substAlgHom_C' hbwd]
        have hb0 : bwd (Sum.inr 0) = MvPowerSeries.C (pointZ α 0)⁻¹ * MvPowerSeries.X 0 := rfl
        rw [hb0, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hz0, map_one, one_mul]
      · have hk : k = 1 := Fin.ext hk1
        subst hk
        have h1s : (1 : Fin 12).succ = 2 := rfl
        simp only [fwd, h1s, adaptedXiPS_two, MvPowerSeries.subst_mul hbwd,
          MvPowerSeries.subst_X hbwd, ← MvPowerSeries.substAlgHom_apply hbwd, substAlgHom_C' hbwd]
        have hb1 : bwd (Sum.inr 1) = MvPowerSeries.C (pointZ α 1)⁻¹ * MvPowerSeries.X 1 := rfl
        rw [hb1, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hz1, map_one, one_mul]
      · let i : Fin 10 := ⟨k.val - 2, by omega⟩
        have hk : k = ⟨i.val + 2, by omega⟩ := by ext; simp [i]; omega
        have hks : k.succ = ⟨i.val + 3, by omega⟩ := by ext; simp [i]; omega
        have hzi : pointZ α ⟨i.val + 2, by omega⟩ ≠ 0 := by rw [← hk]; exact hzk
        dsimp only [fwd]
        rw [hks, adaptedXiPS_ge3, hk]
        simp only [MvPowerSeries.subst_mul hbwd, MvPowerSeries.subst_add hbwd,
          MvPowerSeries.subst_X hbwd, ← MvPowerSeries.substAlgHom_apply hbwd, substAlgHom_C' hbwd]
        have hbi : bwd (Sum.inl i) =
            MvPowerSeries.C (pointZ α ⟨i.val + 2, by omega⟩)⁻¹ *
              MvPowerSeries.X (⟨i.val + 2, by omega⟩ : Fin 12) -
            MvPowerSeries.C (e1Vec α ⟨i.val + 2, by omega⟩ * (pointZ α 0)⁻¹) *
              MvPowerSeries.X (0 : Fin 12) -
            MvPowerSeries.C (e2Vec α ⟨i.val + 2, by omega⟩ * (pointZ α 1)⁻¹) *
              MvPowerSeries.X (1 : Fin 12) := rfl
        have hb0 : bwd (Sum.inr 0) = MvPowerSeries.C (pointZ α 0)⁻¹ * MvPowerSeries.X 0 := rfl
        have hb1 : bwd (Sum.inr 1) = MvPowerSeries.C (pointZ α 1)⁻¹ * MvPowerSeries.X 1 := rfl
        rw [hbi, hb0, hb1]
        have hcancel :
            (MvPowerSeries.C (pointZ α ⟨i.val + 2, by omega⟩)⁻¹ *
                MvPowerSeries.X (⟨i.val + 2, by omega⟩ : Fin 12) -
              MvPowerSeries.C (e1Vec α ⟨i.val + 2, by omega⟩ * (pointZ α 0)⁻¹) *
                MvPowerSeries.X (0 : Fin 12) -
              MvPowerSeries.C (e2Vec α ⟨i.val + 2, by omega⟩ * (pointZ α 1)⁻¹) *
                MvPowerSeries.X (1 : Fin 12)) +
            MvPowerSeries.C (e1Vec α ⟨i.val + 2, by omega⟩) *
              (MvPowerSeries.C (pointZ α 0)⁻¹ * MvPowerSeries.X (0 : Fin 12)) +
            MvPowerSeries.C (e2Vec α ⟨i.val + 2, by omega⟩) *
              (MvPowerSeries.C (pointZ α 1)⁻¹ * MvPowerSeries.X (1 : Fin 12)) =
            MvPowerSeries.C (pointZ α ⟨i.val + 2, by omega⟩)⁻¹ *
              MvPowerSeries.X (⟨i.val + 2, by omega⟩ : Fin 12) := by
          simp only [map_mul]; ring
        rw [hcancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hzi, map_one, one_mul]
    rw [heq, MvPowerSeries.subst_self, id_eq]

private lemma adaptedCoordEquiv_C {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) (c : ℂ) :
    adaptedCoordEquiv hα (MvPowerSeries.C c) = MvPowerSeries.C c :=
  AlgEquiv.commutes (adaptedCoordEquiv hα) c

private lemma adaptedCoordEquiv_X {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) (k : Fin 12) :
    adaptedCoordEquiv hα (MvPowerSeries.X k) =
      MvPowerSeries.C (pointZ α k) * adaptedXiPS α k.succ := by
  unfold adaptedCoordEquiv
  simp only [AlgEquiv.ofAlgHom_apply, MvPowerSeries.substAlgHom_X]

/-- Transformed cyclic-13 series in adapted coordinates `(W, η)`. -/
private noncomputable def adaptedCyclicPS {α : ℂ} (hα : Polynomial.eval α f13Complex = 0)
    (s : Fin 12) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ :=
  adaptedCoordEquiv hα (shiftedCyclicPS α s)

/-- Unit inverse `(1 + ξ_j(W, η))⁻¹` in adapted coordinates. -/
private noncomputable def adaptedUPS {α : ℂ} (hα : Polynomial.eval α f13Complex = 0)
    (j : Fin 13) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ :=
  MvPowerSeries.C (pointX α j) * adaptedCoordEquiv hα (shiftedCoordPS α j)⁻¹

private lemma adaptedXiPS_mul_u {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) (j : Fin 13) :
    (1 + adaptedXiPS α j) * adaptedUPS hα j = 1 := by
  have hcoord : adaptedCoordEquiv hα (shiftedCoordPS α j) =
      MvPowerSeries.C (pointX α j) * (1 + adaptedXiPS α j) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [shiftedCoordPS, shiftedCoordPoly, pointX_zero, adaptedXiPS_zero]
    · simp only [shiftedCoordPS, shiftedCoordPoly, Fin.cases_succ, MvPolynomial.coe_add,
        MvPolynomial.coe_C, MvPolynomial.coe_X, map_add, adaptedCoordEquiv_C, adaptedCoordEquiv_X,
        pointZ]
      ring
  calc (1 + adaptedXiPS α j) * adaptedUPS hα j
      = (MvPowerSeries.C (pointX α j) * (1 + adaptedXiPS α j)) *
          adaptedCoordEquiv hα (shiftedCoordPS α j)⁻¹ := by
        simp only [adaptedUPS]; ring
    _ = adaptedCoordEquiv hα (shiftedCoordPS α j) *
          adaptedCoordEquiv hα (shiftedCoordPS α j)⁻¹ := by rw [← hcoord]
    _ = adaptedCoordEquiv hα (shiftedCoordPS α j * (shiftedCoordPS α j)⁻¹) := (map_mul _ _ _).symm
    _ = 1 := by rw [shiftedCoordPS_mul_inv hα j, map_one]

private lemma adaptedCyclicPS_eq_sum {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) (s : Fin 12) :
    adaptedCyclicPS hα s =
      ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
        ((1 + adaptedXiPS α (j + s.succ)) * adaptedUPS hα j) := by
  unfold adaptedCyclicPS shiftedCyclicPS
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  have hxj : pointX α j ≠ 0 := pointX_ne_zero hα j
  have hcoord : adaptedCoordEquiv hα (shiftedCoordPS α (j + s.succ)) =
      MvPowerSeries.C (pointX α (j + s.succ)) * (1 + adaptedXiPS α (j + s.succ)) := by
    refine Fin.cases ?_ (fun k => ?_) (j + s.succ)
    · simp [shiftedCoordPS, shiftedCoordPoly, pointX_zero, adaptedXiPS_zero]
    · simp only [shiftedCoordPS, shiftedCoordPoly, Fin.cases_succ, MvPolynomial.coe_add,
        MvPolynomial.coe_C, MvPolynomial.coe_X, map_add, adaptedCoordEquiv_C, adaptedCoordEquiv_X,
        pointZ]
      ring
  rw [hcoord]
  simp only [adaptedUPS]
  calc (MvPowerSeries.C (pointX α (j + s.succ)) * (1 + adaptedXiPS α (j + s.succ))) *
        adaptedCoordEquiv hα (shiftedCoordPS α j)⁻¹
      = (MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) * MvPowerSeries.C (pointX α j)) *
          ((1 + adaptedXiPS α (j + s.succ)) * adaptedCoordEquiv hα (shiftedCoordPS α j)⁻¹) := by
        rw [← map_mul, div_mul_cancel₀ _ hxj]; ring
    _ = MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
          ((1 + adaptedXiPS α (j + s.succ)) *
            (MvPowerSeries.C (pointX α j) * adaptedCoordEquiv hα (shiftedCoordPS α j)⁻¹)) := by
        ring

/-- Nonlinear remainder `R_i(W, η)` of the `i`-th normalized regular equation `H_i = W_i + R_i`. -/
private noncomputable def regularRemPS {α : ℂ} (hα : Polynomial.eval α f13Complex = 0)
    (i : Fin 10) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ :=
  ∑ r : Fin 10, MvPowerSeries.C (invSubMat α i r) *
    ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + (⟨r.val, by omega⟩ : Fin 12).succ) / pointX α j) *
      ((adaptedXiPS α j ^ 2 -
        adaptedXiPS α (j + (⟨r.val, by omega⟩ : Fin 12).succ) * adaptedXiPS α j) *
        adaptedUPS hα j)

private lemma two_le_order_regularRemPS {α : ℂ} (hα : Polynomial.eval α f13Complex = 0)
    (i : Fin 10) :
    (2 : ℕ∞) ≤ (regularRemPS hα i).order := by
  refine nat_le_order_sum Finset.univ _ fun r _ => nat_le_order_mul_left _ ?_
  refine nat_le_order_sum Finset.univ _ fun j _ =>
    nat_le_order_mul_left _ (nat_le_order_mul_right _ ?_)
  have hsq : (2 : ℕ∞) ≤ (adaptedXiPS α j ^ 2).order := by
    rw [pow_two]
    exact nat_add_le_order_mul (one_le_order_adaptedXiPS α j) (one_le_order_adaptedXiPS α j)
  exact nat_le_order_sub hsq
    (nat_add_le_order_mul (one_le_order_adaptedXiPS α _) (one_le_order_adaptedXiPS α j))

/-- The 10 normalized regular equations `H_i = ∑ r, M_{i,r} C̃_r` equal `W_i + regularRemPS hα i`. -/
private lemma regularEq_eq_X_add_rem {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) (i : Fin 10) :
    (∑ r : Fin 10, MvPowerSeries.C (invSubMat α i r) * adaptedCyclicPS hα ⟨r.val, by omega⟩) =
      MvPowerSeries.X (Sum.inl i) + regularRemPS hα i := by
  have hsingle : ∀ r : Fin 10,
      adaptedCyclicPS hα ⟨r.val, by omega⟩ =
        (∑ c : Fin 10, MvPowerSeries.C (jSubMat α r c) * MvPowerSeries.X (Sum.inl c)) +
        ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + (⟨r.val, by omega⟩ : Fin 12).succ) / pointX α j) *
          ((adaptedXiPS α j ^ 2 -
            adaptedXiPS α (j + (⟨r.val, by omega⟩ : Fin 12).succ) * adaptedXiPS α j) *
            adaptedUPS hα j) := by
    intro r
    have hq := cyclicSum_quad_decomp (A := MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) hα (adaptedXiPS α)
      (adaptedUPS hα) (adaptedXiPS_zero α) (adaptedXiPS_mul_u hα) ⟨r.val, by omega⟩
    simp only [algebraMap_eq_C] at hq
    rw [adaptedCyclicPS_eq_sum hα, hq]
    refine congrArg (· + _) ?_
    have hker := e1_e2_in_ker_logJacobian hα
    have hker1 : ∑ k : Fin 12, MvPowerSeries.C (logJacobian (pointX α) ⟨r.val, by omega⟩ k) *
        (MvPowerSeries.C (e1Vec α k) *
          (MvPowerSeries.X (Sum.inr 0) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ)) = 0 := by
      have hfactor : ∑ k : Fin 12, MvPowerSeries.C (logJacobian (pointX α) ⟨r.val, by omega⟩ k) *
          (MvPowerSeries.C (e1Vec α k) *
            (MvPowerSeries.X (Sum.inr 0) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ)) =
          MvPowerSeries.C (∑ k : Fin 12, logJacobian (pointX α) ⟨r.val, by omega⟩ k * e1Vec α k) *
            (MvPowerSeries.X (Sum.inr 0) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
      rw [hfactor]
      have h0 : ∑ k : Fin 12, logJacobian (pointX α) ⟨r.val, by omega⟩ k * e1Vec α k = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hker.1 ⟨r.val, by omega⟩
      rw [h0, map_zero, zero_mul]
    have hker2 : ∑ k : Fin 12, MvPowerSeries.C (logJacobian (pointX α) ⟨r.val, by omega⟩ k) *
        (MvPowerSeries.C (e2Vec α k) *
          (MvPowerSeries.X (Sum.inr 1) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ)) = 0 := by
      have hfactor : ∑ k : Fin 12, MvPowerSeries.C (logJacobian (pointX α) ⟨r.val, by omega⟩ k) *
          (MvPowerSeries.C (e2Vec α k) *
            (MvPowerSeries.X (Sum.inr 1) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ)) =
          MvPowerSeries.C (∑ k : Fin 12, logJacobian (pointX α) ⟨r.val, by omega⟩ k * e2Vec α k) *
            (MvPowerSeries.X (Sum.inr 1) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
      rw [hfactor]
      have h0 : ∑ k : Fin 12, logJacobian (pointX α) ⟨r.val, by omega⟩ k * e2Vec α k = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hker.2 ⟨r.val, by omega⟩
      rw [h0, map_zero, zero_mul]
    have hsplit : ∑ k : Fin 12,
        MvPowerSeries.C (logJacobian (pointX α) ⟨r.val, by omega⟩ k) * adaptedXiPS α k.succ =
        (∑ k : Fin 12, MvPowerSeries.C (logJacobian (pointX α) ⟨r.val, by omega⟩ k) *
          wExtPS k.succ) +
        (∑ k : Fin 12, MvPowerSeries.C (logJacobian (pointX α) ⟨r.val, by omega⟩ k) *
          (MvPowerSeries.C (e1Vec α k) * MvPowerSeries.X (Sum.inr 0))) +
        (∑ k : Fin 12, MvPowerSeries.C (logJacobian (pointX α) ⟨r.val, by omega⟩ k) *
          (MvPowerSeries.C (e2Vec α k) * MvPowerSeries.X (Sum.inr 1))) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [adaptedXiPS, e1Vec, e2Vec]; ring
    rw [hsplit, hker1, hker2, add_zero, add_zero]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hw0 : wExtPS (0 : Fin 12).succ = 0 := by simp [wExtPS]
    have hw1 : wExtPS (0 : Fin 11).succ.succ = 0 := by simp [wExtPS]
    rw [hw0, hw1, mul_zero, mul_zero, zero_add, zero_add]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc1 : (c.succ.succ : Fin 12) = ⟨c.val + 2, by omega⟩ := by ext; simp
    have hc2 : wExtPS (c.succ.succ : Fin 12).succ = MvPowerSeries.X (Sum.inl c) := by
      simp [wExtPS]
    rw [hc2, hc1]; rfl
  simp_rw [hsingle, mul_add, Finset.sum_add_distrib]
  refine congrArg (· + _) ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hprod : invSubMat α * jSubMat α = 1 := invSubMat_mul_jSubMat hα
  have hterm : ∀ c : Fin 10,
      ∑ r : Fin 10, MvPowerSeries.C (invSubMat α i r) *
        (MvPowerSeries.C (jSubMat α r c) *
          (MvPowerSeries.X (Sum.inl c) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ)) =
      (if i = c then (1 : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) else 0) *
        (MvPowerSeries.X (Sum.inl c) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) := by
    intro c
    have hpull : ∑ r : Fin 10, MvPowerSeries.C (invSubMat α i r) *
        (MvPowerSeries.C (jSubMat α r c) *
          (MvPowerSeries.X (Sum.inl c) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ)) =
        MvPowerSeries.C (∑ r : Fin 10, invSubMat α i r * jSubMat α r c) *
          (MvPowerSeries.X (Sum.inl c) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by rw [map_mul]; ring
    rw [hpull]
    have hentry := congrFun (congrFun hprod i) c
    simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
    rw [hentry]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · simp
  · intro c _ hic; simp [hic.symm]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- The 2 left-kernel equations `G_m = ∑ s, L⁽ᵐ⁾_s C̃_s` in adapted coordinates. -/
private noncomputable def leftKernelEqPS {α : ℂ} (hα : Polynomial.eval α f13Complex = 0)
    (m : Fin 2) : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ :=
  let L := if m = 0 then l1Vec α else l2Vec α
  ∑ s : Fin 12, MvPowerSeries.C (L s) * adaptedCyclicPS hα s

/-- Explicit values of `l1Vec` and `l2Vec` at rows 10 and 11 (upper-triangular tail). -/
private lemma l1_l2_tail_entries (α : ℂ) :
    l1Vec α 10 = 0 ∧ l1Vec α 11 = 1 ∧ l2Vec α 10 = 1 ∧ l2Vec α 11 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold l1Vec; simp [l1Poly, evalList, denom]
  · unfold l1Vec; simp only [l1Poly, denom]; norm_num [evalList]
  · unfold l2Vec; simp only [l2Poly, denom]; norm_num [evalList]
  · unfold l2Vec; simp [l2Poly, evalList, denom]

/-- Ideal equality in adapted coordinates: `{C̃_s}` generates the same ideal as `{H_i} ∪ {G_m}`. -/
private lemma ideal_adaptedCyclic_eq_split {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) :
    Ideal.span (Set.range (adaptedCyclicPS hα)) =
    Ideal.span (Set.range (fun i : Fin 10 => MvPowerSeries.X (Sum.inl i) + regularRemPS hα i) ∪
                Set.range (leftKernelEqPS hα)) := by
  let I₁ := Ideal.span (Set.range (adaptedCyclicPS hα))
  let I₂ := Ideal.span
    (Set.range (fun i : Fin 10 => MvPowerSeries.X (Sum.inl i) + regularRemPS hα i) ∪
     Set.range (leftKernelEqPS hα))
  have h10 : ∀ r : Fin 10, adaptedCyclicPS hα ⟨r.val, by omega⟩ ∈ I₂ := by
    intro r
    have hmul : jSubMat α * invSubMat α = 1 := by
      have hdet : IsUnit (jSubMat α).det := by
        have h1 := congrArg Matrix.det (invSubMat_mul_jSubMat hα)
        rw [Matrix.det_mul, Matrix.det_one] at h1
        exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h1)
      have hinv : invSubMat α = (jSubMat α)⁻¹ := by
        calc invSubMat α = invSubMat α * 1 := (Matrix.mul_one _).symm
          _ = invSubMat α * (jSubMat α * (jSubMat α)⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ hdet]
          _ = (invSubMat α * jSubMat α) * (jSubMat α)⁻¹ := (Matrix.mul_assoc _ _ _).symm
          _ = (jSubMat α)⁻¹ := by rw [invSubMat_mul_jSubMat hα, Matrix.one_mul]
      rw [hinv, Matrix.mul_nonsing_inv _ hdet]
    have hrec : adaptedCyclicPS hα ⟨r.val, by omega⟩ =
        ∑ i : Fin 10, MvPowerSeries.C (jSubMat α r i) *
          (MvPowerSeries.X (Sum.inl i) + regularRemPS hα i) := by
      simp_rw [← regularEq_eq_X_add_rem hα, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ r' : Fin 10,
          ∑ i : Fin 10, MvPowerSeries.C (jSubMat α r i) *
            (MvPowerSeries.C (invSubMat α i r') * adaptedCyclicPS hα ⟨r'.val, by omega⟩) =
          (if r = r' then (1 : MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) else 0) *
            adaptedCyclicPS hα ⟨r'.val, by omega⟩ := by
        intro r'
        have hpull : ∑ i : Fin 10, MvPowerSeries.C (jSubMat α r i) *
            (MvPowerSeries.C (invSubMat α i r') * adaptedCyclicPS hα ⟨r'.val, by omega⟩) =
            MvPowerSeries.C (∑ i : Fin 10, jSubMat α r i * invSubMat α i r') *
              adaptedCyclicPS hα ⟨r'.val, by omega⟩ := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
        rw [hpull]
        have hentry := congrFun (congrFun hmul r) r'
        simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
        rw [hentry]
        split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_univ r) hnot
    rw [hrec]
    exact Ideal.sum_mem I₂ fun i _ => Ideal.mul_mem_left I₂ _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
  have htail := l1_l2_tail_entries α
  have hsum12 : ∀ (f : Fin 12 → MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ),
      ∑ s : Fin 12, f s =
        (∑ r : Fin 10, f ⟨r.val, by omega⟩) + f 10 + f 11 := by
    intro f
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rfl
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    by_cases hs : s.val < 10
    · exact h10 ⟨s.val, hs⟩
    · have hs1011 : s = 10 ∨ s = 11 := by
        have hlt := s.isLt
        by_cases h10' : s.val = 10
        · left; exact Fin.ext h10'
        · right; exact Fin.ext (by omega)
      rcases hs1011 with rfl | rfl
      · have hG1 : leftKernelEqPS hα 1 =
            (∑ r : Fin 10, MvPowerSeries.C (l2Vec α ⟨r.val, by omega⟩) *
              adaptedCyclicPS hα ⟨r.val, by omega⟩) + adaptedCyclicPS hα 10 := by
          unfold leftKernelEqPS
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          rw [hsum12, htail.2.2.1, htail.2.2.2]
          simp
        have heq : adaptedCyclicPS hα 10 = leftKernelEqPS hα 1 -
            ∑ r : Fin 10, MvPowerSeries.C (l2Vec α ⟨r.val, by omega⟩) *
              adaptedCyclicPS hα ⟨r.val, by omega⟩ := by
          rw [hG1]; ring
        rw [heq]
        refine I₂.sub_mem (Ideal.subset_span (Or.inr ⟨1, rfl⟩)) ?_
        exact Ideal.sum_mem I₂ fun r _ => Ideal.mul_mem_left I₂ _ (h10 r)
      · have hG0 : leftKernelEqPS hα 0 =
            (∑ r : Fin 10, MvPowerSeries.C (l1Vec α ⟨r.val, by omega⟩) *
              adaptedCyclicPS hα ⟨r.val, by omega⟩) + adaptedCyclicPS hα 11 := by
          unfold leftKernelEqPS
          simp only [↓reduceIte]
          rw [hsum12, htail.1, htail.2.1]
          simp
        have heq : adaptedCyclicPS hα 11 = leftKernelEqPS hα 0 -
            ∑ r : Fin 10, MvPowerSeries.C (l1Vec α ⟨r.val, by omega⟩) *
              adaptedCyclicPS hα ⟨r.val, by omega⟩ := by
          rw [hG0]; ring
        rw [heq]
        refine I₂.sub_mem (Ideal.subset_span (Or.inr ⟨0, rfl⟩)) ?_
        exact Ideal.sum_mem I₂ fun r _ => Ideal.mul_mem_left I₂ _ (h10 r)
  · rw [Ideal.span_le]
    rintro x (⟨i, rfl⟩ | ⟨m, rfl⟩)
    · dsimp only
      rw [← regularEq_eq_X_add_rem hα i]
      exact Ideal.sum_mem I₁ fun r _ => Ideal.mul_mem_left I₁ _ (Ideal.subset_span ⟨_, rfl⟩)
    · unfold leftKernelEqPS
      exact Ideal.sum_mem I₁ fun s _ => Ideal.mul_mem_left I₁ _ (Ideal.subset_span ⟨s, rfl⟩)

/-- The reduced bivariate Lyapunov–Schmidt power series `F_m(η) = G_m(φ(η), η)` (`m : Fin 2`)
    obtained by formally eliminating the 10 regular coordinates from the 12-variable cyclic-13 system. -/
noncomputable def reducedLSSeries {α : ℂ} (hα : Polynomial.eval α f13Complex = 0)
    (m : Fin 2) : MvPowerSeries (Fin 2) ℂ :=
  (leftKernelEqPS hα m).subst (Sum.elim (picardLimit (regularRemPS hα)) MvPowerSeries.X)

/-- Exact quadratic leading term of `reducedLSSeries hα m`:
    `F_m(u, v) = (1/2) Q_m(u, v) + O(3)` with `Q_m` given verbatim by `lsQuadAA / lsQuadAB / lsQuadBB`. -/
theorem reducedLSSeries_hasOrderAtLeast_three {α : ℂ} (hα : Polynomial.eval α f13Complex = 0)
    (m : Fin 2) :
    HasOrderAtLeast 3
      (reducedLSSeries hα m - MvPowerSeries.C (1 / 2 : ℂ) *
        quadPS (lsQuadAA m α) (lsQuadAB m α) (lsQuadBB m α)) := by
  let φ := picardLimit (regularRemPS hα)
  have hφ : ∀ i, (2 : ℕ∞) ≤ (φ i).order := two_le_order_picardLimit (two_le_order_regularRemPS hα)
  let σSub : Fin 10 ⊕ Fin 2 → MvPowerSeries (Fin 2) ℂ := Sum.elim φ MvPowerSeries.X
  have hσ_ord : ∀ s, (1 : ℕ∞) ≤ (σSub s).order := fun s => by
    cases s with
    | inl i => exact le_trans (by norm_num : (1 : ℕ∞) ≤ 2) (hφ i)
    | inr k => exact one_le_order_X k
  have hσ := hasSubst_of_one_le_order hσ_ord
  let L : Fin 12 → ℂ := if m = 0 then l1Vec α else l2Vec α
  have hL : L ᵥ* logJacobian (pointX α) = 0 := by
    fin_cases m
    · exact (l1_l2_in_left_ker_logJacobian hα).1
    · exact (l1_l2_in_left_ker_logJacobian hα).2
  let ξ : Fin 13 → MvPowerSeries (Fin 2) ℂ :=
    fun j => MvPowerSeries.substAlgHom hσ (adaptedXiPS α j)
  let u : Fin 13 → MvPowerSeries (Fin 2) ℂ :=
    fun j => MvPowerSeries.substAlgHom hσ (adaptedUPS hα j)
  have hξ0 : ξ 0 = 0 := by simp only [ξ, adaptedXiPS_zero, map_zero]
  have hu : ∀ j, (1 + ξ j) * u j = 1 := by
    intro j
    have h := congrArg (MvPowerSeries.substAlgHom hσ) (adaptedXiPS_mul_u hα j)
    simpa [ξ, u, map_mul, map_add, map_one] using h
  have hF_eq : reducedLSSeries hα m =
      ∑ s : Fin 12, MvPowerSeries.C (L s) *
        ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
          ((1 + ξ (j + s.succ)) * u j) := by
    unfold reducedLSSeries leftKernelEqPS
    rw [← MvPowerSeries.substAlgHom_apply hσ, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, substAlgHom_C' hσ, adaptedCyclicPS_eq_sum hα s, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ξ, u, map_mul, map_add, map_one, substAlgHom_C' hσ]
  have hcub := leftKernel_cyclicSum_cubic_decomp (A := MvPowerSeries (Fin 2) ℂ) hα L hL ξ u hξ0 hu
  simp only [algebraMap_eq_C] at hcub
  rw [hF_eq, hcub]
  -- Split ξ j = v j + lin j, where v j has order ≥ 2 and lin j = E¹_j X₀ + E²_j X₁
  let v : Fin 13 → MvPowerSeries (Fin 2) ℂ := fun j => MvPowerSeries.substAlgHom hσ (wExtPS j)
  let lin : Fin 13 → MvPowerSeries (Fin 2) ℂ := fun j =>
    MvPowerSeries.C (e1Full α j) * MvPowerSeries.X 0 +
    MvPowerSeries.C (e2Full α j) * MvPowerSeries.X 1
  have hξ_split : ∀ j, ξ j = v j + lin j := by
    intro j
    simp only [ξ, v, lin, adaptedXiPS, map_add, map_mul, substAlgHom_C' hσ,
      MvPowerSeries.substAlgHom_X, σSub, Sum.elim_inr]
    ring
  have hv_ord : ∀ j, (2 : ℕ∞) ≤ (v j).order := by
    intro j; unfold v wExtPS
    split_ifs with h
    · simp only [MvPowerSeries.substAlgHom_X, σSub, Sum.elim_inl]
      exact hφ _
    · rw [map_zero]; simp
  have hlin_ord : ∀ j, (1 : ℕ∞) ≤ (lin j).order := fun j =>
    nat_le_order_add (nat_le_order_mul_left _ (one_le_order_X 0))
      (nat_le_order_mul_left _ (one_le_order_X 1))
  have hξ_ord : ∀ j, (1 : ℕ∞) ≤ (ξ j).order := fun j => by
    rw [hξ_split j]
    exact nat_le_order_add (le_trans (by norm_num : (1 : ℕ∞) ≤ 2) (hv_ord j)) (hlin_ord j)
  -- Identify the pure quadratic sum with quadPS (lsQuadAA m α) (lsQuadAB m α) (lsQuadBB m α)
  have hquad_eq :
      ∑ s : Fin 12, MvPowerSeries.C (L s) *
        ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
          (lin (j + s.succ) - lin j) ^ 2 =
      quadPS (lsQuadAA m α) (lsQuadAB m α) (lsQuadBB m α) := by
    have hsq : ∀ s : Fin 12, ∀ j : Fin 13,
        MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) * (lin (j + s.succ) - lin j) ^ 2 =
        MvPowerSeries.C ((pointX α (j + s.succ) / pointX α j) *
          (e1Full α (j + s.succ) - e1Full α j) ^ 2) * MvPowerSeries.X 0 ^ 2 +
        MvPowerSeries.C ((pointX α (j + s.succ) / pointX α j) *
          (2 * (e1Full α (j + s.succ) - e1Full α j) * (e2Full α (j + s.succ) - e2Full α j))) *
          MvPowerSeries.X 0 * MvPowerSeries.X 1 +
        MvPowerSeries.C ((pointX α (j + s.succ) / pointX α j) *
          (e2Full α (j + s.succ) - e2Full α j) ^ 2) * MvPowerSeries.X 1 ^ 2 := by
      intro s j
      simp only [lin, map_mul, map_sub, map_pow, map_ofNat]
      ring
    simp_rw [hsq, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← map_sum]
    have hA : ∑ s : Fin 12, MvPowerSeries.C (L s) *
          (MvPowerSeries.C (∑ j : Fin 13, (pointX α (j + s.succ) / pointX α j) *
            (e1Full α (j + s.succ) - e1Full α j) ^ 2) *
            (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℂ) ^ 2) =
        MvPowerSeries.C (lsQuadAA m α) * (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℂ) ^ 2 := by
      rw [lsQuadAA, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by rw [map_mul, mul_assoc]
    have hB : ∑ s : Fin 12, MvPowerSeries.C (L s) *
          (MvPowerSeries.C (∑ j : Fin 13, (pointX α (j + s.succ) / pointX α j) *
            (2 * (e1Full α (j + s.succ) - e1Full α j) *
              (e2Full α (j + s.succ) - e2Full α j))) *
            (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℂ) *
            (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℂ)) =
        MvPowerSeries.C (lsQuadAB m α) *
          (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℂ) *
          (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℂ) := by
      rw [lsQuadAB, map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by rw [map_mul]; ring
    have hC : ∑ s : Fin 12, MvPowerSeries.C (L s) *
          (MvPowerSeries.C (∑ j : Fin 13, (pointX α (j + s.succ) / pointX α j) *
            (e2Full α (j + s.succ) - e2Full α j) ^ 2) *
            (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℂ) ^ 2) =
        MvPowerSeries.C (lsQuadBB m α) * (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℂ) ^ 2 := by
      rw [lsQuadBB, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by rw [map_mul, mul_assoc]
    rw [quadPS]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hA hB) hC
  -- Show the difference has order ≥ 3
  have hord3 : (3 : ℕ∞) ≤
      (MvPowerSeries.C (1 / 2 : ℂ) *
        (∑ s : Fin 12, MvPowerSeries.C (L s) *
          ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
            (ξ (j + s.succ) - ξ j) ^ 2) +
       ∑ s : Fin 12, MvPowerSeries.C (L s) *
        ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
          ((ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j) -
       MvPowerSeries.C (1 / 2 : ℂ) *
        quadPS (lsQuadAA m α) (lsQuadAB m α) (lsQuadBB m α)).order := by
    rw [← hquad_eq]
    have hrearr :
        MvPowerSeries.C (1 / 2 : ℂ) *
          (∑ s : Fin 12, MvPowerSeries.C (L s) *
            ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
              (ξ (j + s.succ) - ξ j) ^ 2) +
        ∑ s : Fin 12, MvPowerSeries.C (L s) *
          ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
            ((ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j) -
        MvPowerSeries.C (1 / 2 : ℂ) *
          (∑ s : Fin 12, MvPowerSeries.C (L s) *
            ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
              (lin (j + s.succ) - lin j) ^ 2) =
        MvPowerSeries.C (1 / 2 : ℂ) *
          (∑ s : Fin 12, MvPowerSeries.C (L s) *
            ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
              ((v (j + s.succ) - v j) *
                ((v (j + s.succ) - v j) + 2 * (lin (j + s.succ) - lin j)))) +
        ∑ s : Fin 12, MvPowerSeries.C (L s) *
          ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
            ((ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j) := by
      have hdiff_sq : ∀ s : Fin 12, ∀ j : Fin 13,
          (ξ (j + s.succ) - ξ j) ^ 2 - (lin (j + s.succ) - lin j) ^ 2 =
          (v (j + s.succ) - v j) * ((v (j + s.succ) - v j) + 2 * (lin (j + s.succ) - lin j)) := by
        intro s j; rw [hξ_split (j + s.succ), hξ_split j]; ring
      have h1 : (∑ s : Fin 12, MvPowerSeries.C (L s) *
            ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
              (ξ (j + s.succ) - ξ j) ^ 2) -
          (∑ s : Fin 12, MvPowerSeries.C (L s) *
            ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
              (lin (j + s.succ) - lin j) ^ 2) =
          ∑ s : Fin 12, MvPowerSeries.C (L s) *
            ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
              ((v (j + s.succ) - v j) *
                ((v (j + s.succ) - v j) + 2 * (lin (j + s.succ) - lin j))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_sub, hdiff_sq s j]
      calc _ = MvPowerSeries.C (1 / 2 : ℂ) *
            ((∑ s : Fin 12, MvPowerSeries.C (L s) *
                ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
                  (ξ (j + s.succ) - ξ j) ^ 2) -
             (∑ s : Fin 12, MvPowerSeries.C (L s) *
                ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
                  (lin (j + s.succ) - lin j) ^ 2)) +
            ∑ s : Fin 12, MvPowerSeries.C (L s) *
              ∑ j : Fin 13, MvPowerSeries.C (pointX α (j + s.succ) / pointX α j) *
                ((ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j) := by ring
        _ = _ := by rw [h1]
    rw [hrearr]
    refine nat_le_order_add ?_ ?_
    · refine nat_le_order_mul_left _ (nat_le_order_sum Finset.univ _ fun s _ =>
        nat_le_order_mul_left _ (nat_le_order_sum Finset.univ _ fun j _ =>
          nat_le_order_mul_left _ ?_))
      have hdv : (2 : ℕ∞) ≤ (v (j + s.succ) - v j).order :=
        nat_le_order_sub (hv_ord _) (hv_ord _)
      have hdl : (1 : ℕ∞) ≤ (lin (j + s.succ) - lin j).order :=
        nat_le_order_sub (hlin_ord _) (hlin_ord _)
      have hfac2 : (1 : ℕ∞) ≤ ((v (j + s.succ) - v j) + 2 * (lin (j + s.succ) - lin j)).order :=
        nat_le_order_add (le_trans (by norm_num : (1 : ℕ∞) ≤ 2) hdv)
          (nat_le_order_mul_left 2 hdl)
      exact nat_add_le_order_mul hdv hfac2
    · refine nat_le_order_sum Finset.univ _ fun s _ =>
        nat_le_order_mul_left _ (nat_le_order_sum Finset.univ _ fun j _ =>
          nat_le_order_mul_left _ (nat_le_order_mul_right _ ?_))
      have hcub1 : (3 : ℕ∞) ≤ (ξ (j + s.succ) * ξ j ^ 2).order := by
        rw [pow_two]
        exact nat_add_le_order_mul (hξ_ord _) (nat_add_le_order_mul (hξ_ord j) (hξ_ord j))
      have hcub2 : (3 : ℕ∞) ≤ (ξ j ^ 3).order := by
        rw [pow_succ, pow_two]
        exact nat_add_le_order_mul (nat_add_le_order_mul (hξ_ord j) (hξ_ord j)) (hξ_ord j)
      exact nat_le_order_sub hcub1 hcub2
  intro d hd
  have hdeg : d.degree < 3 := by
    change ∑ i ∈ d.support, d i < 3
    have hsum : ∑ i ∈ d.support, d i = d 0 + d 1 := by
      have := Finsupp.sum_fintype d (fun _ n => n) (fun _ => rfl)
      rw [Fin.sum_univ_two] at this
      exact this
    rw [hsum]
    exact hd
  exact coeff_eq_zero_of_nat_le_order hord3 hdeg

/-- **Exact 12-Variable-to-2-Variable Local Algebra Isomorphism**:
    For every complex root `α` of `f₁₃`, the 12-variable formal local algebra of the cyclic-13
    system at `pointZ α` is isomorphic as a `ℂ`-algebra to `ℂ[[u, v]] / (F₀, F₁)` where
    `F_m = (1/2) Q_m(u, v) + O(3)`. -/
noncomputable def cyclic13_local_algebra_iso {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) :
    (MvPowerSeries (Fin 12) ℂ ⧸
      Ideal.span (Set.range fun s : Fin 12 => (shiftedCyclicPoly α s : MvPowerSeries (Fin 12) ℂ))) ≃ₐ[ℂ]
    (MvPowerSeries (Fin 2) ℂ ⧸
      Ideal.span ({reducedLSSeries hα 0, reducedLSSeries hα 1} : Set (MvPowerSeries (Fin 2) ℂ))) := by
  let e1 := Ideal.quotientEquivAlgOfEq ℂ (ideal_shiftedCyclicPoly_eq_shiftedCyclicPS hα)
  have hmap : Ideal.span (Set.range (adaptedCyclicPS hα)) =
      (Ideal.span (Set.range (shiftedCyclicPS α))).map
        (adaptedCoordEquiv hα : MvPowerSeries (Fin 12) ℂ →+* MvPowerSeries (Fin 10 ⊕ Fin 2) ℂ) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  let e2 := Ideal.quotientEquivAlg _ _ (adaptedCoordEquiv hα) hmap
  let e3 := Ideal.quotientEquivAlgOfEq ℂ (ideal_adaptedCyclic_eq_split hα)
  let e4 := formal_elimination_equiv (regularRemPS hα) (two_le_order_regularRemPS hα)
    (leftKernelEqPS hα)
  have hpair : Set.range (fun m : Fin 2 =>
      (leftKernelEqPS hα m).subst (Sum.elim (picardLimit (regularRemPS hα)) MvPowerSeries.X)) =
      ({reducedLSSeries hα 0, reducedLSSeries hα 1} : Set (MvPowerSeries (Fin 2) ℂ)) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, reducedLSSeries]
    constructor
    · rintro ⟨m, rfl⟩; fin_cases m <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  let e5 := Ideal.quotientEquivAlgOfEq ℂ (congrArg Ideal.span hpair)
  exact (((e1.trans e2).trans e3).trans e4).trans e5

/-- **Exact 12-Variable Local Intersection Multiplicity 4** (polynomial presentation):
    For every root `α : ℂ` of `f₁₃`, the 12-variable formal local algebra of the shifted
    cyclic-13 polynomial system at `pointZ α` has exact `ℂ`-vector-space dimension `4`. -/
theorem cyclic13_local_multiplicity_four {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) :
    Module.finrank ℂ (MvPowerSeries (Fin 12) ℂ ⧸
      Ideal.span (Set.range fun s : Fin 12 => (shiftedCyclicPoly α s : MvPowerSeries (Fin 12) ℂ))) = 4 := by
  rw [LinearEquiv.finrank_eq (cyclic13_local_algebra_iso hα).toLinearEquiv]
  exact (exact_local_multiplicity_four hα).2 (reducedLSSeries hα 0) (reducedLSSeries hα 1)
    (reducedLSSeries_hasOrderAtLeast_three hα 0) (reducedLSSeries_hasOrderAtLeast_three hα 1)

/-- **Exact 12-Variable Local Intersection Multiplicity 4** (formal Taylor series presentation). -/
theorem cyclic13_local_multiplicity_four_ps {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) :
    Module.finrank ℂ (MvPowerSeries (Fin 12) ℂ ⧸
      Ideal.span (Set.range fun s : Fin 12 => shiftedCyclicPS α s)) = 4 := by
  rw [← ideal_shiftedCyclicPoly_eq_shiftedCyclicPS hα]
  exact cyclic13_local_multiplicity_four hα

end LocalMultiplicity4

/-! ## Section 5: Topological Isolation of `pointZ α` in `ℂ¹²` -/

section TopologicalIsolation

/-- Sylvester cubic decomposition identity in `ℂ`: expresses `η₀³` and `η₁³` as explicit
    linear combinations of `Q₀(η₀, η₁)` and `Q₁(η₀, η₁)` whenever `Res(Q₀, Q₁) ≠ 0`. -/
private lemma complex_cubic_decomp {a₁ b₁ c₁ a₂ b₂ c₂ : ℂ}
    (hres : quadResultant a₁ b₁ c₁ a₂ b₂ c₂ ≠ 0) (η₀ η₁ : ℂ) :
    let w0 := cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0
    let w3 := cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3
    let q1 := a₁ * η₀ ^ 2 + b₁ * η₀ * η₁ + c₁ * η₁ ^ 2
    let q2 := a₂ * η₀ ^ 2 + b₂ * η₀ * η₁ + c₂ * η₁ ^ 2
    η₀ ^ 3 = (w0 0 * η₀ + w0 1 * η₁) * q1 + (w0 2 * η₀ + w0 3 * η₁) * q2 ∧
    η₁ ^ 3 = (w3 0 * η₀ + w3 1 * η₁) * q1 + (w3 2 * η₀ + w3 3 * η₁) * q2 := by
  have h0 := cubicDecomp_spec hres 0
  have h3 := cubicDecomp_spec hres 3
  simp only [↓reduceIte, show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide] at h0 h3
  dsimp only
  refine ⟨?_, ?_⟩
  · have hlin :
        (cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0 0 * η₀ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0 1 * η₁) *
          (a₁ * η₀ ^ 2 + b₁ * η₀ * η₁ + c₁ * η₁ ^ 2) +
        (cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0 2 * η₀ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0 3 * η₁) *
          (a₂ * η₀ ^ 2 + b₂ * η₀ * η₁ + c₂ * η₁ ^ 2) =
        (cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0 0 * a₁ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0 2 * a₂) * η₀ ^ 3 +
        (cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0 0 * b₁ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0 1 * a₁ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0 2 * b₂ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0 3 * a₂) * (η₀ ^ 2 * η₁) +
        (cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0 0 * c₁ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0 1 * b₁ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0 2 * c₂ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0 3 * b₂) * (η₀ * η₁ ^ 2) +
        (cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0 1 * c₁ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 0 3 * c₂) * η₁ ^ 3 := by ring
    rw [hlin, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]; ring
  · have hlin :
        (cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3 0 * η₀ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3 1 * η₁) *
          (a₁ * η₀ ^ 2 + b₁ * η₀ * η₁ + c₁ * η₁ ^ 2) +
        (cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3 2 * η₀ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3 3 * η₁) *
          (a₂ * η₀ ^ 2 + b₂ * η₀ * η₁ + c₂ * η₁ ^ 2) =
        (cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3 0 * a₁ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3 2 * a₂) * η₀ ^ 3 +
        (cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3 0 * b₁ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3 1 * a₁ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3 2 * b₂ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3 3 * a₂) * (η₀ ^ 2 * η₁) +
        (cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3 0 * c₁ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3 1 * b₁ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3 2 * c₂ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3 3 * b₂) * (η₀ * η₁ ^ 2) +
        (cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3 1 * c₁ +
          cubicDecompCoeffs a₁ b₁ c₁ a₂ b₂ c₂ 3 3 * c₂) * η₁ ^ 3 := by ring
    rw [hlin, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]; ring

/-- Helper avoiding higher-order unification on explicit finite sums. -/
private lemma single_le_one_add_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (i : ι) : f i ≤ 1 + ∑ j : ι, f j := by
  have h := Finset.single_le_sum (f := f) (fun j _ => hf j) (Finset.mem_univ i)
  linarith

/-- Uniform double-sum norm bound `‖∑ i, a i * ∑ j, b i j * c i j‖ ≤ A * B * C`. -/
private lemma weighted_double_sum_norm_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a : ι₁ → ℂ) (b : ι₁ → ι₂ → ℂ) (c : ι₁ → ι₂ → ℂ) (A B C : ℝ)
    (ha : ∑ i : ι₁, ‖a i‖ ≤ A) (hb : ∀ i, ∑ j : ι₂, ‖b i j‖ ≤ B)
    (hc : ∀ i j, ‖c i j‖ ≤ C) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ‖∑ i : ι₁, a i * ∑ j : ι₂, b i j * c i j‖ ≤ A * B * C := by
  calc ‖∑ i : ι₁, a i * ∑ j : ι₂, b i j * c i j‖
      ≤ ∑ i : ι₁, ‖a i * ∑ j : ι₂, b i j * c i j‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι₁, ‖a i‖ * (B * C) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖∑ j : ι₂, b i j * c i j‖
            ≤ ∑ j : ι₂, ‖b i j * c i j‖ := norm_sum_le _ _
          _ ≤ ∑ j : ι₂, ‖b i j‖ * C := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hc i j) (norm_nonneg _)
          _ = (∑ j : ι₂, ‖b i j‖) * C := (Finset.sum_mul _ _ _).symm
          _ ≤ B * C := mul_le_mul_of_nonneg_right (hb i) hC
    _ = (∑ i : ι₁, ‖a i‖) * (B * C) := (Finset.sum_mul _ _ _).symm
    _ ≤ A * (B * C) := mul_le_mul_of_nonneg_right ha (mul_nonneg hB hC)
    _ = A * B * C := by ring

/-- Core topological isolation argument given opaque positive norm bounds at `α`. -/
private lemma cyclic13_root_isolated_of_bounds {α : ℂ} (hα : Polynomial.eval α f13Complex = 0)
    (M_zinv M_E M_R M_inv M_L M_sylv : ℝ)
    (hM_zinv : 0 < M_zinv) (hM_E : 0 < M_E) (hM_R : 0 < M_R)
    (hM_inv : 0 < M_inv) (hM_L : 0 < M_L) (hM_sylv : 0 < M_sylv)
    (hzk_le : ∀ k : Fin 12, ‖(pointZ α k)⁻¹‖ ≤ M_zinv)
    (hE_le : ∀ j : Fin 13, ‖e1Full α j‖ + ‖e2Full α j‖ ≤ M_E)
    (hR_le : ∀ s : Fin 12, ∑ j : Fin 13, ‖pointX α (j + s.succ) / pointX α j‖ ≤ M_R)
    (hinv_le : ∀ i : Fin 10, ∑ r : Fin 10, ‖invSubMat α i r‖ ≤ M_inv)
    (hL_le : ∀ m : Fin 2, ∑ s : Fin 12, ‖(if m = 0 then l1Vec α else l2Vec α) s‖ ≤ M_L)
    (hsylv_row : ∀ j : Fin 4,
      ∑ i : Fin 4, ‖cubicDecompCoeffs (lsQuadAA 0 α) (lsQuadAB 0 α) (lsQuadBB 0 α)
        (lsQuadAA 1 α) (lsQuadAB 1 α) (lsQuadBB 1 α) j i‖ ≤ M_sylv) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 12 → ℂ,
      (∀ k : Fin 12, ‖w k - pointZ α k‖ < ε) →
      (∀ s : Fin 12, cyclicSystem w s = 0) →
      w = pointZ α := by
  let x := pointX α
  let z := pointZ α
  have hx_ne : ∀ j : Fin 13, x j ≠ 0 := pointX_ne_zero hα
  have hz_ne : ∀ k : Fin 12, z k ≠ 0 := fun k => hx_ne k.succ
  let K₁ : ℝ := 4 * M_inv * M_R
  have hK₁ : 0 < K₁ := by positivity
  let K₂ : ℝ := 4 * K₁ * M_E ^ 2
  have hK₂ : 0 < K₂ := by positivity
  let K₃ : ℝ := M_L * M_R * (4 * K₂ ^ 2 + 8 * K₂ * M_E + 8 * (K₂ + M_E) ^ 3)
  have hK₃ : 0 < K₃ := by positivity
  let ε : ℝ := min (1 / (2 * M_zinv))
    (min (1 / (4 * K₁ * (1 + M_E) * M_zinv)) (1 / (2 * M_sylv * K₃ * M_zinv)))
  have hε_pos : 0 < ε := by
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨ε, hε_pos, fun w hw_close hw_sys => ?_⟩
  -- Define logarithmic perturbation ξ and split into (v, η)
  let ξ : Fin 13 → ℂ := Fin.cases 0 (fun k => (w k - z k) * (z k)⁻¹)
  have hξ0 : ξ 0 = 0 := rfl
  let η₀ : ℂ := ξ 1
  let η₁ : ℂ := ξ 2
  let η_max : ℝ := max ‖η₀‖ ‖η₁‖
  let v : Fin 10 → ℂ := fun i =>
    ξ ⟨i.val + 3, by omega⟩ - e1Vec α ⟨i.val + 2, by omega⟩ * η₀ -
    e2Vec α ⟨i.val + 2, by omega⟩ * η₁
  let vExt : Fin 13 → ℂ := fun j => if h : 3 ≤ j.val then v ⟨j.val - 3, by omega⟩ else 0
  let ξ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 13 => ‖ξ j‖)
  let v_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 10 => ‖v i‖)
  have hξ_le : ∀ j : Fin 13, ‖ξ j‖ ≤ ξ_max :=
    fun j => Finset.le_sup' (fun j : Fin 13 => ‖ξ j‖) (Finset.mem_univ j)
  have hv_le : ∀ i : Fin 10, ‖v i‖ ≤ v_max :=
    fun i => Finset.le_sup' (fun i : Fin 10 => ‖v i‖) (Finset.mem_univ i)
  have hvExt_le : ∀ j : Fin 13, ‖vExt j‖ ≤ v_max := by
    intro j; unfold vExt; split_ifs
    · exact hv_le _
    · simp only [norm_zero]
      exact le_trans (norm_nonneg (v 0)) (hv_le 0)
  have hξ_max_nonneg : 0 ≤ ξ_max := le_trans (norm_nonneg (ξ 0)) (hξ_le 0)
  have hv_max_nonneg : 0 ≤ v_max := le_trans (norm_nonneg (v 0)) (hv_le 0)
  have hη_max_nonneg : 0 ≤ η_max := le_trans (norm_nonneg η₀) (le_max_left _ _)
  have hη_le_ξ : η_max ≤ ξ_max := max_le (hξ_le 1) (hξ_le 2)
  -- Bound ξ_max < M_zinv * ε and ≤ 1/2
  have hξ_lt : ξ_max < M_zinv * ε := by
    dsimp only [ξ_max]
    rw [Finset.sup'_lt_iff]
    intro j _
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [ξ, Fin.cases_zero, norm_zero]; positivity
    · simp only [ξ, Fin.cases_succ, norm_mul]
      calc ‖w k - z k‖ * ‖(z k)⁻¹‖
          ≤ ‖w k - z k‖ * M_zinv := mul_le_mul_of_nonneg_left (hzk_le k) (norm_nonneg _)
        _ < ε * M_zinv := mul_lt_mul_of_pos_right (hw_close k) hM_zinv
        _ = M_zinv * ε := mul_comm _ _
  have hε1 : ε ≤ 1 / (2 * M_zinv) := min_le_left _ _
  have hξ_half : ξ_max ≤ 1 / 2 := by
    have : M_zinv * ε ≤ 1 / 2 := by
      calc M_zinv * ε ≤ M_zinv * (1 / (2 * M_zinv)) := mul_le_mul_of_nonneg_left hε1 hM_zinv.le
        _ = 1 / 2 := by field_simp [hM_zinv.ne']
    linarith
  have hη_le_one : η_max ≤ 1 := by linarith
  -- Nonvanishing of 1 + ξ j and bound ‖(1 + ξ j)⁻¹‖ ≤ 2
  let u : Fin 13 → ℂ := fun j => (1 + ξ j)⁻¹
  have h1ξ_ge : ∀ j : Fin 13, (1 / 2 : ℝ) ≤ ‖1 + ξ j‖ := by
    intro j
    have htri := norm_sub_norm_le (1 : ℂ) (-ξ j)
    have hξj : ‖ξ j‖ ≤ 1 / 2 := le_trans (hξ_le j) hξ_half
    simp only [norm_one, norm_neg, sub_neg_eq_add] at htri
    linarith
  have h1ξ_ne : ∀ j : Fin 13, 1 + ξ j ≠ 0 := by
    intro j h0
    have := h1ξ_ge j
    rw [h0, norm_zero] at this
    linarith
  have hu : ∀ j : Fin 13, (1 + ξ j) * u j = 1 := fun j => mul_inv_cancel₀ (h1ξ_ne j)
  have hu_le : ∀ j : Fin 13, ‖u j‖ ≤ 2 := by
    intro j
    simp only [u, norm_inv]
    have hpos : (0 : ℝ) < ‖1 + ξ j‖ := lt_of_lt_of_le (by norm_num) (h1ξ_ge j)
    rw [inv_le_iff_one_le_mul₀ hpos]
    linarith [h1ξ_ge j]
  -- Exact identity ξ j = vExt j + e1Full α j * η₀ + e2Full α j * η₁
  have hξ_split : ∀ j : Fin 13, ξ j = vExt j + e1Full α j * η₀ + e2Full α j * η₁ := by
    intro j
    have hn := e1_e2_normalization α
    have hval : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ 3 ≤ j.val := by omega
    rcases hval with hj0 | hj1 | hj2 | hj3
    · have hj : j = 0 := Fin.ext hj0; subst hj
      simp [vExt, hξ0, hn.1, hn.2.2.2.1]
    · have hj : j = 1 := Fin.ext hj1; subst hj
      simp [vExt, η₀, hn.2.1, hn.2.2.2.2.1]
    · have hj : j = 2 := Fin.ext hj2; subst hj
      simp [vExt, η₁, hn.2.2.1, hn.2.2.2.2.2.1]
    · let i : Fin 10 := ⟨j.val - 3, by omega⟩
      have hji : j = ⟨i.val + 3, by omega⟩ := by ext; simp [i]; omega
      have hsucc : (⟨i.val + 2, by omega⟩ : Fin 12).succ = j := by ext; simp [i]; omega
      have hvE : vExt j = v i := by simp [vExt, hj3, i]
      rw [hvE]
      simp only [v, e1Vec, e2Vec, hsucc, ← hji]
      ring
  -- Connect extendOne w to x * (1 + ξ) and cyclicSystem w s = 0 to cyclicSum = 0
  have hext : ∀ j : Fin 13, extendOne w j = x j * (1 + ξ j) := by
    intro j; refine Fin.cases ?_ (fun k => ?_) j
    · simp [extendOne, x, pointX_zero, hξ0]
    · have hxk : pointX α k.succ ≠ 0 := hx_ne k.succ
      simp only [extendOne, Fin.cons_succ, ξ, Fin.cases_succ, x, z, pointZ]
      field_simp [hxk]; ring
  have hcsum0 : ∀ s : Fin 12,
      ∑ j : Fin 13, (x (j + s.succ) / x j) * ((1 + ξ (j + s.succ)) * u j) = 0 := by
    intro s
    have h0 := hw_sys s
    rw [← h0]
    simp only [cyclicSystem, cyclicF]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hext (j + s.succ), hext j]
    simp only [u]
    have hxj : x j ≠ 0 := hx_ne j
    have h1j : 1 + ξ j ≠ 0 := h1ξ_ne j
    field_simp [hxj, h1j]
  -- Step 1: ξ_max ≤ v_max + M_E * η_max and v_max ≤ (1 + M_E) * ξ_max
  have hξ_le_vη : ξ_max ≤ v_max + M_E * η_max := by
    dsimp only [ξ_max]
    rw [Finset.sup'_le_iff]
    intro j _
    rw [hξ_split j]
    have htri : ‖vExt j + e1Full α j * η₀ + e2Full α j * η₁‖ ≤
        ‖vExt j‖ + ‖e1Full α j‖ * ‖η₀‖ + ‖e2Full α j‖ * ‖η₁‖ := by
      calc ‖vExt j + e1Full α j * η₀ + e2Full α j * η₁‖
          ≤ ‖vExt j + e1Full α j * η₀‖ + ‖e2Full α j * η₁‖ := norm_add_le _ _
        _ ≤ ‖vExt j‖ + ‖e1Full α j * η₀‖ + ‖e2Full α j * η₁‖ := by
            linarith [norm_add_le (vExt j) (e1Full α j * η₀)]
        _ = ‖vExt j‖ + ‖e1Full α j‖ * ‖η₀‖ + ‖e2Full α j‖ * ‖η₁‖ := by simp
    have h1 : ‖e1Full α j‖ * ‖η₀‖ + ‖e2Full α j‖ * ‖η₁‖ ≤ M_E * η_max := by
      calc ‖e1Full α j‖ * ‖η₀‖ + ‖e2Full α j‖ * ‖η₁‖
          ≤ ‖e1Full α j‖ * η_max + ‖e2Full α j‖ * η_max := add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
        _ = (‖e1Full α j‖ + ‖e2Full α j‖) * η_max := by ring
        _ ≤ M_E * η_max := mul_le_mul_of_nonneg_right (hE_le j) hη_max_nonneg
    linarith [hvExt_le j]
  have hv_le_ξ : v_max ≤ (1 + M_E) * ξ_max := by
    dsimp only [v_max]
    rw [Finset.sup'_le_iff]
    intro i _
    have hsucc : (⟨i.val + 2, by omega⟩ : Fin 12).succ = ⟨i.val + 3, by omega⟩ := by ext; simp
    have htri : ‖v i‖ ≤ ‖ξ ⟨i.val + 3, by omega⟩‖ +
        ‖e1Full α ⟨i.val + 3, by omega⟩‖ * ‖η₀‖ + ‖e2Full α ⟨i.val + 3, by omega⟩‖ * ‖η₁‖ := by
      simp only [v, e1Vec, e2Vec, hsucc]
      calc ‖ξ ⟨i.val + 3, by omega⟩ - e1Full α ⟨i.val + 3, by omega⟩ * η₀ -
              e2Full α ⟨i.val + 3, by omega⟩ * η₁‖
          ≤ ‖ξ ⟨i.val + 3, by omega⟩ - e1Full α ⟨i.val + 3, by omega⟩ * η₀‖ +
              ‖e2Full α ⟨i.val + 3, by omega⟩ * η₁‖ := norm_sub_le _ _
        _ ≤ ‖ξ ⟨i.val + 3, by omega⟩‖ + ‖e1Full α ⟨i.val + 3, by omega⟩ * η₀‖ +
              ‖e2Full α ⟨i.val + 3, by omega⟩ * η₁‖ := by
            linarith [norm_sub_le (ξ ⟨i.val + 3, by omega⟩) (e1Full α ⟨i.val + 3, by omega⟩ * η₀)]
        _ = _ := by simp
    have h1 : ‖e1Full α ⟨i.val + 3, by omega⟩‖ * ‖η₀‖ +
        ‖e2Full α ⟨i.val + 3, by omega⟩‖ * ‖η₁‖ ≤ M_E * ξ_max := by
      calc _ ≤ ‖e1Full α ⟨i.val + 3, by omega⟩‖ * ξ_max +
              ‖e2Full α ⟨i.val + 3, by omega⟩‖ * ξ_max := add_le_add
            (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) hη_le_ξ) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hη_le_ξ) (norm_nonneg _))
        _ = (‖e1Full α ⟨i.val + 3, by omega⟩‖ + ‖e2Full α ⟨i.val + 3, by omega⟩‖) * ξ_max := by ring
        _ ≤ M_E * ξ_max := mul_le_mul_of_nonneg_right (hE_le _) hξ_max_nonneg
    linarith [hξ_le ⟨i.val + 3, by omega⟩]
  -- Step 2: Regular equations yield v_max ≤ K₁ * ξ_max², hence v_max ≤ K₂ * η_max²
  have hv_quad : v_max ≤ K₁ * ξ_max ^ 2 := by
    dsimp only [v_max]
    rw [Finset.sup'_le_iff]
    intro i _
    have hker := e1_e2_in_ker_logJacobian hα
    have hrow : ∀ r : Fin 10,
        (∑ c : Fin 10, jSubMat α r c * v c) =
        - ∑ j : Fin 13, (x (j + (⟨r.val, by omega⟩ : Fin 12).succ) / x j) *
            ((ξ j ^ 2 - ξ (j + (⟨r.val, by omega⟩ : Fin 12).succ) * ξ j) * u j) := by
      intro r
      have hq := cyclicSum_quad_decomp (A := ℂ) hα ξ u hξ0 hu ⟨r.val, by omega⟩
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at hq
      rw [hcsum0 ⟨r.val, by omega⟩] at hq
      have hlin : ∑ k : Fin 12, logJacobian x ⟨r.val, by omega⟩ k * ξ k.succ =
          ∑ c : Fin 10, jSubMat α r c * v c := by
        have hsp : ∑ k : Fin 12, logJacobian x ⟨r.val, by omega⟩ k * ξ k.succ =
            (∑ k : Fin 12, logJacobian x ⟨r.val, by omega⟩ k * vExt k.succ) +
            (∑ k : Fin 12, logJacobian x ⟨r.val, by omega⟩ k * e1Vec α k) * η₀ +
            (∑ k : Fin 12, logJacobian x ⟨r.val, by omega⟩ k * e2Vec α k) * η₁ := by
          simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hξ_split k.succ]; simp only [e1Vec, e2Vec]; ring
        have hk1 : ∑ k : Fin 12, logJacobian x ⟨r.val, by omega⟩ k * e1Vec α k = 0 := by
          simpa [Matrix.mulVec, dotProduct, x] using congrFun hker.1 ⟨r.val, by omega⟩
        have hk2 : ∑ k : Fin 12, logJacobian x ⟨r.val, by omega⟩ k * e2Vec α k = 0 := by
          simpa [Matrix.mulVec, dotProduct, x] using congrFun hker.2 ⟨r.val, by omega⟩
        rw [hsp, hk1, hk2, zero_mul, zero_mul, add_zero, add_zero,
          Fin.sum_univ_succ, Fin.sum_univ_succ]
        have hv0 : vExt (0 : Fin 12).succ = 0 := by simp [vExt]
        have hv1 : vExt (0 : Fin 11).succ.succ = 0 := by simp [vExt]
        rw [hv0, hv1, mul_zero, mul_zero, zero_add, zero_add]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hc1 : (c.succ.succ : Fin 12) = ⟨c.val + 2, by omega⟩ := by ext; simp
        have hc2 : vExt (c.succ.succ : Fin 12).succ = v c := by simp [vExt]
        rw [hc2, hc1]; rfl
      rw [hlin] at hq
      exact eq_neg_of_add_eq_zero_left hq.symm
    have hvi : v i = - ∑ r : Fin 10, invSubMat α i r *
        ∑ j : Fin 13, (x (j + (⟨r.val, by omega⟩ : Fin 12).succ) / x j) *
          ((ξ j ^ 2 - ξ (j + (⟨r.val, by omega⟩ : Fin 12).succ) * ξ j) * u j) := by
      have hmul := invSubMat_mul_jSubMat hα
      have hrec : ∑ r : Fin 10, invSubMat α i r * (∑ c : Fin 10, jSubMat α r c * v c) = v i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hterm : ∀ c : Fin 10,
            ∑ r : Fin 10, invSubMat α i r * (jSubMat α r c * v c) =
            (if i = c then (1 : ℂ) else 0) * v c := by
          intro c
          have hpull : ∑ r : Fin 10, invSubMat α i r * (jSubMat α r c * v c) =
              (∑ r : Fin 10, invSubMat α i r * jSubMat α r c) * v c := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
          rw [hpull]
          have hentry := congrFun (congrFun hmul i) c
          simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (· * v c) hentry
        simp_rw [hterm]
        rw [Finset.sum_eq_single i]
        · simp
        · intro c _ hic; simp [hic.symm]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      rw [← hrec]
      simp_rw [hrow, mul_neg, Finset.sum_neg_distrib]
    rw [hvi, norm_neg]
    have hbd := weighted_double_sum_norm_le
      (fun r : Fin 10 => invSubMat α i r)
      (fun r : Fin 10 => fun j : Fin 13 => x (j + (⟨r.val, by omega⟩ : Fin 12).succ) / x j)
      (fun r : Fin 10 => fun j : Fin 13 =>
        (ξ j ^ 2 - ξ (j + (⟨r.val, by omega⟩ : Fin 12).succ) * ξ j) * u j)
      M_inv M_R (4 * ξ_max ^ 2)
      (hinv_le i) (fun r => hR_le ⟨r.val, by omega⟩)
      (fun r j => by
        rw [norm_mul]
        have hdiff : ‖ξ j ^ 2 - ξ (j + (⟨r.val, by omega⟩ : Fin 12).succ) * ξ j‖ ≤
            2 * ξ_max ^ 2 := by
          calc ‖ξ j ^ 2 - ξ (j + (⟨r.val, by omega⟩ : Fin 12).succ) * ξ j‖
              ≤ ‖ξ j ^ 2‖ + ‖ξ (j + (⟨r.val, by omega⟩ : Fin 12).succ) * ξ j‖ := norm_sub_le _ _
            _ = ‖ξ j‖ ^ 2 + ‖ξ (j + (⟨r.val, by omega⟩ : Fin 12).succ)‖ * ‖ξ j‖ := by
                simp [norm_pow]
            _ ≤ ξ_max ^ 2 + ξ_max * ξ_max := add_le_add
                (pow_le_pow_left₀ (norm_nonneg _) (hξ_le j) 2)
                (mul_le_mul (hξ_le _) (hξ_le j) (norm_nonneg _) hξ_max_nonneg)
            _ = 2 * ξ_max ^ 2 := by ring
        calc ‖ξ j ^ 2 - ξ (j + (⟨r.val, by omega⟩ : Fin 12).succ) * ξ j‖ * ‖u j‖
            ≤ (2 * ξ_max ^ 2) * 2 :=
              mul_le_mul hdiff (hu_le j) (norm_nonneg _) (by positivity)
          _ = 4 * ξ_max ^ 2 := by ring)
      hM_R.le (by positivity)
    have hK1eq : M_inv * M_R * (4 * ξ_max ^ 2) = K₁ * ξ_max ^ 2 := by dsimp only [K₁]; ring
    linarith
  have hv_small : v_max ≤ 1 / (4 * K₁) := by
    have hε2 : ε ≤ 1 / (4 * K₁ * (1 + M_E) * M_zinv) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    calc v_max ≤ (1 + M_E) * ξ_max := hv_le_ξ
      _ ≤ (1 + M_E) * (M_zinv * ε) := mul_le_mul_of_nonneg_left hξ_lt.le (by linarith)
      _ ≤ (1 + M_E) * (M_zinv * (1 / (4 * K₁ * (1 + M_E) * M_zinv))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε2 hM_zinv.le) (by linarith)
      _ = 1 / (4 * K₁) := by
          have h1E : (1 + M_E) ≠ 0 := by linarith
          field_simp [hK₁.ne', h1E, hM_zinv.ne']
  have hv_le_η2 : v_max ≤ K₂ * η_max ^ 2 := by
    have hsq : ξ_max ^ 2 ≤ 2 * v_max ^ 2 + 2 * M_E ^ 2 * η_max ^ 2 := by
      have h1 : ξ_max ^ 2 ≤ (v_max + M_E * η_max) ^ 2 :=
        pow_le_pow_left₀ hξ_max_nonneg hξ_le_vη 2
      have h2 : 0 ≤ (v_max - M_E * η_max) ^ 2 := sq_nonneg _
      have hexp : (v_max + M_E * η_max) ^ 2 + (v_max - M_E * η_max) ^ 2 =
          2 * v_max ^ 2 + 2 * M_E ^ 2 * η_max ^ 2 := by ring
      linarith
    have hquad2 : v_max ≤ 2 * K₁ * v_max ^ 2 + 2 * K₁ * M_E ^ 2 * η_max ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq hK₁.le
      have hring : K₁ * (2 * v_max ^ 2 + 2 * M_E ^ 2 * η_max ^ 2) =
          2 * K₁ * v_max ^ 2 + 2 * K₁ * M_E ^ 2 * η_max ^ 2 := by ring
      linarith [hv_quad]
    have hhalf_v : 2 * K₁ * v_max ^ 2 ≤ (1 / 2) * v_max := by
      have h1 : 2 * K₁ * v_max ≤ 1 / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hv_small (by positivity : (0 : ℝ) ≤ 2 * K₁)
        have hcalc : 2 * K₁ * (1 / (4 * K₁)) = 1 / 2 := by field_simp [hK₁.ne']; norm_num
        linarith
      have hmul2 := mul_le_mul_of_nonneg_right h1 hv_max_nonneg
      have hring : 2 * K₁ * v_max * v_max = 2 * K₁ * v_max ^ 2 := by ring
      linarith
    have hK2def : 4 * K₁ * M_E ^ 2 * η_max ^ 2 = K₂ * η_max ^ 2 := rfl
    linarith
  have hξ_le_η : ξ_max ≤ (K₂ + M_E) * η_max := by
    have hη2 : η_max ^ 2 ≤ η_max := by
      have := mul_le_mul_of_nonneg_left hη_le_one hη_max_nonneg
      have hring : η_max * η_max = η_max ^ 2 := by ring
      linarith
    have hv1 : v_max ≤ K₂ * η_max := le_trans hv_le_η2 (mul_le_mul_of_nonneg_left hη2 hK₂.le)
    have hring : K₂ * η_max + M_E * η_max = (K₂ + M_E) * η_max := by ring
    linarith [hξ_le_vη]
  -- Step 3: Left-kernel equations yield ‖Q_m(η₀, η₁)‖ ≤ K₃ * η_max³
  let Qval : Fin 2 → ℂ := fun m =>
    lsQuadAA m α * η₀ ^ 2 + lsQuadAB m α * η₀ * η₁ + lsQuadBB m α * η₁ ^ 2
  have hQ_bound : ∀ m : Fin 2, ‖Qval m‖ ≤ K₃ * η_max ^ 3 := by
    intro m
    let L : Fin 12 → ℂ := if m = 0 then l1Vec α else l2Vec α
    have hL : L ᵥ* logJacobian x = 0 := by
      fin_cases m
      · exact (l1_l2_in_left_ker_logJacobian hα).1
      · exact (l1_l2_in_left_ker_logJacobian hα).2
    have hL_sum : ∑ s : Fin 12, ‖L s‖ ≤ M_L := hL_le m
    have hcub := leftKernel_cyclicSum_cubic_decomp (A := ℂ) hα L hL ξ u hξ0 hu
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hcub
    have hlhs0 : ∑ s : Fin 12, L s *
        (∑ j : Fin 13, (x (j + s.succ) / x j) * ((1 + ξ (j + s.succ)) * u j)) = 0 :=
      Finset.sum_eq_zero fun s _ => by rw [hcsum0 s, mul_zero]
    rw [hlhs0] at hcub
    let linC : Fin 13 → ℂ := fun j => e1Full α j * η₀ + e2Full α j * η₁
    have hQ_eq : Qval m = ∑ s : Fin 12, L s *
        ∑ j : Fin 13, (x (j + s.succ) / x j) * (linC (j + s.succ) - linC j) ^ 2 := by
      have hsq : ∀ s : Fin 12, ∀ j : Fin 13,
          (x (j + s.succ) / x j) * (linC (j + s.succ) - linC j) ^ 2 =
          (x (j + s.succ) / x j) * (e1Full α (j + s.succ) - e1Full α j) ^ 2 * η₀ ^ 2 +
          (x (j + s.succ) / x j) *
            (2 * (e1Full α (j + s.succ) - e1Full α j) * (e2Full α (j + s.succ) - e2Full α j)) *
            η₀ * η₁ +
          (x (j + s.succ) / x j) * (e2Full α (j + s.succ) - e2Full α j) ^ 2 * η₁ ^ 2 := by
        intro s j; simp only [linC]; ring
      simp_rw [hsq, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hA : ∑ s : Fin 12, L s *
            ((∑ j : Fin 13, x (j + s.succ) / x j *
              (e1Full α (j + s.succ) - e1Full α j) ^ 2) * η₀ ^ 2) =
          lsQuadAA m α * η₀ ^ 2 := by
        rw [lsQuadAA, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by dsimp only [L, x]; ring
      have hB : ∑ s : Fin 12, L s *
            ((∑ j : Fin 13, x (j + s.succ) / x j *
              (2 * (e1Full α (j + s.succ) - e1Full α j) *
                (e2Full α (j + s.succ) - e2Full α j))) * η₀ * η₁) =
          lsQuadAB m α * η₀ * η₁ := by
        rw [lsQuadAB, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by dsimp only [L, x]; ring
      have hC : ∑ s : Fin 12, L s *
            ((∑ j : Fin 13, x (j + s.succ) / x j *
              (e2Full α (j + s.succ) - e2Full α j) ^ 2) * η₁ ^ 2) =
          lsQuadBB m α * η₁ ^ 2 := by
        rw [lsQuadBB, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by dsimp only [L, x]; ring
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) hA hB) hC).symm
    have hQ_expr : Qval m =
        -(∑ s : Fin 12, L s * ∑ j : Fin 13, (x (j + s.succ) / x j) *
            ((vExt (j + s.succ) - vExt j) *
              ((vExt (j + s.succ) - vExt j) + 2 * (linC (j + s.succ) - linC j)))) -
        2 * ∑ s : Fin 12, L s * ∑ j : Fin 13, (x (j + s.succ) / x j) *
          ((ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j) := by
      have hdiff_sq : ∑ s : Fin 12, L s * ∑ j : Fin 13, (x (j + s.succ) / x j) *
            (ξ (j + s.succ) - ξ j) ^ 2 =
          Qval m + ∑ s : Fin 12, L s * ∑ j : Fin 13, (x (j + s.succ) / x j) *
            ((vExt (j + s.succ) - vExt j) *
              ((vExt (j + s.succ) - vExt j) + 2 * (linC (j + s.succ) - linC j))) := by
        rw [hQ_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        refine congrArg (L s * ·) ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hξ_split (j + s.succ), hξ_split j]; simp only [linC]; ring
      have hcub' : (0 : ℂ) =
          (1 / 2 : ℂ) * (∑ s : Fin 12, L s * ∑ j : Fin 13, (x (j + s.succ) / x j) *
              (ξ (j + s.succ) - ξ j) ^ 2) +
          ∑ s : Fin 12, L s * ∑ j : Fin 13, (x (j + s.succ) / x j) *
            ((ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j) := hcub
      rw [hdiff_sq] at hcub'
      have hmul2 := congrArg (fun t : ℂ => 2 * t) hcub'
      simp only [mul_zero] at hmul2
      set S1 := ∑ s : Fin 12, L s * ∑ j : Fin 13, (x (j + s.succ) / x j) *
          ((vExt (j + s.succ) - vExt j) *
            ((vExt (j + s.succ) - vExt j) + 2 * (linC (j + s.succ) - linC j)))
      set S2 := ∑ s : Fin 12, L s * ∑ j : Fin 13, (x (j + s.succ) / x j) *
          ((ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j)
      have hq0 : Qval m + S1 + 2 * S2 = 0 := by
        have : 2 * ((1 / 2 : ℂ) * (Qval m + S1) + S2) = Qval m + S1 + 2 * S2 := by ring
        rw [← this, ← hmul2]
      calc Qval m = (Qval m + S1 + 2 * S2) - S1 - 2 * S2 := by ring
        _ = 0 - S1 - 2 * S2 := by rw [hq0]
        _ = -S1 - 2 * S2 := by ring
    rw [hQ_expr]
    have hB1 : ‖∑ s : Fin 12, L s * ∑ j : Fin 13, (x (j + s.succ) / x j) *
        ((vExt (j + s.succ) - vExt j) *
          ((vExt (j + s.succ) - vExt j) + 2 * (linC (j + s.succ) - linC j)))‖ ≤
        M_L * M_R * (4 * K₂ ^ 2 + 8 * K₂ * M_E) * η_max ^ 3 := by
      have hlin_b : ∀ k : Fin 13, ‖linC k‖ ≤ M_E * η_max := fun k => by
        calc ‖e1Full α k * η₀ + e2Full α k * η₁‖
            ≤ ‖e1Full α k‖ * ‖η₀‖ + ‖e2Full α k‖ * ‖η₁‖ := by
              simpa [norm_mul] using norm_add_le (e1Full α k * η₀) (e2Full α k * η₁)
          _ ≤ ‖e1Full α k‖ * η_max + ‖e2Full α k‖ * η_max := add_le_add
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
          _ = (‖e1Full α k‖ + ‖e2Full α k‖) * η_max := by ring
          _ ≤ M_E * η_max := mul_le_mul_of_nonneg_right (hE_le k) hη_max_nonneg
      have hη2 : η_max ^ 2 ≤ η_max := by
        have hmul := mul_le_mul_of_nonneg_left hη_le_one hη_max_nonneg
        have hring : η_max * η_max = η_max ^ 2 := by ring
        linarith
      have hbd := weighted_double_sum_norm_le L
        (fun s j => x (j + s.succ) / x j)
        (fun s j => (vExt (j + s.succ) - vExt j) *
          ((vExt (j + s.succ) - vExt j) + 2 * (linC (j + s.succ) - linC j)))
        M_L M_R ((4 * K₂ ^ 2 + 8 * K₂ * M_E) * η_max ^ 3)
        hL_sum hR_le
        (fun s j => by
          rw [norm_mul]
          have hdv : ‖vExt (j + s.succ) - vExt j‖ ≤ 2 * K₂ * η_max ^ 2 := by
            calc ‖vExt (j + s.succ) - vExt j‖
                ≤ ‖vExt (j + s.succ)‖ + ‖vExt j‖ := norm_sub_le _ _
              _ ≤ v_max + v_max := add_le_add (hvExt_le _) (hvExt_le _)
              _ ≤ K₂ * η_max ^ 2 + K₂ * η_max ^ 2 := add_le_add hv_le_η2 hv_le_η2
              _ = 2 * K₂ * η_max ^ 2 := by ring
          have hdl : ‖linC (j + s.succ) - linC j‖ ≤ 2 * M_E * η_max := by
            calc ‖linC (j + s.succ) - linC j‖
                ≤ ‖linC (j + s.succ)‖ + ‖linC j‖ := norm_sub_le _ _
              _ ≤ M_E * η_max + M_E * η_max := add_le_add (hlin_b _) (hlin_b _)
              _ = 2 * M_E * η_max := by ring
          have hfac2 : ‖(vExt (j + s.succ) - vExt j) + 2 * (linC (j + s.succ) - linC j)‖ ≤
              (2 * K₂ + 4 * M_E) * η_max := by
            have h1 : 2 * K₂ * η_max ^ 2 ≤ 2 * K₂ * η_max :=
              mul_le_mul_of_nonneg_left hη2 (by positivity)
            calc _ ≤ ‖vExt (j + s.succ) - vExt j‖ +
                    ‖(2 : ℂ) * (linC (j + s.succ) - linC j)‖ := norm_add_le _ _
              _ = ‖vExt (j + s.succ) - vExt j‖ + 2 * ‖linC (j + s.succ) - linC j‖ := by simp
              _ ≤ 2 * K₂ * η_max ^ 2 + 2 * (2 * M_E * η_max) := by linarith
              _ ≤ (2 * K₂ + 4 * M_E) * η_max := by linarith
          calc ‖vExt (j + s.succ) - vExt j‖ *
                ‖(vExt (j + s.succ) - vExt j) + 2 * (linC (j + s.succ) - linC j)‖
              ≤ (2 * K₂ * η_max ^ 2) * ((2 * K₂ + 4 * M_E) * η_max) :=
                mul_le_mul hdv hfac2 (norm_nonneg _) (by positivity)
            _ = (4 * K₂ ^ 2 + 8 * K₂ * M_E) * η_max ^ 3 := by ring)
        hM_R.le (by positivity)
      have hring : M_L * M_R * ((4 * K₂ ^ 2 + 8 * K₂ * M_E) * η_max ^ 3) =
          M_L * M_R * (4 * K₂ ^ 2 + 8 * K₂ * M_E) * η_max ^ 3 := by ring
      linarith
    have hB2 : ‖(2 : ℂ) * ∑ s : Fin 12, L s * ∑ j : Fin 13, (x (j + s.succ) / x j) *
        ((ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j)‖ ≤
        M_L * M_R * (8 * (K₂ + M_E) ^ 3) * η_max ^ 3 := by
      rw [norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      have hξ3 : ξ_max ^ 3 ≤ (K₂ + M_E) ^ 3 * η_max ^ 3 := by
        have := pow_le_pow_left₀ hξ_max_nonneg hξ_le_η 3
        simpa [mul_pow] using this
      have hinner := weighted_double_sum_norm_le L
        (fun s j => x (j + s.succ) / x j)
        (fun s j => (ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j)
        M_L M_R (4 * (K₂ + M_E) ^ 3 * η_max ^ 3)
        hL_sum hR_le
        (fun s j => by
          rw [norm_mul]
          have hcub_ξ : ‖ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3‖ ≤ 2 * ξ_max ^ 3 := by
            calc ‖ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3‖
                ≤ ‖ξ (j + s.succ) * ξ j ^ 2‖ + ‖ξ j ^ 3‖ := norm_sub_le _ _
              _ = ‖ξ (j + s.succ)‖ * ‖ξ j‖ ^ 2 + ‖ξ j‖ ^ 3 := by simp [norm_pow]
              _ ≤ ξ_max * ξ_max ^ 2 + ξ_max ^ 3 := add_le_add
                  (mul_le_mul (hξ_le _) (pow_le_pow_left₀ (norm_nonneg _) (hξ_le j) 2)
                    (by positivity) hξ_max_nonneg)
                  (pow_le_pow_left₀ (norm_nonneg _) (hξ_le j) 3)
              _ = 2 * ξ_max ^ 3 := by ring
          calc ‖ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3‖ * ‖u j‖
              ≤ (2 * ξ_max ^ 3) * 2 :=
                mul_le_mul hcub_ξ (hu_le j) (norm_nonneg _) (by positivity)
            _ = 4 * ξ_max ^ 3 := by ring
            _ ≤ 4 * ((K₂ + M_E) ^ 3 * η_max ^ 3) :=
                mul_le_mul_of_nonneg_left hξ3 (by norm_num)
            _ = 4 * (K₂ + M_E) ^ 3 * η_max ^ 3 := by ring)
        hM_R.le (by positivity)
      have hring : 2 * (M_L * M_R * (4 * (K₂ + M_E) ^ 3 * η_max ^ 3)) =
          M_L * M_R * (8 * (K₂ + M_E) ^ 3) * η_max ^ 3 := by ring
      linarith
    calc ‖-(∑ s : Fin 12, L s * ∑ j : Fin 13, (x (j + s.succ) / x j) *
              ((vExt (j + s.succ) - vExt j) *
                ((vExt (j + s.succ) - vExt j) + 2 * (linC (j + s.succ) - linC j)))) -
            2 * ∑ s : Fin 12, L s * ∑ j : Fin 13, (x (j + s.succ) / x j) *
              ((ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j)‖
        ≤ ‖-(∑ s : Fin 12, L s * ∑ j : Fin 13, (x (j + s.succ) / x j) *
              ((vExt (j + s.succ) - vExt j) *
                ((vExt (j + s.succ) - vExt j) + 2 * (linC (j + s.succ) - linC j))))‖ +
          ‖(2 : ℂ) * ∑ s : Fin 12, L s * ∑ j : Fin 13, (x (j + s.succ) / x j) *
              ((ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j)‖ := norm_sub_le _ _
      _ = ‖∑ s : Fin 12, L s * ∑ j : Fin 13, (x (j + s.succ) / x j) *
              ((vExt (j + s.succ) - vExt j) *
                ((vExt (j + s.succ) - vExt j) + 2 * (linC (j + s.succ) - linC j)))‖ +
          ‖(2 : ℂ) * ∑ s : Fin 12, L s * ∑ j : Fin 13, (x (j + s.succ) / x j) *
              ((ξ (j + s.succ) * ξ j ^ 2 - ξ j ^ 3) * u j)‖ := by rw [norm_neg]
      _ ≤ M_L * M_R * (4 * K₂ ^ 2 + 8 * K₂ * M_E) * η_max ^ 3 +
          M_L * M_R * (8 * (K₂ + M_E) ^ 3) * η_max ^ 3 := add_le_add hB1 hB2
      _ = K₃ * η_max ^ 3 := by dsimp only [K₃]; ring
  -- Step 4: Sylvester cubic decomposition gives η_max³ ≤ M_sylv * K₃ * η_max⁴
  have hres := lyapunov_schmidt_resultant_ne_zero hα
  have hcub_dec := complex_cubic_decomp hres η₀ η₁
  have hnorm_comb : ∀ j : Fin 4,
      let wj := cubicDecompCoeffs (lsQuadAA 0 α) (lsQuadAB 0 α) (lsQuadBB 0 α)
        (lsQuadAA 1 α) (lsQuadAB 1 α) (lsQuadBB 1 α) j
      ‖(wj 0 * η₀ + wj 1 * η₁) * Qval 0 + (wj 2 * η₀ + wj 3 * η₁) * Qval 1‖ ≤
        M_sylv * K₃ * η_max ^ 4 := by
    intro j
    set wj := cubicDecompCoeffs (lsQuadAA 0 α) (lsQuadAB 0 α) (lsQuadBB 0 α)
      (lsQuadAA 1 α) (lsQuadAB 1 α) (lsQuadBB 1 α) j
    have hsum4 : ‖wj 0‖ + ‖wj 1‖ + ‖wj 2‖ + ‖wj 3‖ ≤ M_sylv := by
      have h := hsylv_row j
      rw [Fin.sum_univ_four] at h
      linarith
    have h1 : ‖wj 0 * η₀ + wj 1 * η₁‖ ≤ (‖wj 0‖ + ‖wj 1‖) * η_max := by
      calc ‖wj 0 * η₀ + wj 1 * η₁‖
          ≤ ‖wj 0‖ * ‖η₀‖ + ‖wj 1‖ * ‖η₁‖ := by
            simpa [norm_mul] using norm_add_le (wj 0 * η₀) (wj 1 * η₁)
        _ ≤ ‖wj 0‖ * η_max + ‖wj 1‖ * η_max := add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
        _ = (‖wj 0‖ + ‖wj 1‖) * η_max := by ring
    have h2 : ‖wj 2 * η₀ + wj 3 * η₁‖ ≤ (‖wj 2‖ + ‖wj 3‖) * η_max := by
      calc ‖wj 2 * η₀ + wj 3 * η₁‖
          ≤ ‖wj 2‖ * ‖η₀‖ + ‖wj 3‖ * ‖η₁‖ := by
            simpa [norm_mul] using norm_add_le (wj 2 * η₀) (wj 3 * η₁)
        _ ≤ ‖wj 2‖ * η_max + ‖wj 3‖ * η_max := add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
        _ = (‖wj 2‖ + ‖wj 3‖) * η_max := by ring
    calc ‖(wj 0 * η₀ + wj 1 * η₁) * Qval 0 + (wj 2 * η₀ + wj 3 * η₁) * Qval 1‖
        ≤ ‖wj 0 * η₀ + wj 1 * η₁‖ * ‖Qval 0‖ + ‖wj 2 * η₀ + wj 3 * η₁‖ * ‖Qval 1‖ := by
          simpa [norm_mul] using norm_add_le ((wj 0 * η₀ + wj 1 * η₁) * Qval 0)
            ((wj 2 * η₀ + wj 3 * η₁) * Qval 1)
      _ ≤ ((‖wj 0‖ + ‖wj 1‖) * η_max) * (K₃ * η_max ^ 3) +
          ((‖wj 2‖ + ‖wj 3‖) * η_max) * (K₃ * η_max ^ 3) := add_le_add
          (mul_le_mul h1 (hQ_bound 0) (norm_nonneg _) (by positivity))
          (mul_le_mul h2 (hQ_bound 1) (norm_nonneg _) (by positivity))
      _ = (‖wj 0‖ + ‖wj 1‖ + ‖wj 2‖ + ‖wj 3‖) * (K₃ * η_max ^ 4) := by ring
      _ ≤ M_sylv * (K₃ * η_max ^ 4) := mul_le_mul_of_nonneg_right hsum4 (by positivity)
      _ = M_sylv * K₃ * η_max ^ 4 := by ring
  have hη3_le : η_max ^ 3 ≤ M_sylv * K₃ * η_max ^ 4 := by
    rcases le_total ‖η₀‖ ‖η₁‖ with hle | hle
    · have hmax : η_max = ‖η₁‖ := max_eq_right hle
      rw [hmax, ← norm_pow, hcub_dec.2]
      simpa [hmax] using hnorm_comb 3
    · have hmax : η_max = ‖η₀‖ := max_eq_left hle
      rw [hmax, ← norm_pow, hcub_dec.1]
      simpa [hmax] using hnorm_comb 0
  -- Step 5: Smallness M_sylv * K₃ * η_max < 1/2 forces η_max = 0, hence w = pointZ α
  have hη_small : M_sylv * K₃ * η_max < 1 / 2 := by
    have hε3 : ε ≤ 1 / (2 * M_sylv * K₃ * M_zinv) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hη_lt : η_max < M_zinv * ε := lt_of_le_of_lt hη_le_ξ hξ_lt
    calc M_sylv * K₃ * η_max
        < M_sylv * K₃ * (M_zinv * ε) := mul_lt_mul_of_pos_left hη_lt (by positivity)
      _ ≤ M_sylv * K₃ * (M_zinv * (1 / (2 * M_sylv * K₃ * M_zinv))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε3 hM_zinv.le) (by positivity)
      _ = 1 / 2 := by field_simp [hM_sylv.ne', hK₃.ne', hM_zinv.ne']
  have hη_zero : η_max = 0 := by
    by_contra hne
    have hpos : 0 < η_max := lt_of_le_of_ne hη_max_nonneg (Ne.symm hne)
    have hpos3 : 0 < η_max ^ 3 := pow_pos hpos 3
    have hlt : M_sylv * K₃ * η_max ^ 4 < (1 / 2) * η_max ^ 3 := by
      have : M_sylv * K₃ * η_max ^ 4 = (M_sylv * K₃ * η_max) * η_max ^ 3 := by ring
      rw [this]
      exact mul_lt_mul_of_pos_right hη_small hpos3
    linarith
  have hξ_zero : ξ_max = 0 := by
    have hle0 : ξ_max ≤ 0 := by
      have := hξ_le_η
      rw [hη_zero, mul_zero] at this
      exact this
    linarith
  ext k
  have hξk : ‖ξ k.succ‖ = 0 := by
    have := hξ_le k.succ
    rw [hξ_zero] at this
    exact le_antisymm this (norm_nonneg _)
  have hξk0 : ξ k.succ = 0 := norm_eq_zero.mp hξk
  simp only [ξ, Fin.cases_succ, mul_eq_zero, inv_eq_zero, hz_ne k, or_false] at hξk0
  exact sub_eq_zero.mp hξk0

/-- **Topological Isolation of Every Complex Root `pointZ α` in `ℂ¹²`**:
    There exists an explicit `ε > 0` such that `pointZ α` is the unique solution of
    `cyclicSystem w = 0` inside the open polydisc `∀ k, ‖w k - pointZ α k‖ < ε`. -/
theorem cyclic13_root_isolated {α : ℂ} (hα : Polynomial.eval α f13Complex = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 12 → ℂ,
      (∀ k : Fin 12, ‖w k - pointZ α k‖ < ε) →
      (∀ s : Fin 12, cyclicSystem w s = 0) →
      w = pointZ α := by
  refine cyclic13_root_isolated_of_bounds hα
    (1 + ∑ k : Fin 12, ‖(pointZ α k)⁻¹‖)
    (1 + ∑ j : Fin 13, (‖e1Full α j‖ + ‖e2Full α j‖))
    (1 + ∑ s : Fin 12, ∑ j : Fin 13, ‖pointX α (j + s.succ) / pointX α j‖)
    (1 + ∑ i : Fin 10, ∑ r : Fin 10, ‖invSubMat α i r‖)
    (1 + ∑ s : Fin 12, (‖l1Vec α s‖ + ‖l2Vec α s‖))
    (1 + ∑ j : Fin 4, ∑ i : Fin 4,
      ‖cubicDecompCoeffs (lsQuadAA 0 α) (lsQuadAB 0 α) (lsQuadBB 0 α)
        (lsQuadAA 1 α) (lsQuadAB 1 α) (lsQuadBB 1 α) j i‖)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have : 0 ≤ ∑ k : Fin 12, ‖(pointZ α k)⁻¹‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · have : 0 ≤ ∑ j : Fin 13, (‖e1Full α j‖ + ‖e2Full α j‖) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  · have : 0 ≤ ∑ s : Fin 12, ∑ j : Fin 13, ‖pointX α (j + s.succ) / pointX α j‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · have : 0 ≤ ∑ i : Fin 10, ∑ r : Fin 10, ‖invSubMat α i r‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · have : 0 ≤ ∑ s : Fin 12, (‖l1Vec α s‖ + ‖l2Vec α s‖) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  · have : 0 ≤ ∑ j : Fin 4, ∑ i : Fin 4,
        ‖cubicDecompCoeffs (lsQuadAA 0 α) (lsQuadAB 0 α) (lsQuadBB 0 α)
          (lsQuadAA 1 α) (lsQuadAB 1 α) (lsQuadBB 1 α) j i‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · exact fun k => single_le_one_add_sum (fun k' : Fin 12 => ‖(pointZ α k')⁻¹‖)
      (fun _ => norm_nonneg _) k
  · exact fun j => single_le_one_add_sum (fun j' : Fin 13 => ‖e1Full α j'‖ + ‖e2Full α j'‖)
      (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) j
  · exact fun s => single_le_one_add_sum
      (fun s' : Fin 12 => ∑ j : Fin 13, ‖pointX α (j + s'.succ) / pointX α j‖)
      (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) s
  · exact fun i => single_le_one_add_sum (fun i' : Fin 10 => ∑ r : Fin 10, ‖invSubMat α i' r‖)
      (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) i
  · intro m
    have hle : ∑ s : Fin 12, ‖(if m = 0 then l1Vec α else l2Vec α) s‖ ≤
        ∑ s : Fin 12, (‖l1Vec α s‖ + ‖l2Vec α s‖) := by
      refine Finset.sum_le_sum fun s _ => ?_
      fin_cases m <;> simp [norm_nonneg]
    linarith
  · exact fun j => single_le_one_add_sum
      (fun j' : Fin 4 => ∑ i : Fin 4,
        ‖cubicDecompCoeffs (lsQuadAA 0 α) (lsQuadAB 0 α) (lsQuadBB 0 α)
          (lsQuadAA 1 α) (lsQuadAB 1 α) (lsQuadBB 1 α) j' i‖)
      (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) j

end TopologicalIsolation

/-! ## Section 6: Unified End-to-End Theorem -/

section UnifiedTheorem

/-- **Unified End-to-End Theorem for the Isolated Singular Cyclic 13-Root**:
    There exists a prime `p = 13` and a complex root `α` of `f₁₃` whose associated cyclic
    13-root `z = pointZ α ∈ (ℂˣ)¹²` simultaneously satisfies:
    1. All 12 coordinates are nonzero and all 12 cyclic-13 equations hold;
    2. Exact Jacobian rank `10`, exact Fréchet-derivative kernel dimension `2`,
       zero Jacobian determinant, and non-injective complex Fréchet derivative;
    3. Topological isolation in `ℂ¹²` among all solutions of `cyclicSystem w = 0`;
    4. Exact 12-variable local intersection multiplicity `4`, i.e.,
       `finrank ℂ (ℂ[[y₀, ..., y₁₁]] / (shiftedCyclicPoly α)) = 4`. -/
theorem exists_isolated_singular_cyclic_13_root_mult4 :
    Nat.Prime 13 ∧
    ∃ α : ℂ,
      Polynomial.eval α f13Complex = 0 ∧
      let z := pointZ α
      (∀ k : Fin 12, z k ≠ 0) ∧
      (∀ s : Fin 12, cyclicSystem z s = 0) ∧
      Matrix.rank (cyclicJacobian z) = 10 ∧
      Module.finrank ℂ (LinearMap.ker (fderiv ℂ (cyclicSystem (m := 12)) z).toLinearMap) = 2 ∧
      Matrix.det (cyclicJacobian z) = 0 ∧
      ¬ Function.Injective (fderiv ℂ (cyclicSystem (m := 12)) z) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 12 → ℂ,
        (∀ k : Fin 12, ‖w k - z k‖ < ε) →
        (∀ s : Fin 12, cyclicSystem w s = 0) →
        w = z) ∧
      Module.finrank ℂ (MvPowerSeries (Fin 12) ℂ ⧸
        Ideal.span (Set.range fun s : Fin 12 => (shiftedCyclicPoly α s : MvPowerSeries (Fin 12) ℂ))) = 4 := by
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
  exact ⟨α, hα, hz_ne, cyclicSystem_pointZ_eq_zero hα, hrc.2.2.2.1, hrc.2.2.2.2, hdet, hnotinj,
    cyclic13_root_isolated hα, cyclic13_local_multiplicity_four hα⟩

end UnifiedTheorem

end Cyclic13.LocalElimination
