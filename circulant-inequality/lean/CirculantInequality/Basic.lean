import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Banica–Nechita Averaged Second-Variation Inequality: Core Definitions and Fourier Reduction

This file formalizes Sections 1–2 of *The Banica–Nechita Averaged Second-Variation Inequality
for Real Symmetric Orthogonal Circulants* (Conjecture 7.8):
- Symmetric sign vectors `x : ZMod n → ℤ` (`x k ∈ {+1, -1}`, `x (-k) = x k`) and the finite
  group `SymSignVec n` parametrizing real symmetric orthogonal circulant matrices `𝒞_n^{sym}`.
- The additive character `charZMod n` on `ZMod n`, real DFT `dftW x r`, first-row entries
  `entryU x r = dftW x r / n`, `entryV x b r`, and admissibility (`∀ r, dftW x r ≠ 0`).
- The entrywise `L_1`-norm curve `L1Norm x b t = ‖U exp(i t B)‖_1`, its exact first and second
  derivatives at `t = 0`: `deriv (L1Norm x b) 0 = 0` and
  `deriv (deriv (L1Norm x b)) 0 = n * ∑ r, (v_r^2 - u_r^2) / |u_r|`.
- The exact uniform average over all symmetric `b ∈ SymSignVec n`:
  `avgSym (fun b => (n * entryV x b.1 r)^2) = qWeight n r`,
  yielding the exact reduction `avgPhi x = (1 / n) * ∑ r, (w_r^2 - q_r) / |w_r| = G x / √n`.
-/

namespace CirculantInequality

open scoped BigOperators
open Filter Topology

section SignVectors

/-- A sign vector on `ℤ/nℤ` takes values in `{+1, -1}`. -/
def IsSignVec {n : ℕ} (x : ZMod n → ℤ) : Prop :=
  ∀ k : ZMod n, x k = 1 ∨ x k = -1

/-- A symmetric sign vector satisfies `x k ∈ {+1, -1}` and `x (-k) = x k`. -/
def IsSymSignVec {n : ℕ} (x : ZMod n → ℤ) : Prop :=
  IsSignVec x ∧ ∀ k : ZMod n, x (-k) = x k

/-- The finite subtype of symmetric sign vectors `b ∈ {+1, -1}^n` with `b (-k) = b k`. -/
abbrev SymSignVec (n : ℕ) := { b : ZMod n → ℤ // IsSymSignVec b }

lemma IsSignVec.sq_eq_one {n : ℕ} {x : ZMod n → ℤ} (hx : IsSignVec x) (k : ZMod n) :
    (x k) ^ 2 = 1 := by
  rcases hx k with h | h <;> simp [h]

lemma IsSignVec.mul_self {n : ℕ} {x : ZMod n → ℤ} (hx : IsSignVec x) (k : ZMod n) :
    x k * x k = 1 := by
  rcases hx k with h | h <;> simp [h]

lemma IsSignVec.mul {n : ℕ} {x b : ZMod n → ℤ} (hx : IsSignVec x) (hb : IsSignVec b) :
    IsSignVec (fun k => x k * b k) := by
  intro k
  rcases hx k with h1 | h1 <;> rcases hb k with h2 | h2 <;> simp [h1, h2]

lemma IsSymSignVec.mul {n : ℕ} {x b : ZMod n → ℤ}
    (hx : IsSymSignVec x) (hb : IsSymSignVec b) :
    IsSymSignVec (fun k => x k * b k) := by
  refine ⟨hx.1.mul hb.1, fun k => ?_⟩
  simp [hx.2 k, hb.2 k]

/-- Equivalence between `SymSignVec n` and symmetric Boolean maps `ZMod n → Bool`. -/
def symSignVecEquivBool (n : ℕ) :
    SymSignVec n ≃ { f : ZMod n → Bool // ∀ k : ZMod n, f (-k) = f k } where
  toFun b := ⟨fun k => decide (b.1 k = 1), fun k => by simp [b.2.2 k]⟩
  invFun f := ⟨fun k => if f.1 k then 1 else -1,
    ⟨fun k => by cases f.1 k <;> simp, fun k => by simp [f.2 k]⟩⟩
  left_inv b := by
    ext k
    rcases b.2.1 k with h | h <;> simp [h]
  right_inv f := by
    ext k
    cases h : f.1 k <;> simp [h]

instance instFintypeSymSignVec (n : ℕ) [NeZero n] : Fintype (SymSignVec n) :=
  Fintype.ofEquiv _ (symSignVecEquivBool n).symm

instance instNonemptySymSignVec (n : ℕ) : Nonempty (SymSignVec n) :=
  ⟨⟨fun _ => 1, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩⟩

lemma card_symSignVec_pos (n : ℕ) [NeZero n] : 0 < Fintype.card (SymSignVec n) :=
  Fintype.card_pos

/-- Uniform expectation over all symmetric sign vectors `b ∈ SymSignVec n`. -/
noncomputable def avgSym {n : ℕ} [NeZero n] (f : SymSignVec n → ℝ) : ℝ :=
  (∑ b : SymSignVec n, f b) / (Fintype.card (SymSignVec n) : ℝ)

lemma avgSym_const {n : ℕ} [NeZero n] (c : ℝ) :
    avgSym (n := n) (fun _ => c) = c := by
  unfold avgSym
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card (SymSignVec n) : ℝ) ≠ 0 := by
    exact_mod_cast (card_symSignVec_pos n).ne'
  field_simp

lemma avgSym_add {n : ℕ} [NeZero n] (f g : SymSignVec n → ℝ) :
    avgSym (fun b => f b + g b) = avgSym f + avgSym g := by
  unfold avgSym
  rw [Finset.sum_add_distrib, add_div]

lemma avgSym_sub {n : ℕ} [NeZero n] (f g : SymSignVec n → ℝ) :
    avgSym (fun b => f b - g b) = avgSym f - avgSym g := by
  unfold avgSym
  rw [Finset.sum_sub_distrib, sub_div]

lemma avgSym_mul_const {n : ℕ} [NeZero n] (c : ℝ) (f : SymSignVec n → ℝ) :
    avgSym (fun b => c * f b) = c * avgSym f := by
  unfold avgSym
  rw [← Finset.mul_sum, mul_div_assoc]

lemma avgSym_sum {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι) (f : ι → SymSignVec n → ℝ) :
    avgSym (fun b => ∑ i ∈ s, f i b) = ∑ i ∈ s, avgSym (f i) := by
  unfold avgSym
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Flipping the signs of `b` on the single conjugation orbit `{k, -k}`. -/
def flipOrbit {n : ℕ} (k : ZMod n) (b : SymSignVec n) : SymSignVec n :=
  ⟨fun j => if j = k ∨ j = -k then -(b.1 j) else b.1 j, by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · dsimp only
      split_ifs
      · rcases b.2.1 j with h | h <;> simp [h]
      · exact b.2.1 j
    · dsimp only
      have hcond : (-j = k ∨ -j = -k) ↔ (j = k ∨ j = -k) := by
        constructor
        · rintro (h | h)
          · right; exact neg_eq_iff_eq_neg.mp h
          · left; exact neg_inj.mp h
        · rintro (h | h)
          · right; simp [h]
          · left; simp [h]
      rw [if_congr hcond rfl rfl, b.2.2 j]⟩

lemma flipOrbit_involutive {n : ℕ} (k : ZMod n) :
    Function.Involutive (flipOrbit k) := by
  intro b
  ext j
  simp only [flipOrbit]
  split_ifs <;> simp

/-- Key covariance lemma: for uniform `b ∈ SymSignVec n`, `E[b_k b_l] = 1` if `l ∈ {k, -k}`
    and `0` otherwise. -/
lemma avgSym_sign_cov {n : ℕ} [NeZero n] (k l : ZMod n) :
    avgSym (fun b : SymSignVec n => ((b.1 k * b.1 l : ℤ) : ℝ)) =
      if l = k ∨ l = -k then 1 else 0 := by
  split_ifs with h
  · have hconst : ∀ b : SymSignVec n, ((b.1 k * b.1 l : ℤ) : ℝ) = 1 := by
      intro b
      rcases h with hlk | hlnk
      · rw [hlk]
        exact_mod_cast b.2.1.mul_self k
      · rw [hlnk, b.2.2 k]
        exact_mod_cast b.2.1.mul_self k
    simp_rw [hconst]
    exact avgSym_const 1
  · push Not at h
    rcases h with ⟨hlk, hlnk⟩
    unfold avgSym
    suffices hsum : ∑ b : SymSignVec n, ((b.1 k * b.1 l : ℤ) : ℝ) = 0 by
      rw [hsum, zero_div]
    let e : SymSignVec n ≃ SymSignVec n :=
      (flipOrbit_involutive k).toPerm (flipOrbit k)
    have hneg : ∑ b : SymSignVec n, ((b.1 k * b.1 l : ℤ) : ℝ) =
        ∑ b : SymSignVec n, -((b.1 k * b.1 l : ℤ) : ℝ) := by
      calc ∑ b : SymSignVec n, ((b.1 k * b.1 l : ℤ) : ℝ)
          = ∑ b : SymSignVec n, (((e b).1 k * (e b).1 l : ℤ) : ℝ) := by
              symm
              exact Equiv.sum_comp e (fun b : SymSignVec n => ((b.1 k * b.1 l : ℤ) : ℝ))
        _ = ∑ b : SymSignVec n, -((b.1 k * b.1 l : ℤ) : ℝ) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have hk : (e b).1 k = -(b.1 k) := by
                change (flipOrbit k b).1 k = -(b.1 k)
                simp [flipOrbit]
              have hl : (e b).1 l = b.1 l := by
                change (flipOrbit k b).1 l = b.1 l
                simp [flipOrbit, hlk, hlnk]
              rw [hk, hl]
              push_cast
              ring
    rw [Finset.sum_neg_distrib] at hneg
    linarith

end SignVectors

section Characters

/-- The canonical additive character `a ↦ exp(2πi a / n)` on `ℤ/nℤ`. -/
noncomputable def charZMod (n : ℕ) [NeZero n] (a : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ))

lemma charZMod_intCast (n : ℕ) [NeZero n] (m : ℤ) :
    charZMod n (m : ZMod n) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) := by
  unfold charZMod
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hmod : ((m : ZMod n).val : ℤ) ≡ m [ZMOD (n : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  rw [Int.modEq_iff_dvd] at hmod
  rcases hmod with ⟨q, hq⟩
  have hq' : (m : ℂ) - ((m : ZMod n).val : ℂ) = (n : ℂ) * (q : ℂ) := by
    exact_mod_cast hq
  have hexp :
      2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ) =
        2 * Real.pi * Complex.I * ((m : ZMod n).val : ℂ) / (n : ℂ) +
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have h1 : (m : ℂ) = ((m : ZMod n).val : ℂ) + (n : ℂ) * (q : ℂ) := by
      linear_combination hq'
    rw [h1]
    field_simp [hn]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma charZMod_natCast (n : ℕ) [NeZero n] (m : ℕ) :
    charZMod n (m : ZMod n) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) := by
  simpa using charZMod_intCast n (m : ℤ)

lemma charZMod_zero (n : ℕ) [NeZero n] : charZMod n 0 = 1 := by
  unfold charZMod
  simp

lemma charZMod_add (n : ℕ) [NeZero n] (a b : ZMod n) :
    charZMod n (a + b) = charZMod n a * charZMod n b := by
  have hab : a + b = ((a.val + b.val : ℕ) : ZMod n) := by simp
  rw [hab, charZMod_natCast]
  unfold charZMod
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma exp_ofReal_mul_I_re (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
  rw [Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
      ← Complex.ofReal_sin, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]

lemma charZMod_neg (n : ℕ) [NeZero n] (a : ZMod n) :
    charZMod n (-a) = starRingEnd ℂ (charZMod n a) := by
  have hha : (-a : ZMod n) = ((-(a.val : ℤ) : ℤ) : ZMod n) := by simp
  rw [hha, charZMod_intCast]
  unfold charZMod
  rw [← Complex.exp_conj]
  congr 1
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (n : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-(a.val : ℤ) : ℤ) : ℂ) / (n : ℂ) =
      -((2 * Real.pi * (a.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma charZMod_mul_neg_self (n : ℕ) [NeZero n] (a : ZMod n) :
    charZMod n a * charZMod n (-a) = 1 := by
  rw [← charZMod_add, add_neg_cancel, charZMod_zero]

lemma charZMod_eq_one_iff (n : ℕ) [NeZero n] (a : ZMod n) :
    charZMod n a = 1 ↔ a = 0 := by
  constructor
  · intro h
    unfold charZMod at h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have hval : (a.val : ℂ) = (k : ℂ) * (n : ℂ) := by
      have h1 : (2 * Real.pi * Complex.I : ℂ) * ((a.val : ℂ) / (n : ℂ)) =
          (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
        calc (2 * Real.pi * Complex.I : ℂ) * ((a.val : ℂ) / (n : ℂ))
            = 2 * Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by ring
      have h2 := mul_left_cancel₀ h2piI h1
      exact (div_eq_iff hn).mp h2
    have hvalZ : (a.val : ℤ) = k * (n : ℤ) := by exact_mod_cast hval
    have hlt : (a.val : ℤ) < (n : ℤ) := by exact_mod_cast a.val_lt
    have hge : (0 : ℤ) ≤ (a.val : ℤ) := by positivity
    have hk0 : k = 0 := by nlinarith
    rw [hk0, zero_mul] at hvalZ
    have hav : a.val = 0 := by omega
    exact (ZMod.val_eq_zero a).mp hav
  · rintro rfl
    exact charZMod_zero n

lemma sum_charZMod (n : ℕ) [NeZero n] (r : ZMod n) :
    ∑ k : ZMod n, charZMod n (k * r) = if r = 0 then (n : ℂ) else 0 := by
  split_ifs with hr
  · subst hr
    simp [charZMod_zero, ZMod.card]
  · have hne : charZMod n r - 1 ≠ 0 := by
      intro h
      exact hr ((charZMod_eq_one_iff n r).mp (sub_eq_zero.mp h))
    have hmul : charZMod n r * ∑ k : ZMod n, charZMod n (k * r) =
        ∑ k : ZMod n, charZMod n (k * r) := by
      rw [Finset.mul_sum]
      calc ∑ k : ZMod n, charZMod n r * charZMod n (k * r)
          = ∑ k : ZMod n, charZMod n ((k + 1) * r) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← charZMod_add]
              congr 1; ring
        _ = ∑ k : ZMod n, charZMod n (k * r) := by
              exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n))
                (fun k : ZMod n => charZMod n (k * r))
    have hzero : (charZMod n r - 1) * ∑ k : ZMod n, charZMod n (k * r) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left hne

lemma charZMod_re (n : ℕ) [NeZero n] (a : ZMod n) :
    (charZMod n a).re = Real.cos (2 * Real.pi * (a.val : ℝ) / (n : ℝ)) := by
  unfold charZMod
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (n : ℂ) =
        ((2 * Real.pi * (a.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, exp_ofReal_mul_I_re]

lemma charZMod_mul_re (n : ℕ) [NeZero n] (k r : ZMod n) :
    (charZMod n (k * r)).re =
      Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ)) := by
  have hkr : k * r = ((k.val * r.val : ℕ) : ZMod n) := by simp
  rw [hkr, charZMod_natCast]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((k.val * r.val : ℕ) : ℂ) / (n : ℂ) =
        ((2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, exp_ofReal_mul_I_re]

lemma cos_two_pi_mul_neg (n : ℕ) [NeZero n] (k r : ZMod n) :
    Real.cos (2 * Real.pi * ((-k).val : ℝ) * (r.val : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ)) := by
  rw [← charZMod_mul_re, ← charZMod_mul_re]
  have h : (-k) * r = -(k * r) := neg_mul k r
  rw [h, charZMod_neg]
  simp

lemma cos_two_pi_mul_comm (n : ℕ) [NeZero n] (k r : ZMod n) :
    Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (r.val : ℝ) * (k.val : ℝ) / (n : ℝ)) := by
  ring_nf

lemma sum_cos_two_pi_mul (n : ℕ) [NeZero n] (r : ZMod n) :
    ∑ k : ZMod n, Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ)) =
      if r = 0 then (n : ℝ) else 0 := by
  have h := congrArg Complex.re (sum_charZMod n r)
  simp only [Complex.re_sum] at h
  have hcongr : ∑ k : ZMod n, (charZMod n (k * r)).re =
      ∑ k : ZMod n, Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ => charZMod_mul_re n k r
  rw [← hcongr, h]
  split_ifs <;> simp

lemma sum_cos_four_pi_mul (n : ℕ) [NeZero n] (r : ZMod n) :
    ∑ k : ZMod n, Real.cos (4 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ)) =
      if 2 * r = 0 then (n : ℝ) else 0 := by
  have h := congrArg Complex.re (sum_charZMod n (2 * r))
  simp only [Complex.re_sum] at h
  have hcongr : ∑ k : ZMod n, (charZMod n (k * (2 * r))).re =
      ∑ k : ZMod n, Real.cos (4 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnat : k * (2 * r) = ((2 * k.val * r.val : ℕ) : ZMod n) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    rw [hnat, charZMod_natCast]
    have harg :
        2 * (Real.pi : ℂ) * Complex.I * ((2 * k.val * r.val : ℕ) : ℂ) / (n : ℂ) =
          ((4 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, exp_ofReal_mul_I_re]
  rw [← hcongr, h]
  split_ifs <;> simp

end Characters

section DFTAndSpecialSet

/-- The real discrete Fourier transform `w_r = ∑_k x_k cos(2π k r / n)`. -/
noncomputable def dftW {n : ℕ} [NeZero n] (x : ZMod n → ℤ) (r : ZMod n) : ℝ :=
  ∑ k : ZMod n, (x k : ℝ) * Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ))

/-- First-row entry `u_r = w_r / n` of the circulant matrix `U`. -/
noncomputable def entryU {n : ℕ} [NeZero n] (x : ZMod n → ℤ) (r : ZMod n) : ℝ :=
  dftW x r / (n : ℝ)

/-- First-row entry `v_r = (UB)_{0,r}` for `B` with symmetric sign vector `b`. -/
noncomputable def entryV {n : ℕ} [NeZero n] (x b : ZMod n → ℤ) (r : ZMod n) : ℝ :=
  dftW (fun k => x k * b k) r / (n : ℝ)

/-- Admissibility: `x` is a symmetric sign vector with zero-free real DFT (`w_r ≠ 0`). -/
def IsAdmissible {n : ℕ} [NeZero n] (x : ZMod n → ℤ) : Prop :=
  IsSymSignVec x ∧ ∀ r : ZMod n, dftW x r ≠ 0

/-- Flat real symmetric circulant Hadamard matrix: `|u_r| = n^{-1/2}` for all `r`. -/
def IsFlatHadamard {n : ℕ} [NeZero n] (x : ZMod n → ℤ) : Prop :=
  ∀ r : ZMod n, |entryU x r| = 1 / Real.sqrt (n : ℝ)

/-- The exceptional `n = 5` pattern `x = ±(1, -1, -1, -1, -1)`, corresponding to
    `U = ±((2/5) J_5 - I_5)`. -/
def IsFiveExceptional {n : ℕ} [NeZero n] (x : ZMod n → ℤ) : Prop :=
  n = 5 ∧ ((∀ k : ZMod n, x k = if k = 0 then 1 else -1) ∨
           (∀ k : ZMod n, x k = if k = 0 then -1 else 1))

lemma dftW_neg {n : ℕ} [NeZero n] (x : ZMod n → ℤ) (r : ZMod n) :
    dftW x (-r) = dftW x r := by
  unfold dftW
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cos_two_pi_mul_comm n k (-r), cos_two_pi_mul_neg n r k, cos_two_pi_mul_comm n r k]

lemma dftW_zero {n : ℕ} [NeZero n] (x : ZMod n → ℤ) :
    dftW x 0 = ∑ k : ZMod n, (x k : ℝ) := by
  unfold dftW
  simp

lemma dftW_complex_eq {n : ℕ} [NeZero n] {x : ZMod n → ℤ}
    (hsym : ∀ k : ZMod n, x (-k) = x k) (r : ZMod n) :
    (dftW x r : ℂ) = ∑ k : ZMod n, (x k : ℂ) * charZMod n (k * r) := by
  let S : ℂ := ∑ k : ZMod n, (x k : ℂ) * charZMod n (k * r)
  have hre : S.re = dftW x r := by
    simp only [S, dftW, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show ((x k : ℂ) * charZMod n (k * r)).re = (x k : ℝ) * (charZMod n (k * r)).re by
      simp]
    rw [charZMod_mul_re]
  have hconj : starRingEnd ℂ S = S := by
    simp only [S, map_sum, map_mul, map_intCast]
    calc ∑ k : ZMod n, (x k : ℂ) * starRingEnd ℂ (charZMod n (k * r))
        = ∑ k : ZMod n, (x (-k) : ℂ) * charZMod n ((-k) * r) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hsym k, neg_mul, charZMod_neg]
      _ = ∑ k : ZMod n, (x k : ℂ) * charZMod n (k * r) := by
            exact Equiv.sum_comp (Equiv.neg (ZMod n))
              (fun k : ZMod n => (x k : ℂ) * charZMod n (k * r))
  have him : S.im = 0 := by
    have h1 := congrArg Complex.im hconj
    simp at h1
    linarith
  exact Complex.ext (by rw [Complex.ofReal_re, hre]) (by rw [Complex.ofReal_im, him])

lemma dftW_complex_eq_neg {n : ℕ} [NeZero n] {x : ZMod n → ℤ}
    (hsym : ∀ k : ZMod n, x (-k) = x k) (r : ZMod n) :
    (dftW x r : ℂ) = ∑ k : ZMod n, (x k : ℂ) * charZMod n (-(k * r)) := by
  have h := dftW_complex_eq hsym (-r)
  rw [dftW_neg] at h
  simpa [mul_neg] using h

lemma entryU_ne_zero {n : ℕ} [NeZero n] {x : ZMod n → ℤ}
    (hx : IsAdmissible x) (r : ZMod n) : entryU x r ≠ 0 := by
  unfold entryU
  exact div_ne_zero (hx.2 r) (by exact_mod_cast NeZero.ne n)

lemma dftW_neg_sign {n : ℕ} [NeZero n] (x : ZMod n → ℤ) (r : ZMod n) :
    dftW (fun k => -x k) r = -dftW x r := by
  unfold dftW
  simp [Finset.sum_neg_distrib]

/-- The set `S = {r ∈ ℤ/nℤ : 2r = 0}` of self-conjugate indices (`{0}` if `n` is odd,
    `{0, n/2}` if `n` is even). -/
def specialSet (n : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter (fun r : ZMod n => 2 * r = 0)

/-- Cardinality `s = |S|` (`1` if `n` is odd, `2` if `n` is even). -/
def specialCard (n : ℕ) [NeZero n] : ℕ :=
  (specialSet n).card

/-- The element `n / 2` in `ZMod n`. -/
def halfMod (n : ℕ) : ZMod n := ((n / 2 : ℕ) : ZMod n)

lemma two_mul_eq_zero_iff_odd {n : ℕ} [NeZero n] (hodd : Odd n) (r : ZMod n) :
    2 * r = 0 ↔ r = 0 := by
  constructor
  · intro h
    have hcop : Nat.Coprime 2 n := by
      rcases hodd with ⟨m, rfl⟩
      exact Nat.Coprime.symm (by simp)
    let u : (ZMod n)ˣ := ZMod.unitOfCoprime 2 hcop
    have hu : (u : ZMod n) = 2 := ZMod.coe_unitOfCoprime 2 hcop
    have h' : (u : ZMod n) * r = 0 := by rwa [hu]
    simpa using congrArg (fun z => (u⁻¹ : ZMod n) * z) h'
  · rintro rfl; simp

lemma specialSet_odd {n : ℕ} [NeZero n] (hodd : Odd n) :
    specialSet n = {0} := by
  ext r
  simp [specialSet, two_mul_eq_zero_iff_odd hodd]

lemma specialCard_odd {n : ℕ} [NeZero n] (hodd : Odd n) :
    specialCard n = 1 := by
  simp [specialCard, specialSet_odd hodd]

lemma two_mul_halfMod {n : ℕ} (heven : Even n) : 2 * halfMod n = 0 := by
  rcases heven with ⟨m, rfl⟩
  unfold halfMod
  have hm : (m + m) / 2 = m := by omega
  rw [hm]
  norm_cast
  have : 2 * m = m + m := by omega
  rw [this, ZMod.natCast_self]

lemma halfMod_ne_zero {n : ℕ} [NeZero n] (heven : Even n) : halfMod n ≠ 0 := by
  rcases heven with ⟨m, rfl⟩
  have hmpos : 0 < m := by
    have hn := NeZero.pos (m + m)
    omega
  unfold halfMod
  have hm : (m + m) / 2 = m := by omega
  rw [hm]
  intro h
  have hdvd : (m + m) ∣ m := (ZMod.natCast_eq_zero_iff m (m + m)).mp h
  have hle : m + m ≤ m := Nat.le_of_dvd hmpos hdvd
  omega

lemma two_mul_eq_zero_iff_even {n : ℕ} [NeZero n] (heven : Even n) (r : ZMod n) :
    2 * r = 0 ↔ r = 0 ∨ r = halfMod n := by
  constructor
  · intro h
    have hval : ((2 * r.val : ℕ) : ZMod n) = 0 := by
      push_cast
      simpa using h
    have hdvd : n ∣ 2 * r.val := (ZMod.natCast_eq_zero_iff (2 * r.val) n).mp hval
    rcases hdvd with ⟨q, hq⟩
    have hlt : r.val < n := r.val_lt
    have hq_lt : q < 2 := by nlinarith
    have hq01 : q = 0 ∨ q = 1 := by omega
    rcases hq01 with rfl | rfl
    · left
      have hv : r.val = 0 := by omega
      exact (ZMod.val_eq_zero r).mp hv
    · right
      have hv : r.val = n / 2 := by omega
      have hcast : r = ((r.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val r).symm
      rw [hcast, hv]
      rfl
  · rintro (rfl | rfl)
    · simp
    · exact two_mul_halfMod heven

lemma specialSet_even {n : ℕ} [NeZero n] (heven : Even n) :
    specialSet n = {0, halfMod n} := by
  ext r
  simp [specialSet, two_mul_eq_zero_iff_even heven]

lemma specialCard_even {n : ℕ} [NeZero n] (heven : Even n) :
    specialCard n = 2 := by
  rw [specialCard, specialSet_even heven, Finset.card_pair (halfMod_ne_zero heven).symm]

/-- Weight `q_r = 2n - s` if `r ∈ S` (`2r = 0`) and `n - s` otherwise. -/
noncomputable def qWeight (n : ℕ) [NeZero n] (r : ZMod n) : ℝ :=
  if 2 * r = 0 then 2 * (n : ℝ) - (specialCard n : ℝ) else (n : ℝ) - (specialCard n : ℝ)

/-- Normalized squared DFT amplitude `Y_r = w_r^2 / n`. -/
noncomputable def Yval {n : ℕ} [NeZero n] (x : ZMod n → ℤ) (r : ZMod n) : ℝ :=
  (dftW x r) ^ 2 / (n : ℝ)

/-- Normalized DFT amplitude `a_r = |w_r| / √n`. -/
noncomputable def aval {n : ℕ} [NeZero n] (x : ZMod n → ℤ) (r : ZMod n) : ℝ :=
  |dftW x r| / Real.sqrt (n : ℝ)

lemma aval_pos {n : ℕ} [NeZero n] {x : ZMod n → ℤ} (hx : IsAdmissible x) (r : ZMod n) :
    0 < aval x r := by
  unfold aval
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  exact div_pos (abs_pos.mpr (hx.2 r)) (Real.sqrt_pos.mpr hn)

lemma aval_sq {n : ℕ} [NeZero n] (x : ZMod n → ℤ) (r : ZMod n) :
    (aval x r) ^ 2 = Yval x r := by
  unfold aval Yval
  have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  rw [div_pow, sq_abs, Real.sq_sqrt hn]

lemma aval_neg {n : ℕ} [NeZero n] (x : ZMod n → ℤ) (r : ZMod n) :
    aval x (-r) = aval x r := by
  simp [aval, dftW_neg]

lemma Yval_neg {n : ℕ} [NeZero n] (x : ZMod n → ℤ) (r : ZMod n) :
    Yval x (-r) = Yval x r := by
  simp [Yval, dftW_neg]

lemma isFlatHadamard_iff_dftW_sq {n : ℕ} [NeZero n] (x : ZMod n → ℤ) :
    IsFlatHadamard x ↔ ∀ r : ZMod n, (dftW x r) ^ 2 = (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  constructor
  · intro h r
    have hr := h r
    unfold entryU at hr
    rw [abs_div, abs_of_pos hn_pos] at hr
    have hmul : |dftW x r| = Real.sqrt (n : ℝ) := by
      have h1 : |dftW x r| * Real.sqrt (n : ℝ) = (n : ℝ) := by
        have := (div_eq_div_iff hn_pos.ne' hrt_pos.ne').mp hr
        linarith
      nlinarith [hsq]
    calc (dftW x r) ^ 2 = |dftW x r| ^ 2 := (sq_abs _).symm
      _ = Real.sqrt (n : ℝ) ^ 2 := by rw [hmul]
      _ = (n : ℝ) := hsq
  · intro h r
    unfold entryU
    rw [abs_div, abs_of_pos hn_pos]
    have habs : |dftW x r| = Real.sqrt (n : ℝ) := by
      have h1 : |dftW x r| ^ 2 = Real.sqrt (n : ℝ) ^ 2 := by rw [sq_abs, hsq, h r]
      nlinarith [abs_nonneg (dftW x r), hrt_pos]
    rw [habs]
    rw [div_eq_div_iff hn_pos.ne' hrt_pos.ne']
    nlinarith [hsq]

lemma isFlatHadamard_iff_aval_eq_one {n : ℕ} [NeZero n] (x : ZMod n → ℤ) :
    IsFlatHadamard x ↔ ∀ r : ZMod n, aval x r = 1 := by
  rw [isFlatHadamard_iff_dftW_sq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  constructor
  · intro h r
    unfold aval
    rw [div_eq_one_iff_eq hrt_pos.ne']
    have h1 : |dftW x r| ^ 2 = Real.sqrt (n : ℝ) ^ 2 := by rw [sq_abs, hsq, h r]
    nlinarith [abs_nonneg (dftW x r), hrt_pos]
  · intro h r
    have hr := h r
    unfold aval at hr
    have habs : |dftW x r| = Real.sqrt (n : ℝ) := (div_eq_one_iff_eq hrt_pos.ne').mp hr
    calc (dftW x r) ^ 2 = |dftW x r| ^ 2 := (sq_abs _).symm
      _ = Real.sqrt (n : ℝ) ^ 2 := by rw [habs]
      _ = (n : ℝ) := hsq

/-- Normalized functional `G` from equation (4) of the paper. -/
noncomputable def Gfunc {n : ℕ} [NeZero n] (x : ZMod n → ℤ) : ℝ :=
  let c : ℝ := 1 - (specialCard n : ℝ) / (n : ℝ)
  (∑ r : ZMod n, (aval x r - c / aval x r)) - ∑ r ∈ specialSet n, (1 / aval x r)

end DFTAndSpecialSet

section SecondVariation

/-- Entry modulus function `φ(u, v, t) = √(u^2 cos^2 t + v^2 sin^2 t)`. -/
noncomputable def entryMod (u v t : ℝ) : ℝ :=
  Real.sqrt (u ^ 2 * (Real.cos t) ^ 2 + v ^ 2 * (Real.sin t) ^ 2)

/-- The entrywise `L_1`-norm along the one-parameter unitary curve `t ↦ U exp(i t B)`:
    since `B^2 = I`, `U exp(i t B) = (cos t) U + i (sin t) U B`, and all `n` rows are
    cyclic shifts of row `0`. -/
noncomputable def L1Norm {n : ℕ} [NeZero n] (x b : ZMod n → ℤ) (t : ℝ) : ℝ :=
  (n : ℝ) * ∑ r : ZMod n, entryMod (entryU x r) (entryV x b r) t

/-- Matrix entrywise `L_1`-norm identity: summing complex moduli over all `(i, j) ∈ (ℤ/nℤ)^2`
    of `(cos t) U_{i,j} + i (sin t) (UB)_{i,j}` equals `L1Norm x b t`. -/
theorem L1Norm_eq_matrix_sum {n : ℕ} [NeZero n] (x b : ZMod n → ℤ) (t : ℝ) :
    ∑ i : ZMod n, ∑ j : ZMod n,
      ‖((Real.cos t * entryU x (j - i) : ℝ) : ℂ) +
        Complex.I * ((Real.sin t * entryV x b (j - i) : ℝ) : ℂ)‖ =
      L1Norm x b t := by
  have hnorm : ∀ u v : ℝ,
      ‖((Real.cos t * u : ℝ) : ℂ) + Complex.I * ((Real.sin t * v : ℝ) : ℂ)‖ =
        entryMod u v t := by
    intro u v
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    unfold entryMod
    congr 1
    rw [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hnorm]
  have hrow : ∀ i : ZMod n,
      ∑ j : ZMod n, entryMod (entryU x (j - i)) (entryV x b (j - i)) t =
        ∑ r : ZMod n, entryMod (entryU x r) (entryV x b r) t := by
    intro i
    exact Equiv.sum_comp (Equiv.subRight i)
      (fun r : ZMod n => entryMod (entryU x r) (entryV x b r) t)
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rfl

/-- Derivative formula for `f(t) = u^2 cos^2 t + v^2 sin^2 t`. -/
private lemma hasDerivAt_quadTrig (u v t : ℝ) :
    HasDerivAt (fun s => u ^ 2 * (Real.cos s) ^ 2 + v ^ 2 * (Real.sin s) ^ 2)
      ((v ^ 2 - u ^ 2) * Real.sin (2 * t)) t := by
  have hcos : HasDerivAt (fun s => u ^ 2 * (Real.cos s) ^ 2)
      (u ^ 2 * (2 * (Real.cos t) ^ (2 - 1) * (-Real.sin t))) t :=
    ((Real.hasDerivAt_cos t).pow 2).const_mul (u ^ 2)
  have hsin : HasDerivAt (fun s => v ^ 2 * (Real.sin s) ^ 2)
      (v ^ 2 * (2 * (Real.sin t) ^ (2 - 1) * Real.cos t)) t :=
    ((Real.hasDerivAt_sin t).pow 2).const_mul (v ^ 2)
  convert hcos.add hsin using 1
  rw [Real.sin_two_mul]
  ring

private lemma hasDerivAt_sqrt_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have hrpow : HasDerivAt (fun y : ℝ => y ^ ((1 : ℝ) / 2))
      (((1 : ℝ) / 2) * x ^ (((1 : ℝ) / 2) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hfn : Real.sqrt = fun y : ℝ => y ^ ((1 : ℝ) / 2) := funext Real.sqrt_eq_rpow
  have hval : ((1 : ℝ) / 2) * x ^ (((1 : ℝ) / 2) - 1) = 1 / (2 * Real.sqrt x) := by
    have h1 : ((1 : ℝ) / 2) - 1 = -((1 : ℝ) / 2) := by norm_num
    rw [h1, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    ring
  rw [← hval]
  rw [hfn]
  exact hrpow

/-- Near `t = 0`, `entryMod u v` has derivative `((v^2 - u^2) sin(2t)) / (2 entryMod u v t)`. -/
lemma hasDerivAt_entryMod_eventually {u v : ℝ} (hu : u ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (entryMod u v)
        (((v ^ 2 - u ^ 2) * Real.sin (2 * t)) / (2 * entryMod u v t)) t := by
  let q : ℝ → ℝ := fun s => u ^ 2 * (Real.cos s) ^ 2 + v ^ 2 * (Real.sin s) ^ 2
  have hcont : Continuous q :=
    (continuous_const.mul ((continuous_pow 2).comp Real.continuous_cos)).add
      (continuous_const.mul ((continuous_pow 2).comp Real.continuous_sin))
  have hpos0 : (0 : ℝ) < q 0 := by
    simp [q, sq_pos_of_ne_zero hu]
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < q t :=
    hcont.continuousAt.eventually (lt_mem_nhds hpos0)
  filter_upwards [hpos] with t ht
  have hf : HasDerivAt q ((v ^ 2 - u ^ 2) * Real.sin (2 * t)) t := hasDerivAt_quadTrig u v t
  have hsqrt := (hasDerivAt_sqrt_of_pos ht).comp t hf
  have hval :
      1 / (2 * Real.sqrt (q t)) * ((v ^ 2 - u ^ 2) * Real.sin (2 * t)) =
      ((v ^ 2 - u ^ 2) * Real.sin (2 * t)) / (2 * entryMod u v t) := by
    change 1 / (2 * entryMod u v t) * ((v ^ 2 - u ^ 2) * Real.sin (2 * t)) = _
    ring
  have hfn : entryMod u v = Real.sqrt ∘ q := rfl
  rw [← hval]
  rw [hfn]
  exact hsqrt

lemma hasDerivAt_entryMod_zero {u v : ℝ} (hu : u ≠ 0) :
    HasDerivAt (entryMod u v) 0 0 := by
  have h0 := (hasDerivAt_entryMod_eventually (v := v) hu).self_of_nhds
  simpa using h0

lemma deriv_entryMod_zero {u v : ℝ} (hu : u ≠ 0) :
    deriv (entryMod u v) 0 = 0 :=
  (hasDerivAt_entryMod_zero hu).deriv

lemma hasDerivAt_deriv_entryMod_zero {u v : ℝ} (hu : u ≠ 0) :
    HasDerivAt (deriv (entryMod u v)) ((v ^ 2 - u ^ 2) / |u|) 0 := by
  have hev : deriv (entryMod u v) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ((v ^ 2 - u ^ 2) * Real.sin (2 * t)) / (2 * entryMod u v t) := by
    filter_upwards [hasDerivAt_entryMod_eventually (v := v) hu] with t ht
    exact ht.deriv
  have hnum : HasDerivAt (fun t => (v ^ 2 - u ^ 2) * Real.sin (2 * t))
      (2 * (v ^ 2 - u ^ 2)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * 0) * 2) 0 :=
      (Real.hasDerivAt_sin (2 * 0)).comp 0 h1
    have h3 := h2.const_mul (v ^ 2 - u ^ 2)
    convert h3 using 1
    simp [mul_comm]
  have hden : HasDerivAt (fun t => 2 * entryMod u v t) 0 0 := by
    simpa using (hasDerivAt_entryMod_zero (v := v) hu).const_mul (2 : ℝ)
  have hden0 : 2 * entryMod u v 0 ≠ 0 := by
    unfold entryMod
    simp [Real.sqrt_sq_eq_abs, abs_ne_zero.mpr hu]
  have hquot := hnum.div hden hden0
  have hquot' : HasDerivAt
      (fun t => ((v ^ 2 - u ^ 2) * Real.sin (2 * t)) / (2 * entryMod u v t))
      ((v ^ 2 - u ^ 2) / |u|) 0 := by
    convert hquot using 1
    have he0 : entryMod u v 0 = |u| := by
      unfold entryMod
      simp [Real.sqrt_sq_eq_abs]
    rw [he0]
    have habs : |u| ≠ 0 := abs_ne_zero.mpr hu
    simp only [mul_zero, Real.sin_zero, sub_zero]
    field_simp [habs]
  exact hquot'.congr_of_eventuallyEq hev

lemma second_deriv_entryMod_zero {u v : ℝ} (hu : u ≠ 0) :
    deriv (deriv (entryMod u v)) 0 = (v ^ 2 - u ^ 2) / |u| :=
  (hasDerivAt_deriv_entryMod_zero hu).deriv

lemma hasDerivAt_L1Norm_eventually {n : ℕ} [NeZero n] {x b : ZMod n → ℤ}
    (hx : IsAdmissible x) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (L1Norm x b)
        ((n : ℝ) * ∑ r : ZMod n, deriv (entryMod (entryU x r) (entryV x b r)) t) t := by
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ r : ZMod n,
      HasDerivAt (entryMod (entryU x r) (entryV x b r))
        (deriv (entryMod (entryU x r) (entryV x b r)) t) t := by
    rw [Filter.eventually_all]
    intro r
    filter_upwards [hasDerivAt_entryMod_eventually (v := entryV x b r) (entryU_ne_zero hx r)] with t ht
    rw [ht.deriv]
    exact ht
  filter_upwards [hall] with t ht
  unfold L1Norm
  exact (HasDerivAt.fun_sum fun r _ => ht r).const_mul (n : ℝ)

/-- First variation vanishes identically: `L_1'(0) = 0`. -/
theorem deriv_L1Norm_zero {n : ℕ} [NeZero n] {x b : ZMod n → ℤ} (hx : IsAdmissible x) :
    deriv (L1Norm x b) 0 = 0 := by
  have h0 := (hasDerivAt_L1Norm_eventually (b := b) hx).self_of_nhds
  rw [h0.deriv]
  simp [deriv_entryMod_zero (entryU_ne_zero hx _)]

/-- Second derivative `L_1''(0)` has exact closed form `n * ∑_r (v_r^2 - u_r^2) / |u_r|`. -/
theorem hasDerivAt_deriv_L1Norm_zero {n : ℕ} [NeZero n] {x b : ZMod n → ℤ} (hx : IsAdmissible x) :
    HasDerivAt (deriv (L1Norm x b))
      ((n : ℝ) * ∑ r : ZMod n, ((entryV x b r) ^ 2 - (entryU x r) ^ 2) / |entryU x r|) 0 := by
  have hev : deriv (L1Norm x b) =ᶠ[𝓝 (0 : ℝ)]
      fun t => (n : ℝ) * ∑ r : ZMod n, deriv (entryMod (entryU x r) (entryV x b r)) t := by
    filter_upwards [hasDerivAt_L1Norm_eventually (b := b) hx] with t ht
    exact ht.deriv
  have hd : HasDerivAt
      (fun t => (n : ℝ) * ∑ r : ZMod n, deriv (entryMod (entryU x r) (entryV x b r)) t)
      ((n : ℝ) * ∑ r : ZMod n, ((entryV x b r) ^ 2 - (entryU x r) ^ 2) / |entryU x r|) 0 := by
    exact (HasDerivAt.fun_sum fun r _ =>
      hasDerivAt_deriv_entryMod_zero (v := entryV x b r) (entryU_ne_zero hx r)).const_mul (n : ℝ)
  exact hd.congr_of_eventuallyEq hev

theorem second_deriv_L1Norm_zero {n : ℕ} [NeZero n] {x b : ZMod n → ℤ} (hx : IsAdmissible x) :
    deriv (deriv (L1Norm x b)) 0 =
      (n : ℝ) * ∑ r : ZMod n, ((entryV x b r) ^ 2 - (entryU x r) ^ 2) / |entryU x r| :=
  (hasDerivAt_deriv_L1Norm_zero hx).deriv

/-- The normalized negative second variation `Φ(U, B) = -(1/n) L_1''(0)`. -/
noncomputable def phiFunctional {n : ℕ} [NeZero n] (x b : ZMod n → ℤ) : ℝ :=
  -(1 / (n : ℝ)) * deriv (deriv (L1Norm x b)) 0

theorem phiFunctional_eq {n : ℕ} [NeZero n] {x b : ZMod n → ℤ} (hx : IsAdmissible x) :
    phiFunctional x b =
      ∑ r : ZMod n, (|entryU x r| - (entryV x b r) ^ 2 / |entryU x r|) := by
  unfold phiFunctional
  rw [second_deriv_L1Norm_zero hx]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [show -(1 / (n : ℝ)) * ((n : ℝ) *
      ∑ r : ZMod n, ((entryV x b r) ^ 2 - (entryU x r) ^ 2) / |entryU x r|) =
      ∑ r : ZMod n, -(((entryV x b r) ^ 2 - (entryU x r) ^ 2) / |entryU x r|) by
    rw [Finset.sum_neg_distrib]
    field_simp [hn]]
  refine Finset.sum_congr rfl fun r _ => ?_
  have habs : |entryU x r| ≠ 0 := abs_ne_zero.mpr (entryU_ne_zero hx r)
  have hsq : |entryU x r| * |entryU x r| = (entryU x r) ^ 2 := by
    rw [← sq, sq_abs]
  field_simp [habs]
  linarith

/-- Uniform average `E_B[Φ(U, B)]` over `B ∈ 𝒞_n^{sym}`. -/
noncomputable def avgPhi {n : ℕ} [NeZero n] (x : ZMod n → ℤ) : ℝ :=
  avgSym (fun b : SymSignVec n => phiFunctional x b.1)

end SecondVariation

section UniformAverage

/-- Equation (2): `E_B[n^2 v_r^2] = q_r`. -/
theorem avgSym_scaled_v_sq {n : ℕ} [NeZero n] {x : ZMod n → ℤ}
    (hx : IsSymSignVec x) (r : ZMod n) :
    avgSym (fun b : SymSignVec n => ((n : ℝ) * entryV x b.1 r) ^ 2) = qWeight n r := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hexpand : ∀ b : SymSignVec n,
      ((n : ℝ) * entryV x b.1 r) ^ 2 =
        ∑ k : ZMod n, ∑ l : ZMod n,
          ((x k * x l : ℤ) : ℝ) *
            Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ)) *
            Real.cos (2 * Real.pi * (l.val : ℝ) * (r.val : ℝ) / (n : ℝ)) *
            ((b.1 k * b.1 l : ℤ) : ℝ) := by
    intro b
    have hv : (n : ℝ) * entryV x b.1 r = dftW (fun k => x k * b.1 k) r := by
      unfold entryV
      field_simp [hn]
    rw [hv, sq, dftW, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    ring
  simp_rw [hexpand]
  rw [avgSym_sum]
  have hinner : ∀ k : ZMod n,
      avgSym (fun b : SymSignVec n =>
        ∑ l : ZMod n,
          ((x k * x l : ℤ) : ℝ) *
            Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ)) *
            Real.cos (2 * Real.pi * (l.val : ℝ) * (r.val : ℝ) / (n : ℝ)) *
            ((b.1 k * b.1 l : ℤ) : ℝ)) =
      (1 + Real.cos (4 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ))) -
        if 2 * k = 0 then (1 : ℝ) else 0 := by
    intro k
    rw [avgSym_sum]
    have hterm : ∀ l : ZMod n,
        avgSym (fun b : SymSignVec n =>
          ((x k * x l : ℤ) : ℝ) *
            Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ)) *
            Real.cos (2 * Real.pi * (l.val : ℝ) * (r.val : ℝ) / (n : ℝ)) *
            ((b.1 k * b.1 l : ℤ) : ℝ)) =
        if l = k ∨ l = -k then
          (Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ))) ^ 2
        else 0 := by
      intro l
      rw [avgSym_mul_const, avgSym_sign_cov]
      split_ifs with h
      · rw [mul_one]
        rcases h with hlk | hlnk
        · rw [hlk]
          have hxsq : ((x k * x k : ℤ) : ℝ) = 1 := by exact_mod_cast hx.1.mul_self k
          rw [hxsq]; ring
        · rw [hlnk, hx.2 k, cos_two_pi_mul_neg n k r]
          have hxsq : ((x k * x k : ℤ) : ℝ) = 1 := by exact_mod_cast hx.1.mul_self k
          rw [hxsq]; ring
      · simp
    simp_rw [hterm]
    have h2cos :
        2 * (Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ))) ^ 2 =
          1 + Real.cos (4 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ)) := by
      have harg :
          4 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ) =
            2 * (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ)) := by ring
      rw [harg, Real.cos_two_mul]
      ring
    by_cases hk : 2 * k = 0
    · have hkneg : -k = k := by
        have h1 : k + k = 0 := by rwa [two_mul] at hk
        exact neg_eq_of_add_eq_zero_left h1
      have hsum_eq :
          ∑ l : ZMod n,
            (if l = k ∨ l = -k then
              (Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ))) ^ 2
            else 0) =
          (Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ))) ^ 2 := by
        simp [hkneg]
      rw [hsum_eq]
      simp only [hk, ↓reduceIte]
      have hcos4 : Real.cos (4 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ)) = 1 := by
        have hnat : (2 * k) * r = ((2 * k.val * r.val : ℕ) : ZMod n) := by
          push_cast
          simp only [ZMod.natCast_zmod_val]
        have hzero : ((2 * k.val * r.val : ℕ) : ZMod n) = 0 := by
          rw [← hnat, hk, zero_mul]
        have hc := congrArg Complex.re (charZMod_natCast n (2 * k.val * r.val))
        rw [hzero, charZMod_zero, Complex.one_re] at hc
        have harg :
            2 * (Real.pi : ℂ) * Complex.I * ((2 * k.val * r.val : ℕ) : ℂ) / (n : ℂ) =
              ((4 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, exp_ofReal_mul_I_re] at hc
        exact hc.symm
      linarith
    · have hkneg : -k ≠ k := by
        intro h
        apply hk
        rw [two_mul]
        have := congrArg (fun z => z + k) h
        simpa using this.symm
      have hsum_eq :
          ∑ l : ZMod n,
            (if l = k ∨ l = -k then
              (Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ))) ^ 2
            else 0) =
          2 * (Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ))) ^ 2 := by
        have hsplit : ∀ l : ZMod n,
            (if l = k ∨ l = -k then
              (Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ))) ^ 2
            else 0) =
            (if l = k then (Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ))) ^ 2 else 0) +
            (if l = -k then (Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / (n : ℝ))) ^ 2 else 0) := by
          intro l
          by_cases h1 : l = k
          · subst h1; simp [hkneg.symm]
          · by_cases h2 : l = -k
            · subst h2; simp [h1]
            · simp [h1, h2]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib]
        simp [two_mul]
      rw [hsum_eq]
      simp only [hk, ↓reduceIte, sub_zero, h2cos]
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  rw [sum_cos_four_pi_mul]
  have hsc : ∑ k : ZMod n, (if 2 * k = 0 then (1 : ℝ) else 0) = (specialCard n : ℝ) := by
    rw [Finset.sum_boole]
    rfl
  rw [hsc]
  unfold qWeight
  split_ifs <;> ring

/-- Equation (3): Exact reduction `E_B[Φ(U, B)] = (1/n) ∑_r (w_r^2 - q_r) / |w_r|`. -/
theorem avgPhi_exact_reduction {n : ℕ} [NeZero n] {x : ZMod n → ℤ} (hx : IsAdmissible x) :
    avgPhi x = (1 / (n : ℝ)) * ∑ r : ZMod n, ((dftW x r) ^ 2 - qWeight n r) / |dftW x r| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  unfold avgPhi
  simp_rw [phiFunctional_eq hx]
  rw [avgSym_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [avgSym_sub, avgSym_const]
  have hrewrite : ∀ b : SymSignVec n,
      (entryV x b.1 r) ^ 2 / |entryU x r| =
        (1 / ((n : ℝ) * |dftW x r|)) * ((n : ℝ) * entryV x b.1 r) ^ 2 := by
    intro b
    unfold entryU
    rw [abs_div, abs_of_pos hn_pos]
    have hw : |dftW x r| ≠ 0 := abs_ne_zero.mpr (hx.2 r)
    field_simp [hn_pos.ne', hw]
  simp_rw [hrewrite]
  rw [avgSym_mul_const, avgSym_scaled_v_sq hx.1 r]
  unfold entryU
  rw [abs_div, abs_of_pos hn_pos]
  have hw : |dftW x r| ≠ 0 := abs_ne_zero.mpr (hx.2 r)
  have hsq : |dftW x r| * |dftW x r| = (dftW x r) ^ 2 := by
    rw [← sq, sq_abs]
  field_simp [hn_pos.ne', hw]
  linarith

/-- Equation (3)–(4): `E_B[Φ(U, B)] = G / √n`. -/
theorem avgPhi_eq_G {n : ℕ} [NeZero n] {x : ZMod n → ℤ} (hx : IsAdmissible x) :
    avgPhi x = Gfunc x / Real.sqrt (n : ℝ) := by
  rw [avgPhi_exact_reduction hx]
  unfold Gfunc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hspec :
      ∑ r ∈ specialSet n, (1 / aval x r) =
        ∑ r : ZMod n, (if 2 * r = 0 then (1 / aval x r) else 0) := by
    unfold specialSet
    rw [Finset.sum_filter]
  rw [hspec, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [show (∑ x_1 : ZMod n,
      (aval x x_1 - (1 - (specialCard n : ℝ) / (n : ℝ)) / aval x x_1 -
        if 2 * x_1 = 0 then 1 / aval x x_1 else 0)) / Real.sqrt (n : ℝ) =
      ∑ x_1 : ZMod n,
      (aval x x_1 - (1 - (specialCard n : ℝ) / (n : ℝ)) / aval x x_1 -
        if 2 * x_1 = 0 then 1 / aval x x_1 else 0) / Real.sqrt (n : ℝ) by
    simp only [div_eq_mul_inv, Finset.sum_mul]]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold aval qWeight
  have hw : |dftW x r| ≠ 0 := abs_ne_zero.mpr (hx.2 r)
  have hsqw : |dftW x r| ^ 2 = (dftW x r) ^ 2 := sq_abs _
  split_ifs
  · field_simp [hn_pos.ne', hrt_pos.ne', hw]
    nlinarith [hsq, hsqw]
  · field_simp [hn_pos.ne', hrt_pos.ne', hw]
    nlinarith [hsq, hsqw]

lemma avgPhi_neg_sign {n : ℕ} [NeZero n] {x : ZMod n → ℤ} (hx : IsAdmissible x) :
    avgPhi (fun k => -x k) = avgPhi x := by
  have hx' : IsAdmissible (fun k => -x k) := by
    refine ⟨⟨fun k => ?_, fun k => ?_⟩, fun r => ?_⟩
    · rcases hx.1.1 k with h | h <;> simp [h]
    · simp [hx.1.2 k]
    · rw [dftW_neg_sign]; exact neg_ne_zero.mpr (hx.2 r)
  rw [avgPhi_exact_reduction hx', avgPhi_exact_reduction hx]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [dftW_neg_sign]

end UniformAverage

end CirculantInequality
