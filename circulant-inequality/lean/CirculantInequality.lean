import CirculantInequality.Basic
import CirculantInequality.Autocorrelation
import CirculantInequality.Odd
import CirculantInequality.Even
import CirculantInequality.SmallOrders
import CirculantInequality.MatrixEquiv

/-!
# The Banica–Nechita Averaged Second-Variation Inequality for Real Symmetric Orthogonal Circulants

This file assembles all sections of *The Banica–Nechita Averaged Second-Variation Inequality for
Real Symmetric Orthogonal Circulants* (addressing Banica–Nechita 2018, Conjecture 7.8) into the
paper's principal results:
- **Theorem 1 (`circulant_second_variation_main`, matrix form
  `banica_nechita_matrix_second_variation_main`)**: For every `n ≥ 1` (`[NeZero n]`) and every
  admissible (zero-free) `U ∈ 𝒞_n^{sym}`:
  1. `E_B[Φ(U, B)] ≤ 0` (equivalently `E_B[Φ_BN(U, B)] ≤ 0`);
  2. strict inequality `< 0` holds for every odd `n ≥ 7`, every `n ≡ 2 (mod 4)`, and `n ∈ {3, 6}`;
  3. exact equality characterization:
     `E_B[Φ(U, B)] = 0 ↔ n = 1 ∨ (4 ∣ n ∧ U is flat Hadamard) ∨ (n = 5 ∧ U = ±((2/5) J_5 - I_5))`.
- **Corollary 2 (`non_maximality_Un`)**: For every `n ≠ 1, 4, 5` and every admissible non-flat
  `U ∈ 𝒞_n^{sym}`, there exists `B ∈ 𝒞_n^{sym}` along which `L_1'(0) = 0`, `L_1''(0) > 0`, and
  `¬ IsLocalMax (L1Norm x b.1) 0`.
- **Non-Admissible Non-Maximality (`non_admissible_not_local_max`)**: Every non-admissible
  `x : SymSignVec n` (`n ≥ 2`) admits `b : SymSignVec n` along which `L1Norm x b.1` has strictly
  positive right derivative at `t = 0`, hence is not a local maximizer.
- **Order-5 Exceptional Non-Maximality (`five_exceptional_not_local_max_U5`)**: For
  `U_5 = ±((2/5) J_5 - I_5)`, along the continuous unitary curve
  `t ↦ U_5 exp(i t (E_{01} + E_{10})) ∈ U(5)`, the entrywise `ℓ¹`-norm satisfies `L_1'(0) = 0`,
  `L_1''(0) = 1 / 3 > 0`, and `¬ IsLocalMax`.
- **Unconditional `U(n)`-Topology Non-Maximality (`banica_nechita_circulant_complete`,
  `banica_nechita_circulant_not_local_max_Un`, `banica_nechita_matrix_not_local_max_Un`)**:
  For EVERY `n ≥ 1` and EVERY `U ∈ 𝒞_n^{sym}` (with no admissibility assumption and no `n = 5`
  exception), if `U` is not flat Hadamard, then every entrywise `ε`-neighborhood of `U` in `U(n)`
  contains a unitary matrix `W` with strictly larger entrywise `ℓ¹`-norm.
-/

namespace CirculantInequality

open scoped BigOperators
open Filter Topology

section MainTheorem

/-- Theorem 1 (Main Theorem): Uniform averaged second-variation inequality and sharp
    equality classification across all orders `n ≥ 1`. -/
theorem circulant_second_variation_main {n : ℕ} [NeZero n]
    {x : ZMod n → ℤ} (hx : IsAdmissible x) :
    avgPhi x ≤ 0 ∧
      ((Odd n ∧ 7 ≤ n) ∨ n % 4 = 2 → avgPhi x < 0) ∧
      (avgPhi x = 0 ↔ n = 1 ∨ (4 ∣ n ∧ IsFlatHadamard x) ∨ IsFiveExceptional x) := by
  have hn_pos : 0 < n := NeZero.pos n
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_posR
  have hcases :
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨
      (Odd n ∧ 5 ≤ n) ∨ (4 ∣ n ∧ 8 ≤ n) ∨ (n % 4 = 2 ∧ 10 ≤ n) := by
    by_cases h1 : n = 1
    · exact Or.inl h1
    by_cases h2 : n = 2
    · exact Or.inr (Or.inl h2)
    by_cases h3 : n = 3
    · exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : n = 4
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    by_cases h6 : n = 6
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
    · by_cases h4d : 4 ∣ n
      · right; right; right; right; right; right; left
        exact ⟨h4d, by rcases h4d with ⟨k, rfl⟩; omega⟩
      · right; right; right; right; right; right; right
        refine ⟨?_, ?_⟩ <;> omega
    · right; right; right; right; right; left
      exact ⟨hodd, by rcases hodd with ⟨m, rfl⟩; omega⟩
  rcases hcases with rfl | rfl | rfl | rfl | rfl | ⟨hodd, hn5⟩ | ⟨hdvd4, hn8⟩ | ⟨hmod2, hn10⟩
  · -- n = 1
    have ⟨h0, _⟩ := small_order_one hx
    refine ⟨h0.le, ?_, ?_⟩
    · rintro (⟨_, h7⟩ | hm) <;> omega
    · simp [h0]
  · -- n = 2 (no admissible pattern)
    exact absurd hx small_order_two_not_admissible
  · -- n = 3
    have hval := small_order_three hx
    refine ⟨by linarith, ?_, ?_⟩
    · intro _; linarith
    · constructor
      · intro h0; linarith
      · rintro (h1 | ⟨hd4, _⟩ | ⟨h5, _⟩)
        · omega
        · omega
        · omega
  · -- n = 4
    have ⟨h0, hflat⟩ := small_order_four hx
    refine ⟨h0.le, ?_, ?_⟩
    · rintro (⟨hodd, _⟩ | hm)
      · rcases hodd with ⟨m, hm'⟩; omega
      · omega
    · constructor
      · intro _; exact Or.inr (Or.inl ⟨dvd_refl 4, hflat⟩)
      · intro _; exact h0
  · -- n = 6
    have hval := small_order_six hx
    refine ⟨by linarith, ?_, ?_⟩
    · intro _; linarith
    · constructor
      · intro h0; linarith
      · rintro (h1 | ⟨hd4, _⟩ | ⟨h5, _⟩) <;> omega
  · -- Odd n ≥ 5
    have ⟨hle, heq⟩ := odd_orders_ge_five hodd hn5 hx
    refine ⟨hle, ?_, ?_⟩
    · rintro (⟨_, hn7⟩ | hmod2)
      · exact odd_orders_ge_seven_strict hodd hn7 hx
      · rcases hodd with ⟨m, rfl⟩; omega
    · rw [heq]
      constructor
      · intro h5; exact Or.inr (Or.inr h5)
      · rintro (h1 | ⟨hd4, _⟩ | h5)
        · omega
        · rcases hodd with ⟨m, rfl⟩; rcases hd4 with ⟨k, hk⟩; omega
        · exact h5
  · -- 4 ∣ n, n ≥ 8
    have ⟨hGle, hGeq⟩ := even_div_four_ge_eight hdvd4 hn8 hx
    have havg : avgPhi x = Gfunc x / Real.sqrt (n : ℝ) := avgPhi_eq_G hx
    have hle : avgPhi x ≤ 0 := by
      rw [havg]
      exact div_nonpos_of_nonpos_of_nonneg hGle hrt_pos.le
    have hiff : avgPhi x = 0 ↔ IsFlatHadamard x := by
      rw [havg, div_eq_zero_iff]
      simp [hrt_pos.ne', hGeq]
    refine ⟨hle, ?_, ?_⟩
    · rintro (⟨hodd, _⟩ | hmod2)
      · rcases hdvd4 with ⟨k, rfl⟩; rcases hodd with ⟨m, hm⟩; omega
      · rcases hdvd4 with ⟨k, rfl⟩; omega
    · rw [hiff]
      constructor
      · intro hf; exact Or.inr (Or.inl ⟨hdvd4, hf⟩)
      · rintro (h1 | ⟨_, hf⟩ | ⟨h5, _⟩)
        · omega
        · exact hf
        · omega
  · -- n % 4 = 2, n ≥ 10
    have hGlt := even_mod_four_eq_two_ge_ten hmod2 hn10 hx
    have havg : avgPhi x = Gfunc x / Real.sqrt (n : ℝ) := avgPhi_eq_G hx
    have hlt : avgPhi x < 0 := by
      rw [havg]
      exact div_neg_of_neg_of_pos hGlt hrt_pos
    refine ⟨hlt.le, fun _ => hlt, ?_⟩
    constructor
    · intro h0; exact absurd h0 hlt.ne
    · rintro (h1 | ⟨hd4, _⟩ | ⟨h5, _⟩)
      · omega
      · rcases hd4 with ⟨k, rfl⟩; omega
      · omega

end MainTheorem

section NonMaximality

/-- Calculus lemma: if `f` is differentiable in a neighborhood of `0`, `f'(0) = 0`, and
    `f''(0) > 0`, then `0` is not a local maximum of `f`. -/
private lemma not_isLocalMax_of_second_deriv_pos {f : ℝ → ℝ} {d2 : ℝ}
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (deriv f t) t)
    (hd1 : deriv f 0 = 0)
    (hd2 : HasDerivAt (deriv f) d2 0)
    (hd2_pos : 0 < d2) :
    ¬ IsLocalMax f 0 := by
  intro hmax
  have htend := hd2.tendsto_slope_zero_right
  have hslope_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (deriv f (0 + t) - deriv f 0) := by
    have := htend.eventually (lt_mem_nhds hd2_pos)
    filter_upwards [this] with t ht
    simpa [smul_eq_mul] using ht
  have hderiv_pos_nhds : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv f t := by
    filter_upwards [hslope_pos, self_mem_nhdsWithin] with t ht htpos
    have ht0 : (0 : ℝ) < t := htpos
    rw [zero_add, hd1, sub_zero] at ht
    have hmul : 0 < t * (t⁻¹ * deriv f t) := mul_pos ht0 ht
    rwa [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hmul
  rw [Metric.eventually_nhds_iff] at hdiff
  rcases hdiff with ⟨ε₁, hε₁_pos, hdiff_ball⟩
  have hmax_ev : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 := hmax
  rw [Metric.eventually_nhds_iff] at hmax_ev
  rcases hmax_ev with ⟨ε₂, hε₂_pos, hmax_ball⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hderiv_pos_nhds
  rcases hderiv_pos_nhds with ⟨ε₃, hε₃_pos, hderiv_ball⟩
  let δ : ℝ := min ε₁ (min ε₂ ε₃) / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < ε₁ := by
    have : min ε₁ (min ε₂ ε₃) ≤ ε₁ := min_le_left _ _
    dsimp only [δ]; linarith
  have hδ_lt2 : δ < ε₂ := by
    have : min ε₁ (min ε₂ ε₃) ≤ ε₂ := le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp only [δ]; linarith
  have hδ_lt3 : δ < ε₃ := by
    have : min ε₁ (min ε₂ ε₃) ≤ ε₃ := le_trans (min_le_right _ _) (min_le_right _ _)
    dsimp only [δ]; linarith
  have hcont : ContinuousOn f (Set.Icc 0 δ) := by
    intro t ht
    have hdist : dist t 0 < ε₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2]
    exact (hdiff_ball hdist).continuousAt.continuousWithinAt
  have hderiv_Ioo : ∀ t ∈ Set.Ioo 0 δ, HasDerivAt f (deriv f t) t := by
    intro t ht
    have hdist : dist t 0 < ε₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      linarith [ht.2]
    exact hdiff_ball hdist
  rcases exists_hasDerivAt_eq_slope f (deriv f) hδ_pos hcont hderiv_Ioo with ⟨c, hc, hc_eq⟩
  have hc_pos : 0 < deriv f c := by
    have hdist : dist c 0 < ε₃ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
      linarith [hc.2]
    exact hderiv_ball hdist hc.1
  have hfδ_le : f δ ≤ f 0 := by
    have hdist : dist δ 0 < ε₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact hδ_lt2
    exact hmax_ball hdist
  have hslope_nonpos : (f δ - f 0) / (δ - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- Whenever an admissible `x` has strictly negative average `avgPhi x < 0`, some direction
    `b ∈ SymSignVec n` satisfies `L_1'(0) = 0`, `L_1''(0) > 0`, and `¬ IsLocalMax`. -/
private lemma exists_dir_of_avgPhi_neg {n : ℕ} [NeZero n]
    {x : ZMod n → ℤ} (hx : IsAdmissible x) (hlt : avgPhi x < 0) :
    ∃ b : SymSignVec n,
      deriv (L1Norm x b.1) 0 = 0 ∧
      0 < deriv (deriv (L1Norm x b.1)) 0 ∧
      ¬ IsLocalMax (L1Norm x b.1) 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hcard_pos : (0 : ℝ) < (Fintype.card (SymSignVec n) : ℝ) := by
    exact_mod_cast card_symSignVec_pos n
  have hsum_pos : 0 < ∑ b : SymSignVec n, deriv (deriv (L1Norm x b.1)) 0 := by
    unfold avgPhi avgSym phiFunctional at hlt
    rw [div_lt_iff₀ hcard_pos, zero_mul] at hlt
    rw [← Finset.mul_sum] at hlt
    have hcoeff : -(1 / (n : ℝ)) < 0 := by
      have : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
      linarith
    nlinarith
  have hex : ∃ b : SymSignVec n, 0 < deriv (deriv (L1Norm x b.1)) 0 := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ b : SymSignVec n, deriv (deriv (L1Norm x b.1)) 0 ≤ 0 :=
      Finset.sum_nonpos fun b _ => hall b
    linarith
  rcases hex with ⟨b, hb_pos⟩
  have hd1 : deriv (L1Norm x b.1) 0 = 0 := deriv_L1Norm_zero hx
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (L1Norm x b.1) (deriv (L1Norm x b.1) t) t := by
    filter_upwards [hasDerivAt_L1Norm_eventually (b := b.1) hx] with t ht
    rw [ht.deriv]
    exact ht
  have hd2 : HasDerivAt (deriv (L1Norm x b.1)) (deriv (deriv (L1Norm x b.1)) 0) 0 := by
    have h := hasDerivAt_deriv_L1Norm_zero (b := b.1) hx
    rw [h.deriv]
    exact h
  exact ⟨b, hd1, hb_pos, not_isLocalMax_of_second_deriv_pos hdiff hd1 hd2 hb_pos⟩

/-- Corollary 2 (Non-Maximality on `U(n)`):
    For every `n ≠ 1, 4, 5` and every admissible non-flat `U ∈ 𝒞_n^{sym}`, there exists
    a direction `B ∈ 𝒞_n^{sym}` along which `L_1'(0) = 0`, `L_1''(0) > 0`, and `0` is not
    a local maximizer of `t ↦ ‖U exp(i t B)‖_1`. -/
theorem non_maximality_Un {n : ℕ} [NeZero n]
    (hn1 : n ≠ 1) (hn4 : n ≠ 4) (hn5 : n ≠ 5)
    {x : ZMod n → ℤ} (hx : IsAdmissible x) (hnotflat : ¬ IsFlatHadamard x) :
    ∃ b : SymSignVec n,
      deriv (L1Norm x b.1) 0 = 0 ∧
      0 < deriv (deriv (L1Norm x b.1)) 0 ∧
      ¬ IsLocalMax (L1Norm x b.1) 0 := by
  have ⟨hle, _, heq⟩ := circulant_second_variation_main hx
  have hlt : avgPhi x < 0 := by
    refine lt_of_le_of_ne hle ?_
    intro h0
    rcases heq.mp h0 with rfl | ⟨_, hflat⟩ | ⟨rfl, _⟩
    · exact hn1 rfl
    · exact hnotflat hflat
    · exact hn5 rfl
  exact exists_dir_of_avgPhi_neg hx hlt

end NonMaximality

section UnitaryCurves

/-- Explicit unitarity predicate on `n × n` complex matrices indexed by `ZMod n`:
    both `M M^* = I` and `M^* M = I`. -/
def IsUnitaryMat {n : ℕ} [NeZero n] (M : ZMod n → ZMod n → ℂ) : Prop :=
  (∀ i j : ZMod n, ∑ k : ZMod n, M i k * starRingEnd ℂ (M j k) = if i = j then 1 else 0) ∧
  (∀ i j : ZMod n, ∑ k : ZMod n, starRingEnd ℂ (M k i) * M k j = if i = j then 1 else 0)

/-- The real symmetric orthogonal circulant matrix `U(x)` associated with `x : SymSignVec n`. -/
noncomputable def circulantMat {n : ℕ} [NeZero n] (x : ZMod n → ℤ) (i j : ZMod n) : ℂ :=
  ((entryU x (j - i) : ℝ) : ℂ)

/-- The one-parameter unitary curve `t ↦ U(x) exp(i t B) = (cos t) U(x) + i (sin t) U(x) B`. -/
noncomputable def circulantCurve {n : ℕ} [NeZero n] (x b : ZMod n → ℤ) (t : ℝ)
    (i j : ZMod n) : ℂ :=
  ((Real.cos t * entryU x (j - i) : ℝ) : ℂ) +
    Complex.I * ((Real.sin t * entryV x b (j - i) : ℝ) : ℂ)

lemma circulantCurve_zero {n : ℕ} [NeZero n] (x b : ZMod n → ℤ) :
    circulantCurve x b 0 = circulantMat x := by
  ext i j
  simp [circulantCurve, circulantMat]

lemma circulantCurve_symm {n : ℕ} [NeZero n] (x b : ZMod n → ℤ) (t : ℝ) (i j : ZMod n) :
    circulantCurve x b t i j = circulantCurve x b t j i := by
  unfold circulantCurve entryU entryV
  have h1 : dftW x (j - i) = dftW x (i - j) := by
    rw [show j - i = -(i - j) by ring, dftW_neg]
  have h2 : dftW (fun k => x k * b k) (j - i) = dftW (fun k => x k * b k) (i - j) := by
    rw [show j - i = -(i - j) by ring, dftW_neg]
  rw [h1, h2]

lemma isUnitaryMat_mul {n : ℕ} [NeZero n] {A B : ZMod n → ZMod n → ℂ}
    (hA : IsUnitaryMat A) (hB : IsUnitaryMat B) :
    IsUnitaryMat (fun i j => ∑ k : ZMod n, A i k * B k j) := by
  constructor
  · intro i j
    calc ∑ k : ZMod n, (∑ p : ZMod n, A i p * B p k) *
            starRingEnd ℂ (∑ q : ZMod n, A j q * B q k)
        = ∑ p : ZMod n, ∑ q : ZMod n,
            A i p * starRingEnd ℂ (A j q) *
              ∑ k : ZMod n, B p k * starRingEnd ℂ (B q k) := by
            simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ p : ZMod n, ∑ q : ZMod n,
            A i p * starRingEnd ℂ (A j q) * (if p = q then 1 else 0) := by
            refine Finset.sum_congr rfl fun p _ =>
              Finset.sum_congr rfl fun q _ => by rw [hB.1 p q]
      _ = ∑ p : ZMod n, A i p * starRingEnd ℂ (A j p) := by
            refine Finset.sum_congr rfl fun p _ => by simp
      _ = if i = j then 1 else 0 := hA.1 i j
  · intro i j
    calc ∑ k : ZMod n, starRingEnd ℂ (∑ p : ZMod n, A k p * B p i) *
            (∑ q : ZMod n, A k q * B q j)
        = ∑ p : ZMod n, ∑ q : ZMod n,
            starRingEnd ℂ (B p i) * B q j *
              ∑ k : ZMod n, starRingEnd ℂ (A k p) * A k q := by
            simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ p : ZMod n, ∑ q : ZMod n,
            starRingEnd ℂ (B p i) * B q j * (if p = q then 1 else 0) := by
            refine Finset.sum_congr rfl fun p _ =>
              Finset.sum_congr rfl fun q _ => by rw [hA.2 p q]
      _ = ∑ p : ZMod n, starRingEnd ℂ (B p i) * B p j := by
            refine Finset.sum_congr rfl fun p _ => by simp
      _ = if i = j then 1 else 0 := hB.2 i j

/-- For any symmetric sign vectors `x, b` and any `t : ℝ`, `U(x) exp(i t B)` is unitary. -/
theorem isUnitaryMat_circulantCurve {n : ℕ} [NeZero n]
    {x b : ZMod n → ℤ} (hx : IsSymSignVec x) (hb : IsSymSignVec b) (t : ℝ) :
    IsUnitaryMat (circulantCurve x b t) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  let lam : ZMod n → ℂ := fun p =>
    (x p : ℂ) * ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) * (b p : ℂ))
  have hlam_unit : ∀ p : ZMod n, lam p * starRingEnd ℂ (lam p) = 1 := by
    intro p
    have hxsq : (x p : ℂ) ^ 2 = 1 := by exact_mod_cast hx.1.sq_eq_one p
    have hbsq : (b p : ℂ) ^ 2 = 1 := by exact_mod_cast hb.1.sq_eq_one p
    have htrig : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq t
    dsimp only [lam]
    simp only [map_mul, map_add, map_intCast, Complex.conj_ofReal, Complex.conj_I]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc ((x p : ℂ) * ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) * (b p : ℂ))) *
            ((x p : ℂ) * ((Real.cos t : ℂ) + -Complex.I * (Real.sin t : ℂ) * (b p : ℂ)))
        = (x p : ℂ) ^ 2 * ((Real.cos t : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sin t : ℂ) ^ 2 * (b p : ℂ) ^ 2) := by
            ring
      _ = 1 * ((Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2) := by
            rw [hxsq, hbsq, hI2]; ring
      _ = 1 := by rw [htrig, one_mul]
  have hfourier : ∀ i j : ZMod n,
      circulantCurve x b t i j =
        (1 / (n : ℂ)) * ∑ p : ZMod n, lam p * charZMod n (p * (j - i)) := by
    intro i j
    unfold circulantCurve entryU entryV
    have hu : ((dftW x (j - i) / (n : ℝ) : ℝ) : ℂ) =
        (1 / (n : ℂ)) * ∑ p : ZMod n, (x p : ℂ) * charZMod n (p * (j - i)) := by
      rw [Complex.ofReal_div, Complex.ofReal_natCast, dftW_complex_eq hx.2 (j - i)]
      ring
    have hv : ((dftW (fun k => x k * b k) (j - i) / (n : ℝ) : ℝ) : ℂ) =
        (1 / (n : ℂ)) * ∑ p : ZMod n, ((x p : ℂ) * (b p : ℂ)) * charZMod n (p * (j - i)) := by
      rw [Complex.ofReal_div, Complex.ofReal_natCast, dftW_complex_eq (hx.mul hb).2 (j - i)]
      simp only [Int.cast_mul]
      ring
    rw [Complex.ofReal_mul, Complex.ofReal_mul, hu, hv]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [lam]
    ring
  have hrows : ∀ i j : ZMod n,
      ∑ k : ZMod n, circulantCurve x b t i k * starRingEnd ℂ (circulantCurve x b t j k) =
        if i = j then 1 else 0 := by
    intro i j
    have hconj_n : starRingEnd ℂ (1 / (n : ℂ)) = 1 / (n : ℂ) := by
      simp
    simp_rw [hfourier]
    calc ∑ k : ZMod n,
            ((1 / (n : ℂ)) * ∑ p : ZMod n, lam p * charZMod n (p * (k - i))) *
            starRingEnd ℂ ((1 / (n : ℂ)) * ∑ q : ZMod n, lam q * charZMod n (q * (k - j)))
        = (1 / (n : ℂ)) * (1 / (n : ℂ)) *
            ∑ p : ZMod n, ∑ q : ZMod n,
              lam p * starRingEnd ℂ (lam q) * charZMod n (q * j - p * i) *
                ∑ k : ZMod n, charZMod n (k * (p - q)) := by
            simp_rw [map_mul, hconj_n, map_sum, map_mul, ← charZMod_neg]
            have hpull : ∀ k : ZMod n,
                ((1 / (n : ℂ)) * ∑ p : ZMod n, lam p * charZMod n (p * (k - i))) *
                ((1 / (n : ℂ)) * ∑ q : ZMod n, starRingEnd ℂ (lam q) * charZMod n (-(q * (k - j)))) =
                (1 / (n : ℂ)) * (1 / (n : ℂ)) *
                  ∑ p : ZMod n, ∑ q : ZMod n,
                    lam p * starRingEnd ℂ (lam q) * charZMod n (q * j - p * i) *
                      charZMod n (k * (p - q)) := by
              intro k
              rw [show ((1 / (n : ℂ)) * ∑ p : ZMod n, lam p * charZMod n (p * (k - i))) *
                  ((1 / (n : ℂ)) * ∑ q : ZMod n, starRingEnd ℂ (lam q) * charZMod n (-(q * (k - j)))) =
                  (1 / (n : ℂ)) * (1 / (n : ℂ)) *
                    ((∑ p : ZMod n, lam p * charZMod n (p * (k - i))) *
                     (∑ q : ZMod n, starRingEnd ℂ (lam q) * charZMod n (-(q * (k - j))))) by ring]
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => ?_
              have hch : charZMod n (p * (k - i)) * charZMod n (-(q * (k - j))) =
                  charZMod n (q * j - p * i) * charZMod n (k * (p - q)) := by
                rw [← charZMod_add, ← charZMod_add]
                congr 1; ring
              calc (lam p * charZMod n (p * (k - i))) *
                      (starRingEnd ℂ (lam q) * charZMod n (-(q * (k - j))))
                  = lam p * starRingEnd ℂ (lam q) *
                      (charZMod n (p * (k - i)) * charZMod n (-(q * (k - j)))) := by ring
                _ = lam p * starRingEnd ℂ (lam q) *
                      (charZMod n (q * j - p * i) * charZMod n (k * (p - q))) := by rw [hch]
                _ = lam p * starRingEnd ℂ (lam q) * charZMod n (q * j - p * i) *
                      charZMod n (k * (p - q)) := by ring
            simp_rw [hpull, ← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
      _ = (1 / (n : ℂ)) * (1 / (n : ℂ)) *
            ∑ p : ZMod n, lam p * starRingEnd ℂ (lam p) * charZMod n (p * (j - i)) * (n : ℂ) := by
            congr 1
            refine Finset.sum_congr rfl fun p _ => ?_
            have hq : ∀ q : ZMod n,
                lam p * starRingEnd ℂ (lam q) * charZMod n (q * j - p * i) *
                  ∑ k : ZMod n, charZMod n (k * (p - q)) =
                if q = p then lam p * starRingEnd ℂ (lam p) * charZMod n (p * (j - i)) * (n : ℂ) else 0 := by
              intro q
              rw [sum_charZMod]
              by_cases hqp : q = p
              · subst hqp
                simp only [sub_self, ↓reduceIte]
                rw [show q * j - q * i = q * (j - i) by ring]
              · have hpq : p - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hqp)
                simp [hqp, hpq]
            simp_rw [hq]
            simp
      _ = (1 / (n : ℂ)) * ∑ p : ZMod n, charZMod n (p * (j - i)) := by
            simp_rw [hlam_unit, one_mul, ← Finset.sum_mul]
            field_simp [hnC]
      _ = if i = j then 1 else 0 := by
            rw [sum_charZMod]
            by_cases hij : i = j
            · subst hij
              simp only [sub_self, ↓reduceIte]
              field_simp [hnC]
            · have hji : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
              simp [hij, hji]
  refine ⟨hrows, fun i j => ?_⟩
  have hcol : ∑ k : ZMod n, starRingEnd ℂ (circulantCurve x b t k i) * circulantCurve x b t k j =
      ∑ k : ZMod n, circulantCurve x b t j k * starRingEnd ℂ (circulantCurve x b t i k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [circulantCurve_symm x b t k i, circulantCurve_symm x b t k j, mul_comm]
  rw [hcol, hrows j i]
  by_cases hij : i = j <;> simp [hij, eq_comm]

lemma isUnitaryMat_circulantMat {n : ℕ} [NeZero n]
    {x : ZMod n → ℤ} (hx : IsSymSignVec x) :
    IsUnitaryMat (circulantMat x) := by
  have h1 : IsSymSignVec (fun _ : ZMod n => (1 : ℤ)) := ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  rw [← circulantCurve_zero x (fun _ => 1)]
  exact isUnitaryMat_circulantCurve hx h1 0

lemma continuous_circulantCurve_entry {n : ℕ} [NeZero n]
    (x b : ZMod n → ℤ) (i j : ZMod n) :
    Continuous (fun t : ℝ => circulantCurve x b t i j) := by
  unfold circulantCurve
  exact (Complex.continuous_ofReal.comp (Real.continuous_cos.mul continuous_const)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_sin.mul continuous_const)))

lemma continuous_circulantCurve {n : ℕ} [NeZero n] (x b : ZMod n → ℤ) :
    Continuous (circulantCurve x b) :=
  continuous_pi fun i => continuous_pi fun j => continuous_circulantCurve_entry x b i j

/-- Matrix exponential curve match: `U_C * exp(i t B_C) = Matrix.of (circulantCurve x b t)`. -/
theorem realCirculantMat_mul_exp_eq_circulantCurve {n : ℕ} [NeZero n]
    {x b : ZMod n → ℤ} (hx : IsSymSignVec x) (hb : IsSymSignVec b) (t : ℝ) :
    (realCirculantMat x).map Complex.ofReal *
      NormedSpace.exp ((Complex.I * (t : ℂ)) • (realCirculantMat b).map Complex.ofReal) =
      Matrix.of (circulantCurve x b t) := by
  have hB : IsRealSymOrthCirculant (realCirculantMat b) :=
    isRealSymOrthCirculant_realCirculantMat hb
  rw [exp_I_smul_realSymOrthCirculant hB t, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, realCirculantMat_mul_eq hx hb]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, realCirculantMat,
    Matrix.of_apply, smul_eq_mul, circulantCurve, entryV, entryU]
  push_cast
  ring

end UnitaryCurves

section NonAdmissible

/-- For every `n ≥ 2` and every `r : ZMod n`, the variance weight `q_r` is strictly positive. -/
lemma qWeight_pos_of_two_le {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (r : ZMod n) :
    0 < qWeight n r := by
  unfold qWeight
  rcases Nat.even_or_odd n with heven | hodd
  · rw [specialCard_even heven]
    by_cases hn2_eq : n = 2
    · subst hn2_eq
      have h2r : 2 * r = 0 := by
        have hlt := r.val_lt
        have hv : r.val = 0 ∨ r.val = 1 := by omega
        rcases hv with h | h
        · rw [(ZMod.val_eq_zero r).mp h]; simp
        · rw [← ZMod.natCast_zmod_val r, h]; decide
      simp only [h2r, ↓reduceIte]
      norm_num
    · have hn4 : (4 : ℝ) ≤ (n : ℝ) := by
        rcases heven with ⟨m, rfl⟩
        exact_mod_cast (by omega : 4 ≤ m + m)
      push_cast
      split_ifs <;> linarith
  · rw [specialCard_odd hodd]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by
      rcases hodd with ⟨m, rfl⟩
      exact_mod_cast (by omega : 3 ≤ 2 * m + 1)
    push_cast
    split_ifs <;> linarith

/-- Calculus lemma: a strictly positive right derivative at `0` precludes a local maximum at `0`. -/
private lemma not_isLocalMax_of_right_deriv_pos {f : ℝ → ℝ} {d1 : ℝ}
    (hd : HasDerivWithinAt f d1 (Set.Ici 0) 0) (hd_pos : 0 < d1) :
    ¬ IsLocalMax f 0 := by
  intro hmax
  have htend : Tendsto (slope f 0) (𝓝[>] (0 : ℝ)) (𝓝 d1) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hd
    have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
      ext x
      simp [lt_iff_le_and_ne, ne_comm]
    rwa [hset] at h
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope f 0 t :=
    htend.eventually (lt_mem_nhds hd_pos)
  have hgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 < f t := by
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht htpos
    have ht0 : (0 : ℝ) < t := htpos
    rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right ht0] at ht
    linarith
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ f 0 :=
    nhdsWithin_le_nhds hmax
  rcases (hgt.and hle).exists with ⟨t, h1, h2⟩
  linarith

/-- Right derivative at `0` of `t ↦ √(0^2 cos^2 t + v^2 sin^2 t)` equals `|v|`. -/
private lemma hasDerivWithinAt_entryMod_zero_left (v : ℝ) :
    HasDerivWithinAt (entryMod 0 v) |v| (Set.Ici 0) 0 := by
  have hev : entryMod 0 v =ᶠ[𝓝[≥] (0 : ℝ)] fun t => |v| * Real.sin t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_div_two_pos)] with t ht0 htpi
    have hge : 0 ≤ t := ht0
    have hle : t ≤ Real.pi := by linarith [Real.pi_pos, show t < Real.pi / 2 from htpi]
    have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi hge hle
    unfold entryMod
    have hsq : (0 : ℝ) ^ 2 * (Real.cos t) ^ 2 + v ^ 2 * (Real.sin t) ^ 2 = (|v| * Real.sin t) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (abs_nonneg v) hsin_nn)]
  have hderiv : HasDerivAt (fun t : ℝ => |v| * Real.sin t) |v| 0 := by
    simpa using (Real.hasDerivAt_sin 0).const_mul |v|
  exact hderiv.hasDerivWithinAt.congr_of_eventuallyEq hev (by unfold entryMod; simp)

/-- Non-Admissible Non-Maximality:
    Every non-admissible `x : SymSignVec n` for `n ≥ 2` admits `b ∈ SymSignVec n` along which
    `L1Norm x b.1` has strictly positive right derivative at `0`, hence is not a local maximizer. -/
theorem non_admissible_not_local_max {n : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    {x : ZMod n → ℤ} (hx : IsSymSignVec x) (hnotadm : ¬ IsAdmissible x) :
    ∃ b : SymSignVec n,
      0 < ((n : ℝ) * ∑ r : ZMod n, if entryU x r = 0 then |entryV x b.1 r| else 0) ∧
      HasDerivWithinAt (L1Norm x b.1)
        ((n : ℝ) * ∑ r : ZMod n, if entryU x r = 0 then |entryV x b.1 r| else 0)
        (Set.Ici 0) 0 ∧
      ¬ IsLocalMax (L1Norm x b.1) 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hex_zero : ∃ r₀ : ZMod n, dftW x r₀ = 0 := by
    by_contra hall
    push Not at hall
    exact hnotadm ⟨hx, hall⟩
  rcases hex_zero with ⟨r₀, hr₀⟩
  have hu₀ : entryU x r₀ = 0 := by simp [entryU, hr₀]
  have hqpos : 0 < qWeight n r₀ := qWeight_pos_of_two_le hn2 r₀
  have havg := avgSym_scaled_v_sq hx r₀
  have hex_b : ∃ b : SymSignVec n, entryV x b.1 r₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : avgSym (fun b : SymSignVec n => ((n : ℝ) * entryV x b.1 r₀) ^ 2) = 0 := by
      simp_rw [hall, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]
      exact avgSym_const 0
    linarith
  rcases hex_b with ⟨b, hbv⟩
  let d1 : ℝ := (n : ℝ) * ∑ r : ZMod n, if entryU x r = 0 then |entryV x b.1 r| else 0
  have hd1_pos : 0 < d1 := by
    refine mul_pos hn_pos ?_
    have hterm_pos : 0 < (if entryU x r₀ = 0 then |entryV x b.1 r₀| else 0) := by
      simp only [hu₀, ↓reduceIte]
      exact abs_pos.mpr hbv
    have hle : (if entryU x r₀ = 0 then |entryV x b.1 r₀| else 0) ≤
        ∑ r : ZMod n, if entryU x r = 0 then |entryV x b.1 r| else 0 :=
      Finset.single_le_sum (f := fun r => if entryU x r = 0 then |entryV x b.1 r| else 0)
        (fun r _ => by split_ifs <;> positivity) (Finset.mem_univ r₀)
    linarith
  have hd_within : HasDerivWithinAt (L1Norm x b.1) d1 (Set.Ici 0) 0 := by
    unfold L1Norm
    have hterm : ∀ r : ZMod n,
        HasDerivWithinAt (entryMod (entryU x r) (entryV x b.1 r))
          (if entryU x r = 0 then |entryV x b.1 r| else 0) (Set.Ici 0) 0 := by
      intro r
      by_cases hur : entryU x r = 0
      · simp only [hur, ↓reduceIte]
        exact hasDerivWithinAt_entryMod_zero_left (entryV x b.1 r)
      · simp only [hur, ↓reduceIte]
        exact (hasDerivAt_entryMod_zero hur).hasDerivWithinAt
    exact (HasDerivWithinAt.fun_sum fun r _ => hterm r).const_mul (n : ℝ)
  exact ⟨b, hd1_pos, hd_within, not_isLocalMax_of_right_deriv_pos hd_within hd1_pos⟩

end NonAdmissible

section OrderFiveException

/-- Unitary rotation `exp(i t (E_{01} + E_{10})) ∈ U(5)` acting on coordinates `{0, 1}`
    and fixing `{2, 3, 4}`. -/
noncomputable def swapUnit5 (t : ℝ) (i j : ZMod 5) : ℂ :=
  if i = 0 ∧ j = 0 then (Real.cos t : ℂ)
  else if i = 0 ∧ j = 1 then Complex.I * (Real.sin t : ℂ)
  else if i = 1 ∧ j = 0 then Complex.I * (Real.sin t : ℂ)
  else if i = 1 ∧ j = 1 then (Real.cos t : ℂ)
  else if i = j then 1 else 0

/-- The explicit unitary curve `t ↦ U_5 exp(i t (E_{01} + E_{10}))` on `U(5)`. -/
noncomputable def u5SwapCurve (x : ZMod 5 → ℤ) (t : ℝ) (i j : ZMod 5) : ℂ :=
  ∑ k : ZMod 5, circulantMat x i k * swapUnit5 t k j

/-- Exact entrywise `L_1`-norm along `u5SwapCurve` for `U_5 = ±((2/5) J_5 - I_5)`:
    `9 + 2 √((9/25) cos² t + (4/25) sin² t) + 2 √((4/25) cos² t + (9/25) sin² t)`. -/
noncomputable def L1NormU5_swap (t : ℝ) : ℝ :=
  9 + 2 * entryMod (3 / 5) (2 / 5) t + 2 * entryMod (2 / 5) (3 / 5) t

private lemma sum_zmod_five {M : Type*} [AddCommMonoid M] (f : ZMod 5 → M) :
    ∑ k : ZMod 5, f k = f 0 + f 1 + f 2 + f 3 + f 4 := Fin.sum_univ_five f

private lemma zmod5_cases (a : ZMod 5) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
  have hlt := a.val_lt
  have hv : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 := by omega
  rcases hv with h | h | h | h | h
  · left; exact (ZMod.val_eq_zero a).mp h
  · right; left; rw [← ZMod.natCast_zmod_val a, h]; rfl
  · right; right; left; rw [← ZMod.natCast_zmod_val a, h]; rfl
  · right; right; right; left; rw [← ZMod.natCast_zmod_val a, h]; rfl
  · right; right; right; right; rw [← ZMod.natCast_zmod_val a, h]; rfl

private lemma swapUnit5_zero (i j : ZMod 5) :
    swapUnit5 0 i j = if i = j then 1 else 0 := by
  have h01 : (0 : ZMod 5) ≠ 1 := by decide
  unfold swapUnit5
  simp only [Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_zero]
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;> by_cases hi1 : i = 1 <;> by_cases hj1 : j = 1 <;>
    simp_all [h01.symm]

lemma u5SwapCurve_zero (x : ZMod 5 → ℤ) :
    u5SwapCurve x 0 = circulantMat x := by
  ext i j
  unfold u5SwapCurve
  simp_rw [swapUnit5_zero]
  simp

private lemma isUnitaryMat_swapUnit5 (t : ℝ) : IsUnitaryMat (swapUnit5 t) := by
  have htrig : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  constructor
  · intro i j
    rw [sum_zmod_five]
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [swapUnit5, map_mul, Complex.conj_ofReal, Complex.conj_I, map_one, map_zero,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, ↓reduceIte,
        show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide,
        show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
        show (1 : ZMod 5) ≠ 0 by decide, show (1 : ZMod 5) ≠ 2 by decide,
        show (1 : ZMod 5) ≠ 3 by decide, show (1 : ZMod 5) ≠ 4 by decide,
        show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
        show (2 : ZMod 5) ≠ 3 by decide, show (2 : ZMod 5) ≠ 4 by decide,
        show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide,
        show (3 : ZMod 5) ≠ 2 by decide, show (3 : ZMod 5) ≠ 4 by decide,
        show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide,
        show (4 : ZMod 5) ≠ 2 by decide, show (4 : ZMod 5) ≠ 3 by decide,
        and_self, and_false, and_true] <;>
      first | (ring; done) | linear_combination htrig - (Real.sin t : ℂ) ^ 2 * Complex.I_sq
  · intro i j
    rw [sum_zmod_five]
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [swapUnit5, map_mul, Complex.conj_ofReal, Complex.conj_I, map_one, map_zero,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, ↓reduceIte,
        show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide,
        show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
        show (1 : ZMod 5) ≠ 0 by decide, show (1 : ZMod 5) ≠ 2 by decide,
        show (1 : ZMod 5) ≠ 3 by decide, show (1 : ZMod 5) ≠ 4 by decide,
        show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
        show (2 : ZMod 5) ≠ 3 by decide, show (2 : ZMod 5) ≠ 4 by decide,
        show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide,
        show (3 : ZMod 5) ≠ 2 by decide, show (3 : ZMod 5) ≠ 4 by decide,
        show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide,
        show (4 : ZMod 5) ≠ 2 by decide, show (4 : ZMod 5) ≠ 3 by decide,
        and_self, and_false, and_true] <;>
      first | (ring; done) | linear_combination htrig - (Real.sin t : ℂ) ^ 2 * Complex.I_sq

lemma isUnitaryMat_u5SwapCurve {x : ZMod 5 → ℤ} (hx : IsSymSignVec x) (t : ℝ) :
    IsUnitaryMat (u5SwapCurve x t) :=
  isUnitaryMat_mul (isUnitaryMat_circulantMat hx) (isUnitaryMat_swapUnit5 t)

private lemma norm_cos_add_I_sin (a b t : ℝ) :
    ‖((a : ℂ) * (Real.cos t : ℂ)) + ((b : ℂ) * (Complex.I * (Real.sin t : ℂ)))‖ =
      entryMod a b t := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  unfold entryMod
  congr 1
  have h1 : (((a : ℂ) * (Real.cos t : ℂ)) + ((b : ℂ) * (Complex.I * (Real.sin t : ℂ)))).re =
      a * Real.cos t := by
    rw [Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.I_mul_re, Complex.I_mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2 : (((a : ℂ) * (Real.cos t : ℂ)) + ((b : ℂ) * (Complex.I * (Real.sin t : ℂ)))).im =
      b * Real.sin t := by
    rw [Complex.add_im, Complex.mul_im, Complex.mul_im, Complex.I_mul_re, Complex.I_mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h1, h2]
  ring

private lemma entryMod_neg_left (a b t : ℝ) : entryMod (-a) b t = entryMod a b t := by
  unfold entryMod; simp

private lemma entryMod_neg_right (a b t : ℝ) : entryMod a (-b) t = entryMod a b t := by
  unfold entryMod; simp

private lemma entryMod_same (a t : ℝ) : entryMod a a t = |a| := by
  unfold entryMod
  have h : a ^ 2 * (Real.cos t) ^ 2 + a ^ 2 * (Real.sin t) ^ 2 = a ^ 2 := by
    calc a ^ 2 * (Real.cos t) ^ 2 + a ^ 2 * (Real.sin t) ^ 2
        = a ^ 2 * ((Real.cos t) ^ 2 + (Real.sin t) ^ 2) := by ring
      _ = a ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [h, Real.sqrt_sq_eq_abs]

private lemma five_exceptional_entryU {x : ZMod 5 → ℤ} (h5 : IsFiveExceptional x) :
    (∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ r : ZMod 5, entryU x r = s * (if r = 0 then -3 / 5 else 2 / 5)) := by
  rcases h5 with ⟨_, hpat | hpat⟩
  · refine ⟨1, Or.inl rfl, fun r => ?_⟩
    have hw : dftW x r = if r = 0 then -3 else 2 := by
      unfold dftW
      have hterm : ∀ k : ZMod 5,
          (x k : ℝ) * Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / ((5 : ℕ) : ℝ)) =
          (if k = 0 then (2 : ℝ) else 0) -
            Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / ((5 : ℕ) : ℝ)) := by
        intro k
        rw [hpat k]
        split_ifs with hk
        · subst hk; simp; ring
        · simp
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, sum_cos_two_pi_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      split_ifs <;> norm_num
    unfold entryU
    rw [hw]
    split_ifs <;> norm_num
  · refine ⟨-1, Or.inr rfl, fun r => ?_⟩
    have hw : dftW x r = if r = 0 then 3 else -2 := by
      unfold dftW
      have hterm : ∀ k : ZMod 5,
          (x k : ℝ) * Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / ((5 : ℕ) : ℝ)) =
          Real.cos (2 * Real.pi * (k.val : ℝ) * (r.val : ℝ) / ((5 : ℕ) : ℝ)) -
            (if k = 0 then (2 : ℝ) else 0) := by
        intro k
        rw [hpat k]
        split_ifs with hk
        · subst hk; simp; ring
        · simp
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, sum_cos_two_pi_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      split_ifs <;> norm_num
    unfold entryU
    rw [hw]
    split_ifs <;> norm_num

lemma u5SwapCurve_L1_eq {x : ZMod 5 → ℤ} (h5 : IsFiveExceptional x) (t : ℝ) :
    ∑ i : ZMod 5, ∑ j : ZMod 5, ‖u5SwapCurve x t i j‖ = L1NormU5_swap t := by
  rcases five_exceptional_entryU h5 with ⟨s, hs, hentry⟩
  have hu5_0 : ∀ i : ZMod 5,
      ‖u5SwapCurve x t i 0‖ = entryMod (entryU x (0 - i)) (entryU x (1 - i)) t := by
    intro i
    unfold u5SwapCurve circulantMat
    rw [sum_zmod_five]
    simp only [swapUnit5, ↓reduceIte,
      show (1 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 0 by decide,
      show (3 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 0 by decide,
      show (2 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 1 by decide,
      show (4 : ZMod 5) ≠ 1 by decide,
      and_self, false_and, mul_zero, add_zero]
    exact norm_cos_add_I_sin (entryU x (0 - i)) (entryU x (1 - i)) t
  have hu5_1 : ∀ i : ZMod 5,
      ‖u5SwapCurve x t i 1‖ = entryMod (entryU x (1 - i)) (entryU x (0 - i)) t := by
    intro i
    unfold u5SwapCurve circulantMat
    rw [sum_zmod_five]
    simp only [swapUnit5, ↓reduceIte,
      show (1 : ZMod 5) ≠ 0 by decide,
      show (2 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 0 by decide,
      show (4 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
      show (3 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 1 by decide,
      and_self, and_false, false_and, mul_zero, add_zero]
    rw [add_comm]
    exact norm_cos_add_I_sin (entryU x (1 - i)) (entryU x (0 - i)) t
  have hu5_2 : ∀ i : ZMod 5, ‖u5SwapCurve x t i 2‖ = |entryU x (2 - i)| := by
    intro i
    unfold u5SwapCurve circulantMat
    rw [sum_zmod_five]
    simp only [swapUnit5, ↓reduceIte,
      show (0 : ZMod 5) ≠ 2 by decide, show (1 : ZMod 5) ≠ 2 by decide,
      show (3 : ZMod 5) ≠ 2 by decide, show (4 : ZMod 5) ≠ 2 by decide,
      show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
      and_false, mul_zero, zero_add, add_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hu5_3 : ∀ i : ZMod 5, ‖u5SwapCurve x t i 3‖ = |entryU x (3 - i)| := by
    intro i
    unfold u5SwapCurve circulantMat
    rw [sum_zmod_five]
    simp only [swapUnit5, ↓reduceIte,
      show (0 : ZMod 5) ≠ 3 by decide, show (1 : ZMod 5) ≠ 3 by decide,
      show (2 : ZMod 5) ≠ 3 by decide, show (4 : ZMod 5) ≠ 3 by decide,
      show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide,
      and_false, mul_zero, zero_add, add_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hu5_4 : ∀ i : ZMod 5, ‖u5SwapCurve x t i 4‖ = |entryU x (4 - i)| := by
    intro i
    unfold u5SwapCurve circulantMat
    rw [sum_zmod_five]
    simp only [swapUnit5, ↓reduceIte,
      show (0 : ZMod 5) ≠ 4 by decide, show (1 : ZMod 5) ≠ 4 by decide,
      show (2 : ZMod 5) ≠ 4 by decide, show (3 : ZMod 5) ≠ 4 by decide,
      show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide,
      and_false, mul_zero, zero_add, add_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [Finset.sum_comm]
  rw [sum_zmod_five]
  simp_rw [hu5_0, hu5_1, hu5_2, hu5_3, hu5_4]
  simp_rw [sum_zmod_five, hentry]
  have hmod_s : ∀ a b : ℝ, entryMod (s * a) (s * b) t = entryMod a b t := by
    intro a b
    rcases hs with rfl | rfl
    · simp
    · simp [entryMod_neg_left, entryMod_neg_right]
  have habs_s : ∀ a : ℝ, |s * a| = |a| := by
    intro a
    rcases hs with rfl | rfl <;> simp
  simp only [sub_self, ↓reduceIte,
    show (0 : ZMod 5) - 1 ≠ 0 by decide, show (0 : ZMod 5) - 2 ≠ 0 by decide,
    show (0 : ZMod 5) - 3 ≠ 0 by decide, show (0 : ZMod 5) - 4 ≠ 0 by decide,
    show (1 : ZMod 5) - 0 ≠ 0 by decide, show (1 : ZMod 5) - 2 ≠ 0 by decide,
    show (1 : ZMod 5) - 3 ≠ 0 by decide, show (1 : ZMod 5) - 4 ≠ 0 by decide,
    show (2 : ZMod 5) - 0 ≠ 0 by decide, show (2 : ZMod 5) - 1 ≠ 0 by decide,
    show (2 : ZMod 5) - 3 ≠ 0 by decide, show (2 : ZMod 5) - 4 ≠ 0 by decide,
    show (3 : ZMod 5) - 0 ≠ 0 by decide, show (3 : ZMod 5) - 1 ≠ 0 by decide,
    show (3 : ZMod 5) - 2 ≠ 0 by decide, show (3 : ZMod 5) - 4 ≠ 0 by decide,
    show (4 : ZMod 5) - 0 ≠ 0 by decide, show (4 : ZMod 5) - 1 ≠ 0 by decide,
    show (4 : ZMod 5) - 2 ≠ 0 by decide, show (4 : ZMod 5) - 3 ≠ 0 by decide,
    hmod_s, habs_s, entryMod_same]
  have hm1 : entryMod (-3 / 5) (2 / 5) t = entryMod (3 / 5) (2 / 5) t := by
    rw [show (-3 / 5 : ℝ) = -(3 / 5) by ring, entryMod_neg_left]
  have hm2 : entryMod (2 / 5) (-3 / 5) t = entryMod (2 / 5) (3 / 5) t := by
    rw [show (-3 / 5 : ℝ) = -(3 / 5) by ring, entryMod_neg_right]
  rw [hm1, hm2]
  unfold L1NormU5_swap
  norm_num
  ring

private lemma hasDerivAt_L1NormU5_swap_eventually :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt L1NormU5_swap
        (2 * deriv (entryMod (3 / 5) (2 / 5)) t + 2 * deriv (entryMod (2 / 5) (3 / 5)) t) t := by
  have h1 := hasDerivAt_entryMod_eventually (u := 3 / 5) (v := 2 / 5) (by norm_num)
  have h2 := hasDerivAt_entryMod_eventually (u := 2 / 5) (v := 3 / 5) (by norm_num)
  filter_upwards [h1, h2] with t ht1 ht2
  have ha : HasDerivAt (entryMod (3 / 5) (2 / 5)) (deriv (entryMod (3 / 5) (2 / 5)) t) t := by
    rw [ht1.deriv]; exact ht1
  have hb : HasDerivAt (entryMod (2 / 5) (3 / 5)) (deriv (entryMod (2 / 5) (3 / 5)) t) t := by
    rw [ht2.deriv]; exact ht2
  have hcomb : HasDerivAt
      (fun s => (9 : ℝ) + 2 * entryMod (3 / 5) (2 / 5) s + 2 * entryMod (2 / 5) (3 / 5) s)
      (2 * deriv (entryMod (3 / 5) (2 / 5)) t + 2 * deriv (entryMod (2 / 5) (3 / 5)) t) t := by
    have h9a := (ha.const_mul (2 : ℝ)).const_add (9 : ℝ)
    exact h9a.add (hb.const_mul (2 : ℝ))
  exact hcomb

lemma deriv_L1NormU5_swap_zero : deriv L1NormU5_swap 0 = 0 := by
  have h0 := hasDerivAt_L1NormU5_swap_eventually.self_of_nhds
  rw [h0.deriv, deriv_entryMod_zero (by norm_num), deriv_entryMod_zero (by norm_num)]
  norm_num

lemma hasDerivAt_deriv_L1NormU5_swap_zero :
    HasDerivAt (deriv L1NormU5_swap) (1 / 3) 0 := by
  have hev : deriv L1NormU5_swap =ᶠ[𝓝 (0 : ℝ)]
      fun t => 2 * deriv (entryMod (3 / 5) (2 / 5)) t + 2 * deriv (entryMod (2 / 5) (3 / 5)) t := by
    filter_upwards [hasDerivAt_L1NormU5_swap_eventually] with t ht
    exact ht.deriv
  have h1 := (hasDerivAt_deriv_entryMod_zero (u := 3 / 5) (v := 2 / 5) (by norm_num)).const_mul (2 : ℝ)
  have h2 := (hasDerivAt_deriv_entryMod_zero (u := 2 / 5) (v := 3 / 5) (by norm_num)).const_mul (2 : ℝ)
  have hsum : HasDerivAt
      (fun t => 2 * deriv (entryMod (3 / 5) (2 / 5)) t + 2 * deriv (entryMod (2 / 5) (3 / 5)) t)
      (2 * (((2 / 5 : ℝ) ^ 2 - (3 / 5 : ℝ) ^ 2) / |(3 / 5 : ℝ)|) +
       2 * (((3 / 5 : ℝ) ^ 2 - (2 / 5 : ℝ) ^ 2) / |(2 / 5 : ℝ)|)) 0 :=
    h1.add h2
  have hval :
      2 * (((2 / 5 : ℝ) ^ 2 - (3 / 5 : ℝ) ^ 2) / |(3 / 5 : ℝ)|) +
      2 * (((3 / 5 : ℝ) ^ 2 - (2 / 5 : ℝ) ^ 2) / |(2 / 5 : ℝ)|) = 1 / 3 := by
    norm_num
  rw [hval] at hsum
  exact hsum.congr_of_eventuallyEq hev

lemma second_deriv_L1NormU5_swap_zero : deriv (deriv L1NormU5_swap) 0 = 1 / 3 :=
  hasDerivAt_deriv_L1NormU5_swap_zero.deriv

lemma continuous_swapUnit5_entry (i j : ZMod 5) :
    Continuous (fun t : ℝ => swapUnit5 t i j) := by
  unfold swapUnit5
  split_ifs
  · exact Complex.continuous_ofReal.comp Real.continuous_cos
  · exact continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)
  · exact continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)
  · exact Complex.continuous_ofReal.comp Real.continuous_cos
  · exact continuous_const
  · exact continuous_const

lemma continuous_u5SwapCurve_entry (x : ZMod 5 → ℤ) (i j : ZMod 5) :
    Continuous (fun t : ℝ => u5SwapCurve x t i j) := by
  unfold u5SwapCurve
  simp_rw [sum_zmod_five]
  exact ((((continuous_const.mul (continuous_swapUnit5_entry 0 j)).add
    (continuous_const.mul (continuous_swapUnit5_entry 1 j))).add
    (continuous_const.mul (continuous_swapUnit5_entry 2 j))).add
    (continuous_const.mul (continuous_swapUnit5_entry 3 j))).add
    (continuous_const.mul (continuous_swapUnit5_entry 4 j))

lemma continuous_u5SwapCurve (x : ZMod 5 → ℤ) : Continuous (u5SwapCurve x) :=
  continuous_pi fun i => continuous_pi fun j => continuous_u5SwapCurve_entry x i j

/-- Order-5 Exceptional Non-Maximality on `U(5)`:
    For `U_5 = ±((2/5) J_5 - I_5)`, along the continuous unitary curve
    `t ↦ U_5 exp(i t (E_{01} + E_{10})) ∈ U(5)`, we have `L_1'(0) = 0`, `L_1''(0) = 1/3 > 0`,
    and `¬ IsLocalMax`. -/
theorem five_exceptional_not_local_max_U5 {x : ZMod 5 → ℤ} (h5 : IsFiveExceptional x) :
    Continuous (u5SwapCurve x) ∧
    (∀ i j : ZMod 5, Continuous (fun t : ℝ => u5SwapCurve x t i j)) ∧
    (∀ t : ℝ, IsUnitaryMat (u5SwapCurve x t)) ∧
    u5SwapCurve x 0 = circulantMat x ∧
    (∀ t : ℝ, ∑ i : ZMod 5, ∑ j : ZMod 5, ‖u5SwapCurve x t i j‖ = L1NormU5_swap t) ∧
    deriv L1NormU5_swap 0 = 0 ∧
    deriv (deriv L1NormU5_swap) 0 = 1 / 3 ∧
    ¬ IsLocalMax L1NormU5_swap 0 := by
  have hsym : IsSymSignVec x := (five_exceptional_dft_and_avgPhi h5).1.1
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt L1NormU5_swap (deriv L1NormU5_swap t) t := by
    filter_upwards [hasDerivAt_L1NormU5_swap_eventually] with t ht
    rw [ht.deriv]
    exact ht
  refine ⟨continuous_u5SwapCurve x, fun i j => continuous_u5SwapCurve_entry x i j,
    fun t => isUnitaryMat_u5SwapCurve hsym t, u5SwapCurve_zero x,
    fun t => u5SwapCurve_L1_eq h5 t, deriv_L1NormU5_swap_zero, second_deriv_L1NormU5_swap_zero,
    not_isLocalMax_of_second_deriv_pos hdiff deriv_L1NormU5_swap_zero
      hasDerivAt_deriv_L1NormU5_swap_zero (by norm_num)⟩

end OrderFiveException

section UnconditionalResolution

/-- Unconditional Complete Resolution of Banica–Nechita (2018, Conjecture 7.8) on `𝒞_n^{sym}`:
    For EVERY `n ≥ 1` (`[NeZero n]`) and EVERY symmetric sign vector `x` (with NO admissibility
    assumption and NO `n = 5` exception), if `U(x)` is not a flat real symmetric circulant
    Hadamard matrix, then there exists a continuous unitary curve `t ↦ M(t) ∈ U(n)` with
    `M(0) = U(x)` along which `0` is NOT a local maximizer of the entrywise `ℓ¹`-norm. -/
theorem banica_nechita_circulant_complete {n : ℕ} [NeZero n]
    {x : ZMod n → ℤ} (hx : IsSymSignVec x) (hnotflat : ¬ IsFlatHadamard x) :
    ∃ M : ℝ → ZMod n → ZMod n → ℂ,
      Continuous M ∧
      (∀ i j : ZMod n, Continuous (fun t : ℝ => M t i j)) ∧
      (∀ t : ℝ, IsUnitaryMat (M t)) ∧
      M 0 = circulantMat x ∧
      ¬ IsLocalMax (fun t => ∑ i : ZMod n, ∑ j : ZMod n, ‖M t i j‖) 0 := by
  by_cases hn1 : n = 1
  · -- For n = 1, every symmetric sign vector is already flat Hadamard
    subst hn1
    exfalso
    apply hnotflat
    rw [isFlatHadamard_iff_dftW_sq]
    intro r
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    have hw : dftW x 0 = (x 0 : ℝ) := by
      unfold dftW
      have : ∑ k : ZMod 1, (x k : ℝ) *
          Real.cos (2 * Real.pi * (k.val : ℝ) * ((0 : ZMod 1).val : ℝ) / ((1 : ℕ) : ℝ)) =
          (x 0 : ℝ) * Real.cos (2 * Real.pi * ((0 : ZMod 1).val : ℝ) * ((0 : ZMod 1).val : ℝ) / ((1 : ℕ) : ℝ)) :=
        Fin.sum_univ_one _
      simpa using this
    rw [hw]
    rcases hx.1 0 with h | h <;> simp [h]
  · have hn2 : 2 ≤ n := by
      have := NeZero.pos n
      omega
    by_cases hadm : IsAdmissible x
    · -- Admissible case
      by_cases hn4 : n = 4
      · subst hn4
        exact absurd (small_order_four hadm).2 hnotflat
      · by_cases hn5 : n = 5
        · subst hn5
          by_cases h5exc : IsFiveExceptional x
          · -- Unique n = 5 exceptional pattern U_5 = ±((2/5) J_5 - I_5): escape via U(5) swap curve
            have ⟨hcont, hcent, hu, h0, hL1, _, _, hnotmax⟩ := five_exceptional_not_local_max_U5 h5exc
            refine ⟨u5SwapCurve x, hcont, hcent, hu, h0, ?_⟩
            have hfun : (fun t => ∑ i : ZMod 5, ∑ j : ZMod 5, ‖u5SwapCurve x t i j‖) = L1NormU5_swap :=
              funext hL1
            rw [hfun]
            exact hnotmax
          · -- Non-exceptional admissible n = 5: Proposition 5 already yields avgPhi x < 0
            have hodd5 : Odd (5 : ℕ) := ⟨2, by omega⟩
            have ⟨hle, heq⟩ := odd_orders_ge_five hodd5 (le_refl 5) hadm
            have hlt : avgPhi x < 0 := lt_of_le_of_ne hle (fun h0 => h5exc (heq.mp h0))
            rcases exists_dir_of_avgPhi_neg hadm hlt with ⟨b, _, _, hnotmax⟩
            refine ⟨circulantCurve x b.1, continuous_circulantCurve x b.1,
              fun i j => continuous_circulantCurve_entry x b.1 i j,
              fun t => isUnitaryMat_circulantCurve hx b.2 t,
              circulantCurve_zero x b.1, ?_⟩
            have hfun : (fun t => ∑ i : ZMod 5, ∑ j : ZMod 5, ‖circulantCurve x b.1 t i j‖) =
                L1Norm x b.1 := funext fun t => L1Norm_eq_matrix_sum x b.1 t
            rw [hfun]
            exact hnotmax
        · -- All remaining admissible orders n ≠ 1, 4, 5: Corollary 2
          rcases non_maximality_Un hn1 hn4 hn5 hadm hnotflat with ⟨b, _, _, hnotmax⟩
          refine ⟨circulantCurve x b.1, continuous_circulantCurve x b.1,
            fun i j => continuous_circulantCurve_entry x b.1 i j,
            fun t => isUnitaryMat_circulantCurve hx b.2 t,
            circulantCurve_zero x b.1, ?_⟩
          have hfun : (fun t => ∑ i : ZMod n, ∑ j : ZMod n, ‖circulantCurve x b.1 t i j‖) =
              L1Norm x b.1 := funext fun t => L1Norm_eq_matrix_sum x b.1 t
          rw [hfun]
          exact hnotmax
    · -- Non-admissible case: strictly positive right derivative along some B ∈ 𝒞_n^{sym}
      rcases non_admissible_not_local_max hn2 hx hadm with ⟨b, _, _, hnotmax⟩
      refine ⟨circulantCurve x b.1, continuous_circulantCurve x b.1,
        fun i j => continuous_circulantCurve_entry x b.1 i j,
        fun t => isUnitaryMat_circulantCurve hx b.2 t,
        circulantCurve_zero x b.1, ?_⟩
      have hfun : (fun t => ∑ i : ZMod n, ∑ j : ZMod n, ‖circulantCurve x b.1 t i j‖) =
          L1Norm x b.1 := funext fun t => L1Norm_eq_matrix_sum x b.1 t
      rw [hfun]
      exact hnotmax

/-- Genuine `U(n)`-topology non-maximality: for every `n ≥ 1`, every non-flat `U(x) ∈ 𝒞_n^{sym}`,
    and every `ε > 0`, there exists a unitary matrix `W ∈ U(n)` within entrywise distance `< ε`
    of `U(x)` with strictly larger entrywise `ℓ¹`-norm. -/
theorem banica_nechita_circulant_not_local_max_Un {n : ℕ} [NeZero n]
    {x : ZMod n → ℤ} (hx : IsSymSignVec x) (hnotflat : ¬ IsFlatHadamard x) :
    ∀ ε : ℝ, 0 < ε →
      ∃ W : ZMod n → ZMod n → ℂ,
        IsUnitaryMat W ∧
        (∀ i j : ZMod n, ‖W i j - circulantMat x i j‖ < ε) ∧
        (∑ i : ZMod n, ∑ j : ZMod n, ‖circulantMat x i j‖) <
          (∑ i : ZMod n, ∑ j : ZMod n, ‖W i j‖) := by
  intro ε hε
  rcases banica_nechita_circulant_complete hx hnotflat with ⟨M, _, hcent, hunit, hM0, hnotmax⟩
  have hball : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : ZMod n, ‖M t i j - circulantMat x i j‖ < ε := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have hcont_norm : ContinuousAt (fun t : ℝ => ‖M t i j - circulantMat x i j‖) 0 :=
      ((hcent i j).continuousAt.sub continuousAt_const).norm
    have hval0 : ‖M 0 i j - circulantMat x i j‖ < ε := by
      rw [hM0, sub_self, norm_zero]
      exact hε
    exact hcont_norm.eventually (gt_mem_nhds hval0)
  by_contra hnone
  push Not at hnone
  apply hnotmax
  show ∀ᶠ t in 𝓝 (0 : ℝ),
    (∑ i : ZMod n, ∑ j : ZMod n, ‖M t i j‖) ≤ (∑ i : ZMod n, ∑ j : ZMod n, ‖M 0 i j‖)
  filter_upwards [hball] with t ht
  rw [hM0]
  exact hnone (M t) (hunit t) ht

end UnconditionalResolution

section MatrixLevelMainTheorems

/-- Matrix-level Theorem 1: directly quantified over concrete real symmetric orthogonal circulant
    matrices `U : Matrix (ZMod n) (ZMod n) ℝ` with no zero entries, using Banica–Nechita's
    unnormalized second variation `Φ_BN(U, B) = -(d²/dt²)|_{t = 0} ‖U exp(i t B)‖₁`. -/
theorem banica_nechita_matrix_second_variation_main {n : ℕ} [NeZero n]
    (U : Matrix (ZMod n) (ZMod n) ℝ)
    (hU : IsRealSymOrthCirculant U)
    (hzero_free : ∀ i j : ZMod n, U i j ≠ 0) :
    avgRealSymOrthCirculant (fun B : RealSymOrthCirculant n => phiBN U B.1) ≤ 0 ∧
    ((Odd n ∧ 7 ≤ n) ∨ n % 4 = 2 ∨ n = 3 ∨ n = 6 →
      avgRealSymOrthCirculant (fun B : RealSymOrthCirculant n => phiBN U B.1) < 0) ∧
    (avgRealSymOrthCirculant (fun B : RealSymOrthCirculant n => phiBN U B.1) = 0 ↔
      n = 1 ∨ (4 ∣ n ∧ IsFlatMatrix U) ∨ IsFiveExceptionalMatrix U) := by
  rcases exists_symSignVec_of_isRealSymOrthCirculant hU with ⟨x, rfl⟩
  have hadm : IsAdmissible x.1 := (isAdmissible_iff_realCirculantMat_ne_zero x.2).mpr hzero_free
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  rw [avgRealSymOrthCirculant_phiBN_eq x.2]
  have ⟨hle, hstrict, heq⟩ := circulant_second_variation_main hadm
  refine ⟨mul_nonpos_of_nonneg_of_nonpos hn_pos.le hle, ?_, ?_⟩
  · rintro (hodd7 | hmod2 | h3 | h6)
    · exact mul_neg_of_pos_of_neg hn_pos (hstrict (Or.inl hodd7))
    · exact mul_neg_of_pos_of_neg hn_pos (hstrict (Or.inr hmod2))
    · subst h3
      have hval := small_order_three hadm
      rw [hval]; norm_num
    · subst h6
      have hval := small_order_six hadm
      rw [hval]; norm_num
  · rw [mul_eq_zero, or_iff_right hn_pos.ne', heq,
        isFlatMatrix_realCirculantMat_iff x.1,
        isFiveExceptionalMatrix_realCirculantMat_iff x.2]

/-- Matrix-level Unconditional Non-Maximality on `U(n)`: directly quantified over EVERY
    `U : Matrix (ZMod n) (ZMod n) ℝ` in `𝒞_n^{sym}` (NO zero-free / admissibility assumption,
    NO `n = 5` exception). If `U` is not a flat Hadamard matrix, then every entrywise
    `ε`-neighborhood of `U` in `U(n)` contains a unitary matrix `W` with strictly larger
    entrywise `ℓ¹`-norm. -/
theorem banica_nechita_matrix_not_local_max_Un {n : ℕ} [NeZero n]
    (U : Matrix (ZMod n) (ZMod n) ℝ)
    (hU : IsRealSymOrthCirculant U) (hnotflat : ¬ IsFlatMatrix U) :
    ∀ ε : ℝ, 0 < ε →
      ∃ W : Matrix (ZMod n) (ZMod n) ℂ,
        W * W.conjTranspose = 1 ∧
        W.conjTranspose * W = 1 ∧
        (∀ i j : ZMod n, ‖W i j - (U i j : ℂ)‖ < ε) ∧
        matrixL1Norm (U.map Complex.ofReal) < matrixL1Norm W := by
  intro ε hε
  rcases exists_symSignVec_of_isRealSymOrthCirculant hU with ⟨x, rfl⟩
  have hnf : ¬ IsFlatHadamard x.1 := by
    rwa [← isFlatMatrix_realCirculantMat_iff x.1]
  rcases banica_nechita_circulant_not_local_max_Un x.2 hnf ε hε with ⟨W, hWunit, hWclose, hWL1⟩
  refine ⟨Matrix.of W, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      RCLike.star_def]
    exact hWunit.1 i j
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      RCLike.star_def]
    exact hWunit.2 i j
  · intro i j
    simpa [realCirculantMat, circulantMat] using hWclose i j
  · simpa [matrixL1Norm, realCirculantMat, circulantMat] using hWL1

end MatrixLevelMainTheorems

end CirculantInequality
