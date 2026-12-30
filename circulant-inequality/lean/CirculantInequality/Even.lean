import CirculantInequality.Autocorrelation

/-!
# Even Orders via Decoupled Quadratic Surrogates

This file formalizes Section 5 (Lemmas 6–7 and Propositions 8–9) of the paper:
- **Lemma 6**: Exact surrogate identity, monotonicity of `P_c` and `h_c` in `c`,
  strict monotonicity of `P_c` on `[1, ∞)`, and strict antitonicity of `P_c(a)/(a^2 - 1)^2`
  on `(0, ∞)`.
- **Lemma 7**: Elementary pointwise upper bounds on `h_{3/4}` and `h_{4/5}` via completing
  the square and explicit derivative monotonicity on `[3/2, ∞)`.
- **Proposition 8 (`even_div_four_ge_eight`)**: For every `n ≥ 8` with `4 ∣ n` and every
  admissible `x`, `Gfunc x ≤ 0` (hence `avgPhi x ≤ 0`), with equality iff `IsFlatHadamard x`.
- **Proposition 9 (`even_mod_four_eq_two_ge_ten`)**: For every `n ≥ 10` with `n % 4 = 2`
  and every admissible `x`, strict inequality `Gfunc x < 0` (hence `avgPhi x < 0`), proved
  via the four-term AM–GM bound on `M'(a)`.
-/

namespace CirculantInequality

open scoped BigOperators
open Filter Topology

section Lemma6

/-- Nonnegative penalty function `P_c(a) = (a - 1)^2 ((1 + c) a + 2 c) / (2 a)` from Eq. (10). -/
noncomputable def P_c (c a : ℝ) : ℝ :=
  (a - 1) ^ 2 * ((1 + c) * a + 2 * c) / (2 * a)

/-- Special-coordinate gain function `h_c(a) = 1 - 1/a - P_c(a)` from Eq. (10). -/
noncomputable def h_c (c a : ℝ) : ℝ :=
  1 - 1 / a - P_c c a

/-- Ratio `P_c(a) / (a^2 - 1)^2 = ((1 + c) a + 2 c) / (2 a (a + 1)^2)`. -/
noncomputable def ratio_c (c a : ℝ) : ℝ :=
  ((1 + c) * a + 2 * c) / (2 * a * (a + 1) ^ 2)

lemma P_c_nonneg {c a : ℝ} (hc : 0 < c) (ha : 0 < a) : 0 ≤ P_c c a := by
  unfold P_c
  positivity

lemma P_c_eq_zero_iff {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    P_c c a = 0 ↔ a = 1 := by
  unfold P_c
  have h1 : 0 < (1 + c) * a + 2 * c := by nlinarith
  have h2 : 0 < 2 * a := by linarith
  rw [div_eq_zero_iff]
  simp [h2.ne', h1.ne', sub_eq_zero]

lemma P_c_eq_sq_mul_ratio {c a : ℝ} (ha : 0 < a) :
    P_c c a = (a ^ 2 - 1) ^ 2 * ratio_c c a := by
  unfold P_c ratio_c
  have ha1 : a + 1 ≠ 0 := by linarith
  field_simp [ha.ne', ha1]
  ring

/-- Lemma 6: exact algebraic surrogate identity. -/
theorem surrogate_identity {c a : ℝ} (ha : a ≠ 0) :
    a - c / a - (1 - c) - (1 + c) / 2 * (a ^ 2 - 1) = -P_c c a := by
  unfold P_c
  field_simp [ha]
  ring

/-- Lemma 6: exact decomposition of `G` for every even `n ≥ 4`. -/
theorem G_split_even {n : ℕ} [NeZero n] (heven : Even n) {x : ZMod n → ℤ}
    (hx : IsAdmissible x) :
    let c : ℝ := 1 - 2 / (n : ℝ)
    Gfunc x =
      h_c c (aval x 0) + h_c c (aval x (halfMod n)) -
        ∑ r ∈ (Finset.univ.erase (0 : ZMod n)).erase (halfMod n), P_c c (aval x r) := by
  intro c
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hsc : (specialCard n : ℝ) = 2 := by exact_mod_cast specialCard_even heven
  have hspec : specialSet n = {0, halfMod n} := specialSet_even heven
  have hne_half : halfMod n ≠ 0 := halfMod_ne_zero heven
  -- Sum identity: ∑_r (a_r - c/a_r) = 2 - ∑_r P_c(a_r)
  have hsum_P : ∑ r : ZMod n, (aval x r - c / aval x r) = 2 - ∑ r : ZMod n, P_c c (aval x r) := by
    have hterm : ∀ r : ZMod n,
        aval x r - c / aval x r =
          (1 - c) + (1 + c) / 2 * ((aval x r) ^ 2 - 1) - P_c c (aval x r) := by
      intro r
      have hid := surrogate_identity (c := c) (aval_pos hx r).ne'
      linarith
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hconst : ∑ _r : ZMod n, (1 - c) = 2 := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      dsimp only [c]
      field_simp [hn_pos.ne']
      ring
    have hzero : ∑ r : ZMod n, (1 + c) / 2 * ((aval x r) ^ 2 - 1) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_aval_sq_eq_n hx.1]
      simp [ZMod.card]
    rw [hconst, hzero, add_zero]
  -- Split ∑_r P_c(a_r) into r ∈ {0, halfMod n} and r ∉ {0, halfMod n}
  have hsplit_P : ∑ r : ZMod n, P_c c (aval x r) =
      P_c c (aval x 0) + P_c c (aval x (halfMod n)) +
        ∑ r ∈ (Finset.univ.erase (0 : ZMod n)).erase (halfMod n), P_c c (aval x r) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))]
    have hmem : halfMod n ∈ Finset.univ.erase (0 : ZMod n) :=
      Finset.mem_erase.mpr ⟨hne_half, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    ring
  unfold Gfunc
  simp only [hsc, hspec]
  rw [Finset.sum_pair hne_half.symm]
  change (∑ r : ZMod n, (aval x r - c / aval x r)) -
      (1 / aval x 0 + 1 / aval x (halfMod n)) = _
  rw [hsum_P, hsplit_P]
  unfold h_c
  ring

/-- Lemma 6(i): `P_c(a)` is increasing in `c` and `h_c(a)` is decreasing in `c`. -/
lemma P_c_mono_c {c₁ c₂ a : ℝ} (ha : 0 < a) (hc : c₁ ≤ c₂) :
    P_c c₁ a ≤ P_c c₂ a := by
  have hdiff : P_c c₂ a - P_c c₁ a = (c₂ - c₁) * (a - 1) ^ 2 * (a + 2) / (2 * a) := by
    unfold P_c
    field_simp [ha.ne']
    ring
  have hnn : 0 ≤ (c₂ - c₁) * (a - 1) ^ 2 * (a + 2) / (2 * a) := by
    have h1 : 0 ≤ c₂ - c₁ := by linarith
    have h2 : 0 < a + 2 := by linarith
    positivity
  linarith

lemma h_c_anti_c {c₁ c₂ a : ℝ} (ha : 0 < a) (hc : c₁ ≤ c₂) :
    h_c c₂ a ≤ h_c c₁ a := by
  unfold h_c
  linarith [P_c_mono_c ha hc]

/-- Lemma 6(ii): `P_c(a)` is strictly increasing on `[1, ∞)`. -/
lemma P_c_strictMonoOn_a {c : ℝ} (hc : 0 < c) : StrictMonoOn (P_c c) (Set.Ici 1) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have ha₁' : 1 ≤ a₁ := ha₁
  have ha₂' : 1 ≤ a₂ := ha₂
  have ha₁_pos : 0 < a₁ := by linarith
  have ha₂_pos : 0 < a₂ := by linarith
  have hdiff :
      P_c c a₂ - P_c c a₁ =
        (a₂ - a₁) * ((1 + c) * a₁ * a₂ * (a₁ + a₂ - 2) + 2 * c * (a₁ * a₂ - 1)) /
          (2 * a₁ * a₂) := by
    unfold P_c
    field_simp [ha₁_pos.ne', ha₂_pos.ne']
    ring
  have hpos1 : 0 < a₂ - a₁ := by linarith
  have hpos2 : 0 < a₁ + a₂ - 2 := by linarith
  have hpos3 : 0 < a₁ * a₂ - 1 := by nlinarith
  have hpos_num : 0 < (a₂ - a₁) * ((1 + c) * a₁ * a₂ * (a₁ + a₂ - 2) + 2 * c * (a₁ * a₂ - 1)) := by
    have hA : 0 < (1 + c) * a₁ * a₂ * (a₁ + a₂ - 2) := by positivity
    have hB : 0 < 2 * c * (a₁ * a₂ - 1) := by positivity
    exact mul_pos hpos1 (add_pos hA hB)
  have hpos : 0 < P_c c a₂ - P_c c a₁ := by
    rw [hdiff]
    exact div_pos hpos_num (by positivity)
  linarith

/-- Lemma 6(iii): `ratio_c(a) = P_c(a) / (a^2 - 1)^2` is strictly decreasing on `(0, ∞)`. -/
lemma ratio_c_strictAntiOn {c : ℝ} (hc : 0 < c) : StrictAntiOn (ratio_c c) (Set.Ioi 0) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have ha₁' : 0 < a₁ := ha₁
  have ha₂' : 0 < a₂ := ha₂
  have hrew : ∀ a : ℝ, 0 < a →
      ratio_c c a = (1 + c) / (2 * (a + 1) ^ 2) + c / (a * (a + 1) ^ 2) := by
    intro a ha
    unfold ratio_c
    have ha1 : a + 1 ≠ 0 := by linarith
    field_simp [ha.ne', ha1]
  rw [hrew a₁ ha₁', hrew a₂ ha₂']
  have hsq : (a₁ + 1) ^ 2 < (a₂ + 1) ^ 2 := by nlinarith
  have hterm1 : (1 + c) / (2 * (a₂ + 1) ^ 2) < (1 + c) / (2 * (a₁ + 1) ^ 2) :=
    div_lt_div_of_pos_left (by linarith) (by positivity) (by linarith)
  have hprod : a₁ * (a₁ + 1) ^ 2 < a₂ * (a₂ + 1) ^ 2 := by nlinarith
  have hterm2 : c / (a₂ * (a₂ + 1) ^ 2) < c / (a₁ * (a₁ + 1) ^ 2) :=
    div_lt_div_of_pos_left hc (by positivity) hprod
  linarith

end Lemma6

section Lemma7

lemma h_c_expanded {c a : ℝ} (ha : a ≠ 0) :
    h_c c a = -((1 + c) / 2) * a ^ 2 + a + (3 * c + 1) / 2 - (1 + c) / a := by
  unfold h_c P_c
  field_simp [ha]
  ring

/-- Derivative formula for `h_c(a)`: `h_c'(a) = -((1 + c) a^3 - a^2 - (1 + c)) / a^2`. -/
lemma hasDerivAt_h_c {c a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (h_c c) (-((1 + c) * a ^ 3 - a ^ 2 - (1 + c)) / a ^ 2) a := by
  have hev : h_c c =ᶠ[𝓝 a] fun x => -((1 + c) / 2) * x ^ 2 + x + (3 * c + 1) / 2 - (1 + c) / x := by
    filter_upwards [isOpen_ne.mem_nhds ha] with x hx
    exact h_c_expanded hx
  have h1 : HasDerivAt (fun x : ℝ => -((1 + c) / 2) * x ^ 2) (-((1 + c) / 2) * (2 * a ^ (2 - 1))) a :=
    ((hasDerivAt_pow 2 a)).const_mul (-((1 + c) / 2))
  have h2 : HasDerivAt (fun x : ℝ => -((1 + c) / 2) * x ^ 2 + x)
      (-((1 + c) / 2) * (2 * a ^ (2 - 1)) + 1) a :=
    h1.add (hasDerivAt_id a)
  have h3 : HasDerivAt (fun x : ℝ => -((1 + c) / 2) * x ^ 2 + x + (3 * c + 1) / 2)
      (-((1 + c) / 2) * (2 * a ^ (2 - 1)) + 1) a :=
    h2.add_const ((3 * c + 1) / 2)
  have h4 : HasDerivAt (fun x : ℝ => (1 + c) / x) (-(1 + c) / a ^ 2) a := by
    have hinv := (hasDerivAt_inv ha).const_mul (1 + c)
    convert hinv using 1
    · funext x; rw [div_eq_mul_inv]
    · ring
  have h5 := h3.sub h4
  have h5' : HasDerivAt
      (fun x : ℝ => -((1 + c) / 2) * x ^ 2 + x + (3 * c + 1) / 2 - (1 + c) / x)
      (-((1 + c) * a ^ 3 - a ^ 2 - (1 + c)) / a ^ 2) a := by
    convert h5 using 1
    field_simp [ha]
    ring
  exact h5'.congr_of_eventuallyEq hev

/-- Lemma 7(1): `h_{4/5}(a) ≤ h_{3/4}(a) < 11/100` for all `a > 0`. -/
theorem h_four_fifths_le_three_quarters {a : ℝ} (ha : 0 < a) :
    h_c (4 / 5) a ≤ h_c (3 / 4) a :=
  h_c_anti_c ha (by norm_num)

theorem h_three_quarters_lt {a : ℝ} (ha : 0 < a) :
    h_c (3 / 4) a < 11 / 100 := by
  by_cases ha1 : a ≤ 1
  · have h1 : 1 - 1 / a ≤ 0 := by
      have : 1 ≤ 1 / a := (one_le_div ha).mpr ha1
      linarith
    have hP : 0 ≤ P_c (3 / 4) a := P_c_nonneg (by norm_num) ha
    unfold h_c
    linarith
  · push Not at ha1
    set t : ℝ := a - 1 with ht_def
    have ht : 0 < t := by linarith
    have ha_eq : a = 1 + t := by linarith
    have hnum :
        200 * a * (11 / 100 - h_c (3 / 4) a) =
          7 * t * (5 * t - 1) ^ 2 + (395 * t ^ 2 - 185 * t + 22) := by
      unfold h_c P_c
      rw [ha_eq]
      field_simp [show (1 + t : ℝ) ≠ 0 by linarith]
      ring
    have hquad : 0 < 395 * t ^ 2 - 185 * t + 22 := by
      have hsq : 395 * t ^ 2 - 185 * t + 22 =
          (790 * t - 185) ^ 2 / 1580 + 535 / 1580 := by ring
      rw [hsq]
      positivity
    have hpos : 0 < 200 * a * (11 / 100 - h_c (3 / 4) a) := by
      rw [hnum]
      have hterm1 : 0 ≤ 7 * t * (5 * t - 1) ^ 2 := by positivity
      linarith
    have h200a : 0 < 200 * a := by linarith
    have hdiff : 0 < 11 / 100 - h_c (3 / 4) a := by nlinarith
    linarith

/-- Lemma 7(2)–(3) monotonicity: both `h_{3/4}` and `h_{4/5}` are strictly decreasing on `[3/2, ∞)`. -/
theorem h_three_quarters_strictAntiOn :
    StrictAntiOn (h_c (3 / 4)) (Set.Ici (3 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (3 / 2)) ?_ ?_
  · intro a ha
    have ha0 : a ≠ 0 := by
      have : (3 / 2 : ℝ) ≤ a := ha
      linarith
    exact (hasDerivAt_h_c (c := 3 / 4) ha0).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ici] at ha
    have ha_gt : (3 / 2 : ℝ) < a := ha
    have ha0 : a ≠ 0 := by linarith
    rw [(hasDerivAt_h_c (c := 3 / 4) ha0).deriv]
    have hnum : 0 < (1 + 3 / 4 : ℝ) * a ^ 3 - a ^ 2 - (1 + 3 / 4) := by
      have h1 : (9 / 4 : ℝ) < a ^ 2 := by nlinarith
      have h2 : (13 / 2 : ℝ) < 7 * a - 4 := by linarith
      have h3 : 7 * a ^ 3 - 4 * a ^ 2 - 7 = a ^ 2 * (7 * a - 4) - 7 := by ring
      have h4 : 0 < 7 * a ^ 3 - 4 * a ^ 2 - 7 := by nlinarith
      linarith
    have hden : 0 < a ^ 2 := sq_pos_of_ne_zero ha0
    exact div_neg_of_neg_of_pos (by linarith) hden

theorem h_four_fifths_strictAntiOn :
    StrictAntiOn (h_c (4 / 5)) (Set.Ici (3 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (3 / 2)) ?_ ?_
  · intro a ha
    have ha0 : a ≠ 0 := by
      have : (3 / 2 : ℝ) ≤ a := ha
      linarith
    exact (hasDerivAt_h_c (c := 4 / 5) ha0).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ici] at ha
    have ha_gt : (3 / 2 : ℝ) < a := ha
    have ha0 : a ≠ 0 := by linarith
    rw [(hasDerivAt_h_c (c := 4 / 5) ha0).deriv]
    have hnum : 0 < (1 + 4 / 5 : ℝ) * a ^ 3 - a ^ 2 - (1 + 4 / 5) := by
      have h1 : (9 / 4 : ℝ) < a ^ 2 := by nlinarith
      have h2 : (17 / 2 : ℝ) < 9 * a - 5 := by linarith
      have h3 : 9 * a ^ 3 - 5 * a ^ 2 - 9 = a ^ 2 * (9 * a - 5) - 9 := by ring
      have h4 : 0 < 9 * a ^ 3 - 5 * a ^ 2 - 9 := by nlinarith
      linarith
    have hden : 0 < a ^ 2 := sq_pos_of_ne_zero ha0
    exact div_neg_of_neg_of_pos (by linarith) hden

/-- Lemma 7(2): `h_{3/4}(a) ≤ h_{3/4}(13/8) = -915/6656 < -11/100` for all `a ≥ 13/8`. -/
lemma h_three_quarters_eval : h_c (3 / 4) (13 / 8) = -915 / 6656 := by
  unfold h_c P_c
  norm_num

theorem h_three_quarters_le_of_ge {a : ℝ} (ha : 13 / 8 ≤ a) :
    h_c (3 / 4) a ≤ -915 / 6656 := by
  rw [← h_three_quarters_eval]
  exact h_three_quarters_strictAntiOn.antitoneOn (Set.mem_Ici.mpr (by norm_num))
    (Set.mem_Ici.mpr (by linarith)) ha

/-- Lemma 7(3): `h_{4/5}(a) ≤ h_{4/5}(8/5) = -129/1000 < -11/100` for all `a ≥ 8/5`. -/
lemma h_four_fifths_eval : h_c (4 / 5) (8 / 5) = -129 / 1000 := by
  unfold h_c P_c
  norm_num

theorem h_four_fifths_le_of_ge {a : ℝ} (ha : 8 / 5 ≤ a) :
    h_c (4 / 5) a ≤ -129 / 1000 := by
  rw [← h_four_fifths_eval]
  exact h_four_fifths_strictAntiOn.antitoneOn (Set.mem_Ici.mpr (by norm_num))
    (Set.mem_Ici.mpr (by linarith)) ha

end Lemma7

section Proposition8

/-- Decoupled univariate bound `q(a) = h_{3/4}(a) + (1/4)(a^2 - 1)^2 - (1/2)|a^2 - 1|`. -/
noncomputable def qSurr (a : ℝ) : ℝ :=
  h_c (3 / 4) a + (1 / 4) * (a ^ 2 - 1) ^ 2 - (1 / 2) * |a ^ 2 - 1|

lemma qSurr_nonpos_of_lt_two {a : ℝ} (ha0 : 0 < a) (ha2 : a < 2) :
    qSurr a ≤ 0 ∧ (qSurr a = 0 ↔ a = 1) := by
  by_cases ha1 : 1 ≤ a
  · have hnn : 0 ≤ a ^ 2 - 1 := by nlinarith
    have hfac : qSurr a = (a - 2) * (a - 1) ^ 2 * (2 * a ^ 2 + 8 * a + 7) / (8 * a) := by
      unfold qSurr h_c P_c
      rw [abs_of_nonneg hnn]
      field_simp [ha0.ne']
      ring
    rw [hfac]
    have hpos_poly : 0 < 2 * a ^ 2 + 8 * a + 7 := by positivity
    have hpos_den : 0 < 8 * a := by linarith
    have hle : (a - 2) * (a - 1) ^ 2 * (2 * a ^ 2 + 8 * a + 7) / (8 * a) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hpos_den.le
      have h1 : (a - 2) * (a - 1) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg h1 hpos_poly.le
    refine ⟨hle, ?_⟩
    rw [div_eq_zero_iff]
    simp [hpos_den.ne', hpos_poly.ne', show a - 2 ≠ 0 by linarith, sub_eq_zero]
  · push Not at ha1
    have hnp : a ^ 2 - 1 ≤ 0 := by nlinarith
    have hfac : qSurr a = (a - 1) * (2 * a ^ 4 + 2 * a ^ 3 - 5 * a ^ 2 + 3 * a + 14) / (8 * a) := by
      unfold qSurr h_c P_c
      rw [abs_of_nonpos hnp]
      field_simp [ha0.ne']
      ring
    rw [hfac]
    have hpos_poly : 0 < 2 * a ^ 4 + 2 * a ^ 3 - 5 * a ^ 2 + 3 * a + 14 := by
      have ha2_le : a ^ 2 ≤ 1 := by nlinarith
      have h1 : 0 ≤ 2 * a ^ 4 + 2 * a ^ 3 + 3 * a := by positivity
      linarith
    have hpos_den : 0 < 8 * a := by linarith
    have hlt : (a - 1) * (2 * a ^ 4 + 2 * a ^ 3 - 5 * a ^ 2 + 3 * a + 14) / (8 * a) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hpos_poly) hpos_den
    refine ⟨hlt.le, ?_⟩
    constructor
    · intro h0; exact absurd h0 hlt.ne
    · intro h1; linarith

/-- Proposition 8 (Case `4 ∣ n`, `n ≥ 8`): `Gfunc x ≤ 0` and equality holds iff
    `IsFlatHadamard x` (all `a_r = 1`). -/
theorem even_div_four_ge_eight {n : ℕ} [NeZero n]
    (hdvd4 : 4 ∣ n) (hn8 : 8 ≤ n) {x : ZMod n → ℤ} (hx : IsAdmissible x) :
    Gfunc x ≤ 0 ∧ (Gfunc x = 0 ↔ IsFlatHadamard x) := by
  have heven : Even n := by
    rcases hdvd4 with ⟨k, rfl⟩
    exact ⟨2 * k, by ring⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hn8R : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
  let c : ℝ := 1 - 2 / (n : ℝ)
  have hc_ge : (3 : ℝ) / 4 ≤ c := by
    dsimp only [c]
    have : 2 / (n : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  have hc_pos : 0 < c := by linarith
  let rest : Finset (ZMod n) := (Finset.univ.erase (0 : ZMod n)).erase (halfMod n)
  have hG : Gfunc x = h_c c (aval x 0) + h_c c (aval x (halfMod n)) - ∑ r ∈ rest, P_c c (aval x r) :=
    G_split_even heven hx
  have hrest_nonneg : 0 ≤ ∑ r ∈ rest, P_c c (aval x r) :=
    Finset.sum_nonneg fun r _ => P_c_nonneg hc_pos (aval_pos hx r)
  have ha0_pos : 0 < aval x 0 := aval_pos hx 0
  have hahalf_pos : 0 < aval x (halfMod n) := aval_pos hx (halfMod n)
  have hh0_le : h_c c (aval x 0) ≤ h_c (3 / 4) (aval x 0) := h_c_anti_c ha0_pos hc_ge
  have hhhalf_le : h_c c (aval x (halfMod n)) ≤ h_c (3 / 4) (aval x (halfMod n)) :=
    h_c_anti_c hahalf_pos hc_ge
  -- Reverse direction for equality: flat Hadamard gives G = 0
  have hflat_zero : IsFlatHadamard x → Gfunc x = 0 := by
    intro hflat
    rw [isFlatHadamard_iff_aval_eq_one] at hflat
    rw [hG]
    have hP1 : P_c c 1 = 0 := by unfold P_c; norm_num
    have hh1 : h_c c 1 = 0 := by unfold h_c; rw [hP1]; norm_num
    simp [hflat, hP1, hh1]
  -- Case 1: max(a_0, a_{n/2}) ≥ 13/8
  by_cases hspec_large : 13 / 8 ≤ aval x 0 ∨ 13 / 8 ≤ aval x (halfMod n)
  · have hstrict : Gfunc x < 0 := by
      rcases hspec_large with h0 | hh
      · have h1 := h_three_quarters_le_of_ge h0
        have h2 := h_three_quarters_lt hahalf_pos
        linarith [hG, hh0_le, hhhalf_le, hrest_nonneg]
      · have h1 := h_three_quarters_lt ha0_pos
        have h2 := h_three_quarters_le_of_ge hh
        linarith [hG, hh0_le, hhhalf_le, hrest_nonneg]
    exact ⟨hstrict.le, ⟨fun h => absurd h hstrict.ne, fun hf => absurd (hflat_zero hf) hstrict.ne⟩⟩
  · push Not at hspec_large
    rcases hspec_large with ⟨ha0_lt, hahalf_lt⟩
    -- Case 2: ∃ r ∉ S with a_r ≥ 4/3
    by_cases hrest_large : ∃ r ∈ rest, 4 / 3 ≤ aval x r
    · rcases hrest_large with ⟨r₀, hr₀_mem, hr₀_ge⟩
      have hr₀_ne0 : r₀ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₀_mem).2).1
      have hr₀_nehalf : r₀ ≠ halfMod n := (Finset.mem_erase.mp hr₀_mem).1
      have h2r₀ : 2 * r₀ ≠ 0 := by
        intro h
        rw [two_mul_eq_zero_iff_even heven] at h
        rcases h with h | h
        · exact hr₀_ne0 h
        · exact hr₀_nehalf h
      have hneg_ne : -r₀ ≠ r₀ := by
        intro h
        apply h2r₀
        rw [two_mul]
        have := congrArg (fun z => z + r₀) h
        simpa using this.symm
      have hneg_mem : -r₀ ∈ rest := by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hr₀_ne0, Finset.mem_univ _⟩⟩
        intro h
        apply hr₀_nehalf
        have h1 : r₀ = -(halfMod n) := neg_eq_iff_eq_neg.mp h
        have h2 : -(halfMod n) = halfMod n := by
          have := two_mul_halfMod heven
          rw [two_mul] at this
          exact neg_eq_of_add_eq_zero_left this
        rw [h1, h2]
      have hpair_sub : ({r₀, -r₀} : Finset (ZMod n)) ⊆ rest := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hr₀_mem
        · rw [Finset.mem_singleton.mp hz']; exact hneg_mem
      have hsum_pair : P_c c (aval x r₀) + P_c c (aval x (-r₀)) ≤ ∑ r ∈ rest, P_c c (aval x r) := by
        have hp : ∑ r ∈ ({r₀, -r₀} : Finset (ZMod n)), P_c c (aval x r) =
            P_c c (aval x r₀) + P_c c (aval x (-r₀)) := Finset.sum_pair hneg_ne.symm
        rw [← hp]
        exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub
          (fun r _ _ => P_c_nonneg hc_pos (aval_pos hx r))
      have hP_lb : (23 : ℝ) / 144 ≤ P_c c (aval x r₀) := by
        have h1 : P_c (3 / 4) (4 / 3) ≤ P_c (3 / 4) (aval x r₀) :=
          (P_c_strictMonoOn_a (by norm_num)).monotoneOn (Set.mem_Ici.mpr (by norm_num))
            (Set.mem_Ici.mpr (by linarith)) hr₀_ge
        have h2 : P_c (3 / 4) (aval x r₀) ≤ P_c c (aval x r₀) :=
          P_c_mono_c (aval_pos hx r₀) hc_ge
        have heval : P_c (3 / 4) (4 / 3) = 23 / 144 := by unfold P_c; norm_num
        linarith
      have hstrict : Gfunc x < 0 := by
        rw [aval_neg] at hsum_pair
        have h1 := h_three_quarters_lt ha0_pos
        have h2 := h_three_quarters_lt hahalf_pos
        linarith [hG, hh0_le, hhhalf_le, hsum_pair, hP_lb]
      exact ⟨hstrict.le, ⟨fun h => absurd h hstrict.ne, fun hf => absurd (hflat_zero hf) hstrict.ne⟩⟩
    · -- Case 3: a_0, a_{n/2} < 13/8 and all r ∉ S have a_r < 4/3
      push Not at hrest_large
      have hP_rest_ge :
          (1 / 4) * (spectralVariance x - ((aval x 0) ^ 2 - 1) ^ 2 - ((aval x (halfMod n)) ^ 2 - 1) ^ 2) ≤
            ∑ r ∈ rest, P_c c (aval x r) := by
        have hV_split : spectralVariance x =
            ((aval x 0) ^ 2 - 1) ^ 2 + ((aval x (halfMod n)) ^ 2 - 1) ^ 2 +
              ∑ r ∈ rest, ((aval x r) ^ 2 - 1) ^ 2 := by
          unfold spectralVariance
          simp_rw [← aval_sq]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))]
          have hmem : halfMod n ∈ Finset.univ.erase (0 : ZMod n) :=
            Finset.mem_erase.mpr ⟨halfMod_ne_zero heven, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hmem]
          ring
        have hsub : spectralVariance x - ((aval x 0) ^ 2 - 1) ^ 2 - ((aval x (halfMod n)) ^ 2 - 1) ^ 2 =
            ∑ r ∈ rest, ((aval x r) ^ 2 - 1) ^ 2 := by linarith
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        have har_pos : 0 < aval x r := aval_pos hx r
        have har_lt : aval x r < 4 / 3 := hrest_large r hr
        have h1 : P_c (3 / 4) (aval x r) ≤ P_c c (aval x r) := P_c_mono_c har_pos hc_ge
        have h2 : P_c (3 / 4) (aval x r) = ((aval x r) ^ 2 - 1) ^ 2 * ratio_c (3 / 4) (aval x r) :=
          P_c_eq_sq_mul_ratio har_pos
        have h3 : ratio_c (3 / 4) (4 / 3) < ratio_c (3 / 4) (aval x r) :=
          ratio_c_strictAntiOn (by norm_num) har_pos (by norm_num) har_lt
        have heval : ratio_c (3 / 4) (4 / 3) = 207 / 784 := by unfold ratio_c; norm_num
        have hsq_nn : 0 ≤ ((aval x r) ^ 2 - 1) ^ 2 := sq_nonneg _
        nlinarith
      have hV_ge : 2 * (|(aval x 0) ^ 2 - 1| + |(aval x (halfMod n)) ^ 2 - 1|) ≤
          spectralVariance x := by
        simpa [aval_sq] using spectralVariance_ge_two_sum_of_dvd_four hx.1 hdvd4
      have hG_le_q : Gfunc x ≤ qSurr (aval x 0) + qSurr (aval x (halfMod n)) := by
        unfold qSurr
        linarith [hG, hh0_le, hhhalf_le, hP_rest_ge, hV_ge]
      have hq0 := qSurr_nonpos_of_lt_two ha0_pos (by linarith)
      have hqhalf := qSurr_nonpos_of_lt_two hahalf_pos (by linarith)
      have hGle0 : Gfunc x ≤ 0 := by linarith [hG_le_q, hq0.1, hqhalf.1]
      refine ⟨hGle0, ?_⟩
      constructor
      · intro hG0
        have hq0_zero : qSurr (aval x 0) = 0 := by linarith [hG_le_q, hq0.1, hqhalf.1]
        have hqhalf_zero : qSurr (aval x (halfMod n)) = 0 := by linarith [hG_le_q, hq0.1, hqhalf.1]
        have ha0_eq1 : aval x 0 = 1 := hq0.2.mp hq0_zero
        have hahalf_eq1 : aval x (halfMod n) = 1 := hqhalf.2.mp hqhalf_zero
        have hh1 : h_c c 1 = 0 := by unfold h_c P_c; norm_num
        have hsum_zero : ∑ r ∈ rest, P_c c (aval x r) = 0 := by
          rw [ha0_eq1, hahalf_eq1, hh1] at hG
          linarith
        rw [isFlatHadamard_iff_aval_eq_one]
        intro r
        by_cases hr0 : r = 0
        · rw [hr0, ha0_eq1]
        · by_cases hrh : r = halfMod n
          · rw [hrh, hahalf_eq1]
          · have hrmem : r ∈ rest :=
              Finset.mem_erase.mpr ⟨hrh, Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ _⟩⟩
            have hPr0 : P_c c (aval x r) = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun i _ => P_c_nonneg hc_pos (aval_pos hx i)).mp
                hsum_zero r hrmem
            exact (P_c_eq_zero_iff hc_pos (aval_pos hx r)).mp hPr0
      · exact hflat_zero

end Proposition8

section Proposition9

/-- Four-term AM–GM inequality in polynomial form: `256 x₁ x₂ x₃ x₄ ≤ (x₁ + x₂ + x₃ + x₄)^4`. -/
lemma amgm_four_term {x₁ x₂ x₃ x₄ : ℝ} (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃) (h₄ : 0 ≤ x₄) :
    256 * x₁ * x₂ * x₃ * x₄ ≤ (x₁ + x₂ + x₃ + x₄) ^ 4 := by
  have h12 : 4 * x₁ * x₂ ≤ (x₁ + x₂) ^ 2 := by nlinarith [sq_nonneg (x₁ - x₂)]
  have h34 : 4 * x₃ * x₄ ≤ (x₃ + x₄) ^ 2 := by nlinarith [sq_nonneg (x₃ - x₄)]
  have hmid : 4 * ((x₁ + x₂) * (x₃ + x₄)) ≤ (x₁ + x₂ + x₃ + x₄) ^ 2 := by
    nlinarith [sq_nonneg ((x₁ + x₂) - (x₃ + x₄))]
  have hsq : (4 * ((x₁ + x₂) * (x₃ + x₄))) ^ 2 ≤ ((x₁ + x₂ + x₃ + x₄) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmid 2
  have hprod : (4 * x₁ * x₂) * (4 * x₃ * x₄) ≤ (x₁ + x₂) ^ 2 * (x₃ + x₄) ^ 2 :=
    mul_le_mul h12 h34 (by positivity) (by positivity)
  nlinarith

/-- Univariate lower-bound function `M(a) = 9/40 - (h_{4/5}(a) + (1/8)(a^2 - 1)^2)` from Prop. 10. -/
noncomputable def MSurr (a : ℝ) : ℝ :=
  9 / 40 - (h_c (4 / 5) a + (1 / 8) * (a ^ 2 - 1) ^ 2)

lemma hasDerivAt_MSurr {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt MSurr (-(5 * a ^ 5 - 23 * a ^ 3 + 10 * a ^ 2 + 18) / (10 * a ^ 2)) a := by
  have hh := hasDerivAt_h_c (c := 4 / 5) ha
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * a ^ (2 - 1)) a :=
    (hasDerivAt_pow 2 a).sub_const 1
  have hpow : HasDerivAt (fun x : ℝ => (1 / 8 : ℝ) * (x ^ 2 - 1) ^ 2)
      ((1 / 8 : ℝ) * (2 * (a ^ 2 - 1) ^ (2 - 1) * (2 * a ^ (2 - 1)))) a :=
    (hsq.pow 2).const_mul (1 / 8)
  have hsum : HasDerivAt (fun x : ℝ => h_c (4 / 5) x + (1 / 8 : ℝ) * (x ^ 2 - 1) ^ 2)
      (-((1 + 4 / 5 : ℝ) * a ^ 3 - a ^ 2 - (1 + 4 / 5)) / a ^ 2 +
        (1 / 8 : ℝ) * (2 * (a ^ 2 - 1) ^ (2 - 1) * (2 * a ^ (2 - 1)))) a :=
    hh.add hpow
  have hM := hsum.const_sub (9 / 40 : ℝ)
  have hval :
      -(-((1 + 4 / 5 : ℝ) * a ^ 3 - a ^ 2 - (1 + 4 / 5)) / a ^ 2 +
        (1 / 8 : ℝ) * (2 * (a ^ 2 - 1) ^ (2 - 1) * (2 * a ^ (2 - 1)))) =
      -(5 * a ^ 5 - 23 * a ^ 3 + 10 * a ^ 2 + 18) / (10 * a ^ 2) := by
    field_simp [ha]
    ring
  rw [← hval]
  exact hM

/-- `M'(a) < 0` for all `a > 0`, via the four-term AM–GM bound `4^4 * 1125 = 288000 > 279841 = 23^4`. -/
lemma deriv_MSurr_neg {a : ℝ} (ha : 0 < a) : deriv MSurr a < 0 := by
  rw [(hasDerivAt_MSurr ha.ne').deriv]
  have hamgm : 256 * ((5 / 2 : ℝ) * a ^ 5) * ((5 / 2 : ℝ) * a ^ 5) * (10 * a ^ 2) * 18 ≤
      ((5 / 2 : ℝ) * a ^ 5 + (5 / 2 : ℝ) * a ^ 5 + 10 * a ^ 2 + 18) ^ 4 :=
    amgm_four_term (by positivity) (by positivity) (by positivity) (by positivity)
  have hlhs_eq : 256 * ((5 / 2 : ℝ) * a ^ 5) * ((5 / 2 : ℝ) * a ^ 5) * (10 * a ^ 2) * 18 =
      288000 * a ^ 12 := by ring
  have hrhs_eq : (5 / 2 : ℝ) * a ^ 5 + (5 / 2 : ℝ) * a ^ 5 + 10 * a ^ 2 + 18 =
      5 * a ^ 5 + 10 * a ^ 2 + 18 := by ring
  rw [hlhs_eq, hrhs_eq] at hamgm
  have hpow_lt : (23 * a ^ 3) ^ 4 < (5 * a ^ 5 + 10 * a ^ 2 + 18) ^ 4 := by
    have h23 : (23 * a ^ 3) ^ 4 = 279841 * a ^ 12 := by ring
    have ha12 : 0 < a ^ 12 := by positivity
    linarith
  have hpoly : 23 * a ^ 3 < 5 * a ^ 5 + 10 * a ^ 2 + 18 := by
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (by positivity) hle 4
    linarith
  have hnum : 0 < 5 * a ^ 5 - 23 * a ^ 3 + 10 * a ^ 2 + 18 := by linarith
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

lemma MSurr_strictAntiOn : StrictAntiOn MSurr (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro a ha
    have ha_pos : 0 < a := ha
    exact (hasDerivAt_MSurr ha_pos.ne').continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ioi] at ha
    exact deriv_MSurr_neg ha

lemma MSurr_eval : MSurr (8 / 5) = 249 / 5000 := by
  unfold MSurr h_c P_c
  norm_num

lemma MSurr_ge_of_le {a : ℝ} (ha0 : 0 < a) (ha_le : a ≤ 8 / 5) :
    249 / 5000 ≤ MSurr a := by
  rw [← MSurr_eval]
  exact MSurr_strictAntiOn.antitoneOn ha0 (by norm_num) ha_le

/-- Proposition 9 (Case `n ≡ 2 (mod 4)`, `n ≥ 10`): strict inequality `Gfunc x < 0`. -/
theorem even_mod_four_eq_two_ge_ten {n : ℕ} [NeZero n]
    (hmod : n % 4 = 2) (hn10 : 10 ≤ n) {x : ZMod n → ℤ} (hx : IsAdmissible x) :
    Gfunc x < 0 := by
  have heven : Even n := ⟨n / 2, by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hn10R : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
  let c : ℝ := 1 - 2 / (n : ℝ)
  have hc_ge : (4 : ℝ) / 5 ≤ c := by
    dsimp only [c]
    have : 2 / (n : ℝ) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 5)]
      linarith
    linarith
  have hc_pos : 0 < c := by linarith
  let rest : Finset (ZMod n) := (Finset.univ.erase (0 : ZMod n)).erase (halfMod n)
  have hG : Gfunc x = h_c c (aval x 0) + h_c c (aval x (halfMod n)) - ∑ r ∈ rest, P_c c (aval x r) :=
    G_split_even heven hx
  have hrest_nonneg : 0 ≤ ∑ r ∈ rest, P_c c (aval x r) :=
    Finset.sum_nonneg fun r _ => P_c_nonneg hc_pos (aval_pos hx r)
  have ha0_pos : 0 < aval x 0 := aval_pos hx 0
  have hahalf_pos : 0 < aval x (halfMod n) := aval_pos hx (halfMod n)
  have hh0_le : h_c c (aval x 0) ≤ h_c (4 / 5) (aval x 0) := h_c_anti_c ha0_pos hc_ge
  have hhhalf_le : h_c c (aval x (halfMod n)) ≤ h_c (4 / 5) (aval x (halfMod n)) :=
    h_c_anti_c hahalf_pos hc_ge
  -- Case 1: max(a_0, a_{n/2}) ≥ 8/5
  by_cases hspec_large : 8 / 5 ≤ aval x 0 ∨ 8 / 5 ≤ aval x (halfMod n)
  · rcases hspec_large with h0 | hh
    · have h1 := h_four_fifths_le_of_ge h0
      have h2 := lt_of_le_of_lt (h_four_fifths_le_three_quarters hahalf_pos) (h_three_quarters_lt hahalf_pos)
      linarith [hG, hh0_le, hhhalf_le, hrest_nonneg]
    · have h1 := lt_of_le_of_lt (h_four_fifths_le_three_quarters ha0_pos) (h_three_quarters_lt ha0_pos)
      have h2 := h_four_fifths_le_of_ge hh
      linarith [hG, hh0_le, hhhalf_le, hrest_nonneg]
  · push Not at hspec_large
    rcases hspec_large with ⟨ha0_lt, hahalf_lt⟩
    -- Case 2: ∃ r ∉ S with a_r ≥ 4/3
    by_cases hrest_large : ∃ r ∈ rest, 4 / 3 ≤ aval x r
    · rcases hrest_large with ⟨r₀, hr₀_mem, hr₀_ge⟩
      have hr₀_ne0 : r₀ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₀_mem).2).1
      have hr₀_nehalf : r₀ ≠ halfMod n := (Finset.mem_erase.mp hr₀_mem).1
      have h2r₀ : 2 * r₀ ≠ 0 := by
        intro h
        rw [two_mul_eq_zero_iff_even heven] at h
        rcases h with h | h
        · exact hr₀_ne0 h
        · exact hr₀_nehalf h
      have hneg_ne : -r₀ ≠ r₀ := by
        intro h
        apply h2r₀
        rw [two_mul]
        have := congrArg (fun z => z + r₀) h
        simpa using this.symm
      have hneg_mem : -r₀ ∈ rest := by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hr₀_ne0, Finset.mem_univ _⟩⟩
        intro h
        apply hr₀_nehalf
        have h1 : r₀ = -(halfMod n) := neg_eq_iff_eq_neg.mp h
        have h2 : -(halfMod n) = halfMod n := by
          have := two_mul_halfMod heven
          rw [two_mul] at this
          exact neg_eq_of_add_eq_zero_left this
        rw [h1, h2]
      have hpair_sub : ({r₀, -r₀} : Finset (ZMod n)) ⊆ rest := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hr₀_mem
        · rw [Finset.mem_singleton.mp hz']; exact hneg_mem
      have hsum_pair : P_c c (aval x r₀) + P_c c (aval x (-r₀)) ≤ ∑ r ∈ rest, P_c c (aval x r) := by
        have hp : ∑ r ∈ ({r₀, -r₀} : Finset (ZMod n)), P_c c (aval x r) =
            P_c c (aval x r₀) + P_c c (aval x (-r₀)) := Finset.sum_pair hneg_ne.symm
        rw [← hp]
        exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub
          (fun r _ _ => P_c_nonneg hc_pos (aval_pos hx r))
      have hP_lb : (1 : ℝ) / 6 ≤ P_c c (aval x r₀) := by
        have h1 : P_c (4 / 5) (4 / 3) ≤ P_c (4 / 5) (aval x r₀) :=
          (P_c_strictMonoOn_a (by norm_num)).monotoneOn (Set.mem_Ici.mpr (by norm_num))
            (Set.mem_Ici.mpr (by linarith)) hr₀_ge
        have h2 : P_c (4 / 5) (aval x r₀) ≤ P_c c (aval x r₀) :=
          P_c_mono_c (aval_pos hx r₀) hc_ge
        have heval : P_c (4 / 5) (4 / 3) = 1 / 6 := by unfold P_c; norm_num
        linarith
      rw [aval_neg] at hsum_pair
      have h1 := lt_of_le_of_lt (h_four_fifths_le_three_quarters ha0_pos) (h_three_quarters_lt ha0_pos)
      have h2 := lt_of_le_of_lt (h_four_fifths_le_three_quarters hahalf_pos) (h_three_quarters_lt hahalf_pos)
      linarith [hG, hh0_le, hhhalf_le, hsum_pair, hP_lb]
    · -- Case 3: a_0, a_{n/2} < 8/5 and all r ∉ S have a_r < 4/3
      push Not at hrest_large
      have hP_rest_ge :
          (1 / 8) * (spectralVariance x - ((aval x 0) ^ 2 - 1) ^ 2 - ((aval x (halfMod n)) ^ 2 - 1) ^ 2) ≤
            ∑ r ∈ rest, P_c c (aval x r) := by
        have hV_split : spectralVariance x =
            ((aval x 0) ^ 2 - 1) ^ 2 + ((aval x (halfMod n)) ^ 2 - 1) ^ 2 +
              ∑ r ∈ rest, ((aval x r) ^ 2 - 1) ^ 2 := by
          unfold spectralVariance
          simp_rw [← aval_sq]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))]
          have hmem : halfMod n ∈ Finset.univ.erase (0 : ZMod n) :=
            Finset.mem_erase.mpr ⟨halfMod_ne_zero heven, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hmem]
          ring
        have hsub : spectralVariance x - ((aval x 0) ^ 2 - 1) ^ 2 - ((aval x (halfMod n)) ^ 2 - 1) ^ 2 =
            ∑ r ∈ rest, ((aval x r) ^ 2 - 1) ^ 2 := by linarith
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        have har_pos : 0 < aval x r := aval_pos hx r
        have har_lt : aval x r < 4 / 3 := hrest_large r hr
        have h1 : P_c (4 / 5) (aval x r) ≤ P_c c (aval x r) := P_c_mono_c har_pos hc_ge
        have h2 : P_c (4 / 5) (aval x r) = ((aval x r) ^ 2 - 1) ^ 2 * ratio_c (4 / 5) (aval x r) :=
          P_c_eq_sq_mul_ratio har_pos
        have h3 : ratio_c (4 / 5) (4 / 3) < ratio_c (4 / 5) (aval x r) :=
          ratio_c_strictAntiOn (by norm_num) har_pos (by norm_num) har_lt
        have heval : ratio_c (4 / 5) (4 / 3) = 27 / 98 := by unfold ratio_c; norm_num
        have hsq_nn : 0 ≤ ((aval x r) ^ 2 - 1) ^ 2 := sq_nonneg _
        nlinarith
      have hV_ge : (18 : ℝ) / 5 ≤ spectralVariance x := by
        have h1 := spectralVariance_ge_of_mod4_eq_two hx.1 hmod
        have h2 : (18 : ℝ) / 5 ≤ 4 * ((n : ℝ) - 1) / (n : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hn_pos]
          linarith
        linarith
      have hG_le_M : Gfunc x ≤ -MSurr (aval x 0) - MSurr (aval x (halfMod n)) := by
        unfold MSurr
        linarith [hG, hh0_le, hhhalf_le, hP_rest_ge, hV_ge]
      have hM0 := MSurr_ge_of_le ha0_pos ha0_lt.le
      have hMhalf := MSurr_ge_of_le hahalf_pos hahalf_lt.le
      linarith

end Proposition9

end CirculantInequality
