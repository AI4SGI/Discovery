import CirculantInequality.Basic

/-!
# Periodic Autocorrelation Congruence and Variance Lower Bounds

This file formalizes Section 3 (Lemma 3) of the paper:
- Periodic autocorrelation `autocorr x t = ∑ k, x k * x (k + t)`.
- Universal congruence `autocorr x t ≡ n [ZMOD 4]` (`4 ∣ autocorr x t - n`) for every
  sign vector `x ∈ {+1, -1}^n` and every shift `t ∈ ℤ/nℤ`.
- Wiener–Khinchin identity `(dftW x r)^2 = ∑ t, R_t cos(2π r t / n)` (and complex form),
  Parseval identity `∑ r, (dftW x r)^2 = n^2`, general discrete Parseval & inverse DFT.
- Spectral variance `spectralVariance x = ∑ r, (Y_r - 1)^2 = (1 / n) ∑_{t ≠ 0} R_t^2`,
  and the two residue-class lower bounds:
  1. `n % 4 = 2 → spectralVariance x ≥ 4 * (n - 1) / n`.
  2. `4 ∣ n → spectralVariance x ≥ 4 * max |Y_0 - 1| |Y_{n/2} - 1| ≥ 2 * (|Y_0 - 1| + |Y_{n/2} - 1|)`.
-/

namespace CirculantInequality

open scoped BigOperators

section Autocorrelation

/-- Periodic autocorrelation `R_t = ∑_{k ∈ ℤ/nℤ} x_k x_{k + t}`. -/
def autocorr {n : ℕ} [NeZero n] (x : ZMod n → ℤ) (t : ZMod n) : ℤ :=
  ∑ k : ZMod n, x k * x (k + t)

lemma autocorr_zero {n : ℕ} [NeZero n] {x : ZMod n → ℤ} (hx : IsSignVec x) :
    autocorr x 0 = (n : ℤ) := by
  unfold autocorr
  simp_rw [add_zero, hx.mul_self]
  simp [ZMod.card]

lemma autocorr_neg {n : ℕ} [NeZero n] (x : ZMod n → ℤ) (t : ZMod n) :
    autocorr x (-t) = autocorr x t := by
  unfold autocorr
  calc ∑ k : ZMod n, x k * x (k + -t)
      = ∑ k : ZMod n, x (k + t) * x (k + t + -t) := by
          symm
          exact Equiv.sum_comp (Equiv.addRight t) (fun k : ZMod n => x k * x (k + -t))
    _ = ∑ k : ZMod n, x k * x (k + t) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [add_neg_cancel_right, mul_comm]

/-- Lemma 3 (congruence part): For every sign vector `x ∈ {+1, -1}^n` and every shift `t`,
    `R_t ≡ n (mod 4)`, stated both as divisibility `4 ∣ R_t - n` and as `ZMod`/Int `ModEq`. -/
theorem autocorr_sub_dvd_four {n : ℕ} [NeZero n] {x : ZMod n → ℤ}
    (hx : IsSignVec x) (t : ZMod n) :
    (4 : ℤ) ∣ (autocorr x t - (n : ℤ)) := by
  let a : ZMod n → ℤ := fun k => x k * x (k + t)
  have ha : ∀ k : ZMod n, a k = 1 ∨ a k = -1 := fun k => by
    rcases hx k with h1 | h1 <;> rcases hx (k + t) with h2 | h2 <;> simp [a, h1, h2]
  have hprod : ∏ k : ZMod n, a k = 1 := by
    calc ∏ k : ZMod n, a k
        = (∏ k : ZMod n, x k) * (∏ k : ZMod n, x (k + t)) := Finset.prod_mul_distrib
      _ = (∏ k : ZMod n, x k) * (∏ k : ZMod n, x k) := by
            congr 1
            exact Equiv.prod_comp (Equiv.addRight t) x
      _ = ∏ k : ZMod n, (x k * x k) := Finset.prod_mul_distrib.symm
      _ = ∏ _k : ZMod n, (1 : ℤ) := Finset.prod_congr rfl fun k _ => hx.mul_self k
      _ = 1 := Finset.prod_const_one
  let M : Finset (ZMod n) := Finset.univ.filter (fun k => a k = -1)
  let P : Finset (ZMod n) := Finset.univ.filter (fun k => ¬ a k = -1)
  have hprod_split : (∏ k ∈ M, a k) * (∏ k ∈ P, a k) = ∏ k : ZMod n, a k :=
    Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => a k = -1) a
  have hprodM : ∏ k ∈ M, a k = (-1 : ℤ) ^ M.card := by
    calc ∏ k ∈ M, a k
        = ∏ _k ∈ M, (-1 : ℤ) := Finset.prod_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
      _ = (-1 : ℤ) ^ M.card := Finset.prod_const _
  have hprodP : ∏ k ∈ P, a k = 1 := by
    calc ∏ k ∈ P, a k
        = ∏ _k ∈ P, (1 : ℤ) := Finset.prod_congr rfl fun k hk => by
            have hne : a k ≠ -1 := (Finset.mem_filter.mp hk).2
            exact (ha k).resolve_right hne
      _ = 1 := Finset.prod_const_one
  have hpow : (-1 : ℤ) ^ M.card = 1 := by
    rw [hprodM, hprodP, mul_one] at hprod_split
    exact hprod_split.trans hprod
  have heven : Even M.card := by
    rcases Nat.even_or_odd M.card with he | ho
    · exact he
    · exfalso
      have hneg : (-1 : ℤ) ^ M.card = -1 := Odd.neg_one_pow ho
      omega
  have hsum_split : (∑ k ∈ M, a k) + (∑ k ∈ P, a k) = ∑ k : ZMod n, a k :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => a k = -1) a
  have hsumM : ∑ k ∈ M, a k = -(M.card : ℤ) := by
    calc ∑ k ∈ M, a k
        = ∑ _k ∈ M, (-1 : ℤ) := Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
      _ = -(M.card : ℤ) := by simp
  have hsumP : ∑ k ∈ P, a k = (P.card : ℤ) := by
    calc ∑ k ∈ P, a k
        = ∑ _k ∈ P, (1 : ℤ) := Finset.sum_congr rfl fun k hk => by
            have hne : a k ≠ -1 := (Finset.mem_filter.mp hk).2
            exact (ha k).resolve_right hne
      _ = (P.card : ℤ) := by simp
  have hcard : M.card + P.card = n := by
    simpa [M, P, ZMod.card] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod n)))
        (p := fun k : ZMod n => a k = -1)
  have hautocorr : autocorr x t = (n : ℤ) - 2 * (M.card : ℤ) := by
    change ∑ k : ZMod n, a k = (n : ℤ) - 2 * (M.card : ℤ)
    rw [← hsum_split, hsumM, hsumP]
    omega
  rcases heven with ⟨j, hj⟩
  refine ⟨-(j : ℤ), ?_⟩
  rw [hautocorr, hj]
  omega

theorem autocorr_mod4 {n : ℕ} [NeZero n] {x : ZMod n → ℤ}
    (hx : IsSignVec x) (t : ZMod n) :
    autocorr x t ≡ (n : ℤ) [ZMOD 4] := by
  rw [Int.modEq_iff_dvd]
  simpa [neg_sub] using dvd_neg.mpr (autocorr_sub_dvd_four hx t)

end Autocorrelation

section FourierParseval

/-- Equation (5) (complex form): Wiener–Khinchin identity `w_r^2 = ∑_t R_t exp(2π i r t / n)`. -/
theorem wiener_khinchin_complex {n : ℕ} [NeZero n] {x : ZMod n → ℤ}
    (hsym : ∀ k : ZMod n, x (-k) = x k) (r : ZMod n) :
    ((dftW x r : ℂ) ^ 2) = ∑ t : ZMod n, (autocorr x t : ℂ) * charZMod n (r * t) := by
  have hsq : ((dftW x r : ℂ) ^ 2) =
      (∑ k : ZMod n, (x k : ℂ) * charZMod n (-(k * r))) *
        (∑ l : ZMod n, (x l : ℂ) * charZMod n (l * r)) := by
    rw [sq]
    exact congr_arg₂ (· * ·) (dftW_complex_eq_neg hsym r) (dftW_complex_eq hsym r)
  rw [hsq, Finset.sum_mul]
  calc ∑ k : ZMod n, ((x k : ℂ) * charZMod n (-(k * r))) *
          ∑ l : ZMod n, (x l : ℂ) * charZMod n (l * r)
      = ∑ k : ZMod n, ∑ l : ZMod n, ((x k * x l : ℤ) : ℂ) * charZMod n ((l - k) * r) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hch : charZMod n (-(k * r)) * charZMod n (l * r) = charZMod n ((l - k) * r) := by
            rw [← charZMod_add]
            congr 1; ring
          push_cast
          calc ((x k : ℂ) * charZMod n (-(k * r))) * ((x l : ℂ) * charZMod n (l * r))
              = (x k : ℂ) * (x l : ℂ) * (charZMod n (-(k * r)) * charZMod n (l * r)) := by ring
            _ = (x k : ℂ) * (x l : ℂ) * charZMod n ((l - k) * r) := by rw [hch]
    _ = ∑ k : ZMod n, ∑ t : ZMod n, ((x k * x (k + t) : ℤ) : ℂ) * charZMod n (r * t) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          calc ∑ l : ZMod n, ((x k * x l : ℤ) : ℂ) * charZMod n ((l - k) * r)
              = ∑ t : ZMod n, ((x k * x (k + t) : ℤ) : ℂ) * charZMod n (((k + t) - k) * r) := by
                  symm
                  exact Equiv.sum_comp (Equiv.addLeft k)
                    (fun l : ZMod n => ((x k * x l : ℤ) : ℂ) * charZMod n ((l - k) * r))
            _ = ∑ t : ZMod n, ((x k * x (k + t) : ℤ) : ℂ) * charZMod n (r * t) := by
                  refine Finset.sum_congr rfl fun t _ => ?_
                  congr 2; ring
    _ = ∑ t : ZMod n, ∑ k : ZMod n, ((x k * x (k + t) : ℤ) : ℂ) * charZMod n (r * t) :=
          Finset.sum_comm
    _ = ∑ t : ZMod n, (autocorr x t : ℂ) * charZMod n (r * t) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.sum_mul]
          congr 1
          unfold autocorr
          push_cast
          rfl

/-- Equation (5) (real cosine form): `w_r^2 = ∑_t R_t cos(2π r t / n)`. -/
theorem wiener_khinchin_real {n : ℕ} [NeZero n] {x : ZMod n → ℤ}
    (hsym : ∀ k : ZMod n, x (-k) = x k) (r : ZMod n) :
    (dftW x r) ^ 2 =
      ∑ t : ZMod n, (autocorr x t : ℝ) *
        Real.cos (2 * Real.pi * (r.val : ℝ) * (t.val : ℝ) / (n : ℝ)) := by
  have h := congrArg Complex.re (wiener_khinchin_complex hsym r)
  have hlhs : (((dftW x r : ℂ) ^ 2)).re = (dftW x r) ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hlhs, Complex.re_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show ((autocorr x t : ℂ) * charZMod n (r * t)).re =
      (autocorr x t : ℝ) * (charZMod n (r * t)).re by simp]
  rw [charZMod_mul_re]

/-- General inverse DFT on `ℤ/nℤ`: if `g r = ∑_t f t · e(r t)` for real `g, f`,
    then `∑_r g r · e(-r t) = n · f t`. -/
theorem dft_inverse_complex {n : ℕ} [NeZero n] (f : ZMod n → ℝ) (g : ZMod n → ℝ)
    (hfg : ∀ r : ZMod n, (g r : ℂ) = ∑ t : ZMod n, (f t : ℂ) * charZMod n (r * t))
    (t₀ : ZMod n) :
    ∑ r : ZMod n, (g r : ℂ) * charZMod n (-(r * t₀)) = (n : ℂ) * (f t₀ : ℂ) := by
  simp_rw [hfg, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ t : ZMod n, ∑ r : ZMod n, (f t : ℂ) * charZMod n (r * t) * charZMod n (-(r * t₀))
      = ∑ t : ZMod n, (f t : ℂ) * ∑ r : ZMod n, charZMod n (r * (t - t₀)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [mul_assoc, ← charZMod_add]
          congr 2; ring
    _ = ∑ t : ZMod n, (f t : ℂ) * (if t - t₀ = 0 then (n : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [sum_charZMod]
    _ = (n : ℂ) * (f t₀ : ℂ) := by
          have hsub : ∀ t : ZMod n, (t - t₀ = 0) ↔ (t = t₀) := fun t => sub_eq_zero
          simp_rw [hsub]
          simp [mul_comm]

/-- General discrete Parseval identity on `ℤ/nℤ`: if `g r = ∑_t f t · e(r t)` for real `g, f`,
    then `∑_r (g r)^2 = n · ∑_t (f t)^2`. -/
theorem dft_parseval_real {n : ℕ} [NeZero n] (f : ZMod n → ℝ) (g : ZMod n → ℝ)
    (hfg : ∀ r : ZMod n, (g r : ℂ) = ∑ t : ZMod n, (f t : ℂ) * charZMod n (r * t)) :
    ∑ r : ZMod n, (g r) ^ 2 = (n : ℝ) * ∑ t : ZMod n, (f t) ^ 2 := by
  have hcomplex : ∑ r : ZMod n, ((g r : ℂ) ^ 2) = (n : ℂ) * ∑ t : ZMod n, ((f t : ℂ) ^ 2) := by
    have hconj : ∀ r : ZMod n,
        (g r : ℂ) = ∑ t : ZMod n, (f t : ℂ) * charZMod n (-(r * t)) := by
      intro r
      have hc := congrArg (starRingEnd ℂ) (hfg r)
      simp only [Complex.conj_ofReal, map_sum, map_mul] at hc
      rw [hc]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← charZMod_neg]
    calc ∑ r : ZMod n, (g r : ℂ) ^ 2
        = ∑ r : ZMod n, (g r : ℂ) * ∑ t : ZMod n, (f t : ℂ) * charZMod n (-(r * t)) := by
            refine Finset.sum_congr rfl fun r _ => by rw [sq, ← hconj r]
      _ = ∑ t : ZMod n, (f t : ℂ) * ∑ r : ZMod n, (g r : ℂ) * charZMod n (-(r * t)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ t : ZMod n, (f t : ℂ) * ((n : ℂ) * (f t : ℂ)) := by
            refine Finset.sum_congr rfl fun t _ => by rw [dft_inverse_complex f g hfg t]
      _ = (n : ℂ) * ∑ t : ZMod n, (f t : ℂ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
  have hre := congrArg Complex.re hcomplex
  have hlhs : (∑ r : ZMod n, (g r : ℂ) ^ 2).re = ∑ r : ZMod n, (g r) ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hrhs : ((n : ℂ) * ∑ t : ZMod n, (f t : ℂ) ^ 2).re = (n : ℝ) * ∑ t : ZMod n, (f t) ^ 2 := by
    have hsum : ∑ t : ZMod n, (f t : ℂ) ^ 2 = ((∑ t : ZMod n, (f t) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  exact hre

/-- Inverse DFT for `R_t`: `R_t = (1/n) ∑_r w_r^2 cos(2π r t / n)`. -/
theorem inverse_dft_autocorr {n : ℕ} [NeZero n] {x : ZMod n → ℤ}
    (hsym : ∀ k : ZMod n, x (-k) = x k) (t : ZMod n) :
    (autocorr x t : ℝ) =
      (1 / (n : ℝ)) * ∑ r : ZMod n, (dftW x r) ^ 2 *
        Real.cos (2 * Real.pi * (r.val : ℝ) * (t.val : ℝ) / (n : ℝ)) := by
  have hinv := dft_inverse_complex (fun s => (autocorr x s : ℝ)) (fun r => (dftW x r) ^ 2)
    (fun r => by simpa [Complex.ofReal_pow] using wiener_khinchin_complex hsym r) t
  have hre := congrArg Complex.re hinv
  rw [Complex.re_sum] at hre
  have hlhs : ∑ r : ZMod n, ((((dftW x r) ^ 2 : ℝ) : ℂ) * charZMod n (-(r * t))).re =
      ∑ r : ZMod n, (dftW x r) ^ 2 *
        Real.cos (2 * Real.pi * (r.val : ℝ) * (t.val : ℝ) / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [charZMod_neg, Complex.conj_re, charZMod_mul_re]
  have hrhs : ((n : ℂ) * ((autocorr x t : ℝ) : ℂ)).re = (n : ℝ) * (autocorr x t : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp [hn]
  linarith

/-- Parseval identity from Section 2: `∑_r w_r^2 = n^2`. -/
theorem dftW_parseval {n : ℕ} [NeZero n] {x : ZMod n → ℤ} (hx : IsSymSignVec x) :
    ∑ r : ZMod n, (dftW x r) ^ 2 = (n : ℝ) ^ 2 := by
  have h := inverse_dft_autocorr hx.2 0
  rw [autocorr_zero hx.1] at h
  simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one] at h
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp [hn] at h
  push_cast at h
  linarith

lemma sum_Yval_eq_n {n : ℕ} [NeZero n] {x : ZMod n → ℤ} (hx : IsSymSignVec x) :
    ∑ r : ZMod n, Yval x r = (n : ℝ) := by
  unfold Yval
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, dftW_parseval hx]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp [hn]

lemma sum_aval_sq_eq_n {n : ℕ} [NeZero n] {x : ZMod n → ℤ} (hx : IsSymSignVec x) :
    ∑ r : ZMod n, (aval x r) ^ 2 = (n : ℝ) := by
  simp_rw [aval_sq]
  exact sum_Yval_eq_n hx

end FourierParseval

section SpectralVariance

/-- Normalized spectral variance `V = ∑_r (Y_r - 1)^2`. -/
noncomputable def spectralVariance {n : ℕ} [NeZero n] (x : ZMod n → ℤ) : ℝ :=
  ∑ r : ZMod n, (Yval x r - 1) ^ 2

/-- Lemma 3 (Parseval for variance): `V = (1/n) ∑_{t ≠ 0} R_t^2`. -/
theorem spectralVariance_eq_autocorr {n : ℕ} [NeZero n] {x : ZMod n → ℤ}
    (hx : IsSymSignVec x) :
    spectralVariance x =
      (1 / (n : ℝ)) * ∑ t ∈ Finset.univ.erase 0, (autocorr x t : ℝ) ^ 2 := by
  let f : ZMod n → ℝ := fun t => if t = 0 then 0 else (autocorr x t : ℝ)
  let g : ZMod n → ℝ := fun r => (dftW x r) ^ 2 - (n : ℝ)
  have hfg : ∀ r : ZMod n, (g r : ℂ) = ∑ t : ZMod n, (f t : ℂ) * charZMod n (r * t) := by
    intro r
    have hwk := wiener_khinchin_complex hx.2 r
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))] at hwk
    rw [autocorr_zero hx.1, mul_zero, charZMod_zero, mul_one] at hwk
    have hsumf : ∑ t : ZMod n, (f t : ℂ) * charZMod n (r * t) =
        ∑ t ∈ Finset.univ.erase 0, (autocorr x t : ℂ) * charZMod n (r * t) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))]
      simp only [f, ↓reduceIte, Complex.ofReal_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      simp [ht0]
    rw [hsumf]
    simp only [g, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_natCast]
    linear_combination hwk
  have hp := dft_parseval_real f g hfg
  have hsumf_sq : ∑ t : ZMod n, (f t) ^ 2 =
      ∑ t ∈ Finset.univ.erase 0, (autocorr x t : ℝ) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))]
    simp only [f, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    simp [ht0]
  rw [hsumf_sq] at hp
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold spectralVariance Yval
  have hterm : ∀ r : ZMod n,
      ((dftW x r) ^ 2 / (n : ℝ) - 1) ^ 2 = (g r) ^ 2 / (n : ℝ) ^ 2 := by
    intro r
    simp only [g]
    field_simp [hn]
  simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]
  rw [hp]
  field_simp [hn]

/-- Lemma 3(1): If `n ≡ 2 (mod 4)`, then `|R_t| ≥ 2` for every `t ≠ 0`, and
    `V ≥ 4(n - 1) / n`. -/
theorem autocorr_sq_ge_four_of_mod4_eq_two {n : ℕ} [NeZero n] {x : ZMod n → ℤ}
    (hx : IsSignVec x) (hmod : n % 4 = 2) (t : ZMod n) :
    (4 : ℤ) ≤ (autocorr x t) ^ 2 := by
  have hdvd := autocorr_sub_dvd_four hx t
  rcases hdvd with ⟨k, hk⟩
  have hR : autocorr x t = 2 * (2 * k + ((n / 4 : ℕ) : ℤ) * 2 + 1) := by omega
  have hodd : 2 * k + ((n / 4 : ℕ) : ℤ) * 2 + 1 ≠ 0 := by omega
  have hsq1 : (1 : ℤ) ≤ (2 * k + ((n / 4 : ℕ) : ℤ) * 2 + 1) ^ 2 := by
    have : (2 * k + ((n / 4 : ℕ) : ℤ) * 2 + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hodd
    have : 0 ≤ (2 * k + ((n / 4 : ℕ) : ℤ) * 2 + 1) ^ 2 := sq_nonneg _
    omega
  rw [hR, mul_pow]
  nlinarith

theorem spectralVariance_ge_of_mod4_eq_two {n : ℕ} [NeZero n] {x : ZMod n → ℤ}
    (hx : IsSymSignVec x) (hmod : n % 4 = 2) :
    4 * ((n : ℝ) - 1) / (n : ℝ) ≤ spectralVariance x := by
  rw [spectralVariance_eq_autocorr hx]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hsum : 4 * ((n : ℝ) - 1) ≤ ∑ t ∈ Finset.univ.erase 0, (autocorr x t : ℝ) ^ 2 := by
    have hcard : (Finset.univ.erase (0 : ZMod n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have hge : ∑ _t ∈ Finset.univ.erase (0 : ZMod n), (4 : ℝ) ≤
        ∑ t ∈ Finset.univ.erase 0, (autocorr x t : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun t _ => ?_
      exact_mod_cast autocorr_sq_ge_four_of_mod4_eq_two hx.1 hmod t
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hge
    have hnpos : 1 ≤ n := NeZero.pos n
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hnpos, Nat.cast_one]
    rw [hcast] at hge
    linarith
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hsum hn_pos.le

/-- Value of the character at `r = n / 2` for even `n`: `e((n/2) * t) = (-1)^(t.val)`. -/
lemma charZMod_halfMod_mul {n : ℕ} [NeZero n] (heven : Even n) (t : ZMod n) :
    charZMod n (halfMod n * t) = ((-1 : ℝ) ^ t.val : ℂ) := by
  rcases heven with ⟨m, hm⟩
  have hn_eq : n = 2 * m := by omega
  have hm_pos : 0 < m := by
    have := NeZero.pos n
    omega
  have hhalf : halfMod n = (m : ZMod n) := by
    unfold halfMod
    have : n / 2 = m := by omega
    rw [this]
  rw [hhalf]
  have hnat : (m : ZMod n) * t = ((m * t.val : ℕ) : ZMod n) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [hnat, charZMod_natCast]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((m * t.val : ℕ) : ℂ) / (n : ℂ) =
        (t.val : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    have hnC : (n : ℂ) = 2 * (m : ℂ) := by exact_mod_cast hn_eq
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    rw [hnC]
    push_cast
    field_simp [hmC]
  rw [harg, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
  push_cast
  rfl

/-- Lemma 3(2): If `4 ∣ n`, then `4 ∣ R_t` for all `t`, and
    `V ≥ 4 max(|Y_0 - 1|, |Y_{n/2} - 1|) ≥ 2(|Y_0 - 1| + |Y_{n/2} - 1|)`. -/
theorem autocorr_dvd_four_of_dvd_four {n : ℕ} [NeZero n] {x : ZMod n → ℤ}
    (hx : IsSignVec x) (hdvd4 : 4 ∣ n) (t : ZMod n) :
    (4 : ℤ) ∣ autocorr x t := by
  have hsub := autocorr_sub_dvd_four hx t
  have hn4 : (4 : ℤ) ∣ (n : ℤ) := by exact_mod_cast hdvd4
  have := dvd_add hsub hn4
  simpa using this

theorem spectralVariance_ge_four_max_of_dvd_four {n : ℕ} [NeZero n] {x : ZMod n → ℤ}
    (hx : IsSymSignVec x) (hdvd4 : 4 ∣ n) :
    4 * max |Yval x 0 - 1| |Yval x (halfMod n) - 1| ≤ spectralVariance x := by
  have heven : Even n := by
    rcases hdvd4 with ⟨k, rfl⟩
    exact ⟨2 * k, by ring⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hstep1 : 4 * ∑ t ∈ Finset.univ.erase 0, |(autocorr x t : ℝ)| ≤
      ∑ t ∈ Finset.univ.erase 0, (autocorr x t : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rcases autocorr_dvd_four_of_dvd_four hx.1 hdvd4 t with ⟨k, hk⟩
    have hR : (autocorr x t : ℝ) = 4 * (k : ℝ) := by exact_mod_cast hk
    rw [hR, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hk_sq : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
      have habsZ : |k| ≤ k ^ 2 := by
        rcases eq_or_ne k 0 with rfl | hne
        · simp
        · have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
          have h2 : |k| * 1 ≤ |k| * |k| := Int.mul_le_mul_of_nonneg_left h1 (abs_nonneg k)
          simpa [sq, sq_abs] using h2
      exact_mod_cast habsZ
    nlinarith
  have hw0 : (dftW x 0) ^ 2 - (n : ℝ) = ∑ t ∈ Finset.univ.erase 0, (autocorr x t : ℝ) := by
    have h := wiener_khinchin_real hx.2 0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))] at h
    rw [autocorr_zero hx.1] at h
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
      mul_one, Int.cast_natCast] at h
    linarith
  have hwhalf : (dftW x (halfMod n)) ^ 2 - (n : ℝ) =
      ∑ t ∈ Finset.univ.erase 0, (-1 : ℝ) ^ t.val * (autocorr x t : ℝ) := by
    have h := congrArg Complex.re (wiener_khinchin_complex hx.2 (halfMod n))
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))] at h
    rw [autocorr_zero hx.1, mul_zero, charZMod_zero, mul_one] at h
    have h0re : (((n : ℤ) : ℂ)).re = (n : ℝ) := by simp
    rw [h0re] at h
    have hterm : ∑ t ∈ Finset.univ.erase 0,
        ((autocorr x t : ℂ) * charZMod n (halfMod n * t)).re =
        ∑ t ∈ Finset.univ.erase 0, (-1 : ℝ) ^ t.val * (autocorr x t : ℝ) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [charZMod_halfMod_mul heven t]
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re, mul_comm]
    rw [hterm] at h
    linarith
  have hbound0 : |(dftW x 0) ^ 2 - (n : ℝ)| ≤
      ∑ t ∈ Finset.univ.erase 0, |(autocorr x t : ℝ)| := by
    rw [hw0]
    exact Finset.abs_sum_le_sum_abs _ _
  have hboundhalf : |(dftW x (halfMod n)) ^ 2 - (n : ℝ)| ≤
      ∑ t ∈ Finset.univ.erase 0, |(autocorr x t : ℝ)| := by
    rw [hwhalf]
    calc |∑ t ∈ Finset.univ.erase 0, (-1 : ℝ) ^ t.val * (autocorr x t : ℝ)|
        ≤ ∑ t ∈ Finset.univ.erase 0, |(-1 : ℝ) ^ t.val * (autocorr x t : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t ∈ Finset.univ.erase 0, |(autocorr x t : ℝ)| := by
          refine Finset.sum_congr rfl fun t _ => by simp [abs_mul]
  have hY0 : |(dftW x 0) ^ 2 - (n : ℝ)| = (n : ℝ) * |Yval x 0 - 1| := by
    calc |(dftW x 0) ^ 2 - (n : ℝ)|
        = |(n : ℝ) * (Yval x 0 - 1)| :=
          congrArg abs (by unfold Yval; field_simp [hn_pos.ne'])
      _ = (n : ℝ) * |Yval x 0 - 1| := by rw [abs_mul, abs_of_pos hn_pos]
  have hYhalf : |(dftW x (halfMod n)) ^ 2 - (n : ℝ)| = (n : ℝ) * |Yval x (halfMod n) - 1| := by
    calc |(dftW x (halfMod n)) ^ 2 - (n : ℝ)|
        = |(n : ℝ) * (Yval x (halfMod n) - 1)| :=
          congrArg abs (by unfold Yval; field_simp [hn_pos.ne'])
      _ = (n : ℝ) * |Yval x (halfMod n) - 1| := by rw [abs_mul, abs_of_pos hn_pos]
  have hmax : (n : ℝ) * max |Yval x 0 - 1| |Yval x (halfMod n) - 1| ≤
      ∑ t ∈ Finset.univ.erase 0, |(autocorr x t : ℝ)| := by
    rw [mul_max_of_nonneg _ _ hn_pos.le]
    rw [hY0] at hbound0
    rw [hYhalf] at hboundhalf
    exact max_le hbound0 hboundhalf
  rw [spectralVariance_eq_autocorr hx, one_div, inv_mul_eq_div, le_div_iff₀ hn_pos]
  nlinarith

theorem spectralVariance_ge_two_sum_of_dvd_four {n : ℕ} [NeZero n] {x : ZMod n → ℤ}
    (hx : IsSymSignVec x) (hdvd4 : 4 ∣ n) :
    2 * (|Yval x 0 - 1| + |Yval x (halfMod n) - 1|) ≤ spectralVariance x := by
  have h := spectralVariance_ge_four_max_of_dvd_four hx hdvd4
  have h1 : |Yval x 0 - 1| ≤ max |Yval x 0 - 1| |Yval x (halfMod n) - 1| := le_max_left _ _
  have h2 : |Yval x (halfMod n) - 1| ≤ max |Yval x 0 - 1| |Yval x (halfMod n) - 1| := le_max_right _ _
  linarith

end SpectralVariance

end CirculantInequality
