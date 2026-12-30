import CirculantInequality.Autocorrelation

/-!
# Odd Orders `n ≥ 5` and Symmetric Cyclic Difference-Set Parity Lemma

This file formalizes Section 4 (Lemma 4 and Proposition 5) of the paper:
- **Lemma 4 (`no_nontrivial_sym_autocorr_one_odd`)**: Using the involution `(a, b) ↦ (-b, -a)`
  on `S_t = {(a, b) ∈ D × D : a - b = t}`, no non-constant symmetric sign sequence of odd
  order `n > 5` has constant autocorrelation `R_t = 1` for all `t ≠ 0`; the unique solution
  is `n = 5` with `x = ±(1, -1, -1, -1, -1)`.
- **Proposition 5 (`odd_orders_ge_five`)**: For every odd `n ≥ 5` and every admissible `x`,
  `avgPhi x ≤ 0`, with equality iff `IsFiveExceptional x` (`n = 5`, `U = ±((2/5) J_5 - I_5)`),
  and strict inequality `avgPhi x < 0` for every odd `n ≥ 7`.
-/

namespace CirculantInequality

open scoped BigOperators

section InvolutionParity

/-- Any fixed-point-free involution on a finite set forces the set to have even cardinality. -/
private lemma even_card_of_fpf_invol {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α)
    (hmem : ∀ a ∈ s, f a ∈ s)
    (hinv : ∀ a ∈ s, f (f a) = a)
    (hfpf : ∀ a ∈ s, f a ≠ a) :
    Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    by_cases hne : s.Nonempty
    · rcases hne with ⟨a, ha⟩
      let b := f a
      have hb : b ∈ s := hmem a ha
      have hba : b ≠ a := hfpf a ha
      let s' := (s.erase a).erase b
      have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
      have hcard' : s'.card + 2 = m := by
        have h1 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
        have h2 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hb'
        omega
      have hmem' : ∀ x ∈ s', f x ∈ s' := by
        intro x hx
        have hx1 : x ≠ b ∧ x ∈ s.erase a := Finset.mem_erase.mp hx
        have hx2 : x ≠ a ∧ x ∈ s := Finset.mem_erase.mp hx1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hx2.2⟩⟩
        · intro hfx
          have h1 : x = a := by
            calc x = f (f x) := (hinv x hx2.2).symm
              _ = f b := by rw [hfx]
              _ = a := hinv a ha
          exact hx2.1 h1
        · intro hfx
          have h1 : x = b := by
            calc x = f (f x) := (hinv x hx2.2).symm
              _ = f a := by rw [hfx]
              _ = b := rfl
          exact hx1.1 h1
      have hinv' : ∀ x ∈ s', f (f x) = x := fun x hx =>
        hinv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      have hfpf' : ∀ x ∈ s', f x ≠ x := fun x hx =>
        hfpf x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      have hev' : Even s'.card := ih s'.card (by omega) s' hmem' hinv' hfpf' rfl
      rcases hev' with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      omega
    · rw [← hn, Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨0, by simp⟩

end InvolutionParity

section Lemma4

/-- Lemma 4: No nontrivial symmetric autocorrelation-1 sequence exists for odd `n > 5`. -/
theorem no_nontrivial_sym_autocorr_one_odd {n : ℕ} [NeZero n]
    (hodd : Odd n) (hn3 : 3 ≤ n) {x : ZMod n → ℤ}
    (hx : IsSymSignVec x)
    (hnc : ¬ ∀ k : ZMod n, x k = x 0)
    (hR : ∀ t : ZMod n, t ≠ 0 → autocorr x t = 1) :
    IsFiveExceptional x := by
  have h1ne0 : (1 : ZMod n) ≠ 0 := by
    intro h
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
    have hle : n ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  let D : Finset (ZMod n) := Finset.univ.filter (fun k => x k = -1)
  have hD_neg : ∀ k : ZMod n, -k ∈ D ↔ k ∈ D := by
    intro k
    simp [D, hx.2 k]
  let S : ZMod n → Finset (ZMod n × ZMod n) :=
    fun t => (D ×ˢ D).filter (fun p => p.1 - p.2 = t)
  -- Express R_t = n - 4|D| + 4|S_t|
  have hR_eq : ∀ t : ZMod n,
      autocorr x t = (n : ℤ) - 4 * (D.card : ℤ) + 4 * ((S t).card : ℤ) := by
    intro t
    have hx_ind : ∀ k : ZMod n, x k = 1 - 2 * (if k ∈ D then (1 : ℤ) else 0) := by
      intro k
      rcases hx.1 k with h | h
      · simp [D, h]
      · simp [D, h]
    have hprod : ∀ k : ZMod n,
        x k * x (k + t) =
          (1 : ℤ) - 2 * (if k ∈ D then (1 : ℤ) else 0)
            - 2 * (if k + t ∈ D then (1 : ℤ) else 0)
            + 4 * (if k ∈ D ∧ k + t ∈ D then (1 : ℤ) else 0) := by
      intro k
      rw [hx_ind k, hx_ind (k + t)]
      by_cases h1 : k ∈ D <;> by_cases h2 : k + t ∈ D <;> simp [h1, h2]
    unfold autocorr
    simp_rw [hprod]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
    have hsum1 : ∑ _k : ZMod n, (1 : ℤ) = (n : ℤ) := by simp [ZMod.card]
    have hsumD : ∑ k : ZMod n, (if k ∈ D then (1 : ℤ) else 0) = (D.card : ℤ) := by
      rw [Finset.sum_boole]
      simp
    have hsumDt : ∑ k : ZMod n, (if k + t ∈ D then (1 : ℤ) else 0) = (D.card : ℤ) := by
      have heq := Equiv.sum_comp (Equiv.addRight t)
        (fun k : ZMod n => if k ∈ D then (1 : ℤ) else 0)
      exact heq.trans hsumD
    have hcardS : (Finset.univ.filter (fun k : ZMod n => k ∈ D ∧ k + t ∈ D)).card = (S t).card := by
      refine Finset.card_bij (fun k _ => (k + t, k)) ?_ ?_ ?_
      · intro k hk
        rcases (Finset.mem_filter.mp hk).2 with ⟨hkD, hktD⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hktD, hkD⟩, by ring⟩
      · intro k₁ _ k₂ _ h
        exact congrArg Prod.snd h
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpDD, hsub⟩
        rcases Finset.mem_product.mp hpDD with ⟨hp1, hp2⟩
        refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2, ?_⟩, ?_⟩
        · have : p.2 + t = p.1 := by linear_combination -hsub
          rwa [this]
        · ext
          · dsimp; linear_combination -hsub
          · rfl
    have hsumBoth : ∑ k : ZMod n, (if k ∈ D ∧ k + t ∈ D then (1 : ℤ) else 0) = ((S t).card : ℤ) := by
      rw [Finset.sum_boole]
      exact_mod_cast hcardS
    rw [hsum1, hsumD, hsumDt, hsumBoth]
    ring
  -- Constancy of |S_t| for all t ≠ 0
  have hS_const : ∀ t₁ t₂ : ZMod n, t₁ ≠ 0 → t₂ ≠ 0 → (S t₁).card = (S t₂).card := by
    intro t₁ t₂ ht₁ ht₂
    have h1 := hR t₁ ht₁
    have h2 := hR t₂ ht₂
    rw [hR_eq t₁] at h1
    rw [hR_eq t₂] at h2
    omega
  -- Invertibility of 2 in ZMod n
  have hcop : Nat.Coprime 2 n := by
    rcases hodd with ⟨m, rfl⟩
    exact Nat.Coprime.symm (by simp)
  let u2 : (ZMod n)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu2 : (u2 : ZMod n) = 2 := ZMod.coe_unitOfCoprime 2 hcop
  let inv2 : ZMod n := (u2⁻¹ : ZMod n)
  have h2inv : (2 : ZMod n) * inv2 = 1 := by
    rw [← hu2]
    exact Units.mul_inv u2
  have hinv2 : inv2 * (2 : ZMod n) = 1 := by
    rw [← hu2]
    exact Units.inv_mul u2
  -- Involution τ(a, b) = (-b, -a) on S t gives |S t| % 2 = 1_{inv2 * t ∈ D}
  have hparity : ∀ t : ZMod n, (S t).card % 2 = if inv2 * t ∈ D then 1 else 0 := by
    intro t
    let τ : ZMod n × ZMod n → ZMod n × ZMod n := fun p => (-p.2, -p.1)
    let F : Finset (ZMod n × ZMod n) := (S t).filter (fun p => τ p = p)
    let N : Finset (ZMod n × ZMod n) := (S t).filter (fun p => ¬ τ p = p)
    have hcard_split : F.card + N.card = (S t).card :=
      Finset.card_filter_add_card_filter_not (s := S t) (p := fun p => τ p = p)
    have hτ_memS : ∀ p ∈ S t, τ p ∈ S t := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpDD, hsub⟩
      rcases Finset.mem_product.mp hpDD with ⟨hp1, hp2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hD_neg p.2).mpr hp2, (hD_neg p.1).mpr hp1⟩, ?_⟩
      dsimp [τ]
      linear_combination hsub
    have hτ_invol : ∀ p : ZMod n × ZMod n, τ (τ p) = p := by
      intro p; ext <;> simp [τ]
    have hN_even : Even N.card := by
      refine even_card_of_fpf_invol N τ ?_ (fun p _ => hτ_invol p) ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hne⟩
        refine Finset.mem_filter.mpr ⟨hτ_memS p hpS, ?_⟩
        intro hfix
        exact hne ((hτ_invol p).symm.trans hfix).symm
      · intro p hp
        exact (Finset.mem_filter.mp hp).2
    have hF_eq : F = if inv2 * t ∈ D then {(inv2 * t, -(inv2 * t))} else ∅ := by
      split_ifs with hmem
      · ext p
        simp only [F, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hpS, hfix⟩
          rcases Finset.mem_filter.mp hpS with ⟨_, hsub⟩
          have h2 : p.2 = -p.1 := by
            have hfst := congrArg Prod.fst hfix
            dsimp [τ] at hfst
            exact neg_eq_iff_eq_neg.mp hfst
          have h2a : 2 * p.1 = t := by
            rw [h2] at hsub
            linear_combination hsub
          have hp1 : p.1 = inv2 * t := by
            calc p.1 = 1 * p.1 := (one_mul _).symm
              _ = (inv2 * 2) * p.1 := by rw [hinv2]
              _ = inv2 * (2 * p.1) := by ring
              _ = inv2 * t := by rw [h2a]
          ext
          · exact hp1
          · rw [h2, hp1]
        · rintro rfl
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem, (hD_neg _).mpr hmem⟩, ?_⟩, ?_⟩
          · dsimp
            calc inv2 * t - -(inv2 * t) = (2 * inv2) * t := by ring
              _ = 1 * t := by rw [h2inv]
              _ = t := one_mul t
          · ext <;> simp [τ]
      · ext p
        simp only [F, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hpS hfix
        rcases Finset.mem_filter.mp hpS with ⟨hpDD, hsub⟩
        rcases Finset.mem_product.mp hpDD with ⟨hp1D, _⟩
        have h2 : p.2 = -p.1 := by
          have hfst := congrArg Prod.fst hfix
          dsimp [τ] at hfst
          exact neg_eq_iff_eq_neg.mp hfst
        have h2a : 2 * p.1 = t := by
          rw [h2] at hsub
          linear_combination hsub
        have hp1 : p.1 = inv2 * t := by
          calc p.1 = 1 * p.1 := (one_mul _).symm
            _ = (inv2 * 2) * p.1 := by rw [hinv2]
            _ = inv2 * (2 * p.1) := by ring
            _ = inv2 * t := by rw [h2a]
        exact hmem (hp1 ▸ hp1D)
    have hF_card : F.card = if inv2 * t ∈ D then 1 else 0 := by
      rw [hF_eq]
      split_ifs <;> simp
    rcases hN_even with ⟨j, hj⟩
    rw [← hcard_split, hF_card, hj]
    by_cases hmem : inv2 * t ∈ D <;> simp [hmem] <;> omega
  -- Therefore membership in D is constant on (ZMod n) \ {0}
  have hD_const : ∀ y : ZMod n, y ≠ 0 → (y ∈ D ↔ (1 : ZMod n) ∈ D) := by
    intro y hy
    have h2y_ne : 2 * y ≠ 0 := by
      intro h
      apply hy
      calc y = (inv2 * 2) * y := by rw [hinv2, one_mul]
        _ = inv2 * (2 * y) := by ring
        _ = 0 := by rw [h, mul_zero]
    have h21_ne : (2 : ZMod n) * 1 ≠ 0 := by
      intro h
      apply h1ne0
      calc (1 : ZMod n) = (inv2 * 2) * 1 := by rw [hinv2, one_mul]
        _ = inv2 * (2 * 1) := by ring
        _ = 0 := by rw [h, mul_zero]
    have hceq := hS_const (2 * y) (2 * 1) h2y_ne h21_ne
    have hp1 := hparity (2 * y)
    have hp2 := hparity (2 * 1)
    have hi1 : inv2 * (2 * y) = y := by rw [← mul_assoc, hinv2, one_mul]
    have hi2 : inv2 * (2 * 1) = 1 := by rw [← mul_assoc, hinv2, one_mul]
    rw [hi1] at hp1
    rw [hi2] at hp2
    rw [hceq] at hp1
    have hite : (if y ∈ D then (1 : ℕ) else 0) = if (1 : ZMod n) ∈ D then 1 else 0 := by omega
    by_cases h1 : y ∈ D <;> by_cases h2 : (1 : ZMod n) ∈ D <;> simp [h1, h2] at hite ⊢
  -- Hence x k = x 1 for all k ≠ 0
  have hx_const_nz : ∀ k : ZMod n, k ≠ 0 → x k = x 1 := by
    intro k hk
    have hiff := hD_const k hk
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
    rcases hx.1 k with h1 | h1 <;> rcases hx.1 1 with h2 | h2
    · rw [h1, h2]
    · exfalso; have := hiff.mpr h2; omega
    · exfalso; have := hiff.mp h1; omega
    · rw [h1, h2]
  -- Non-constancy forces x 0 ≠ x 1
  have hx0_ne_x1 : x 0 ≠ x 1 := by
    intro heq
    apply hnc
    intro k
    by_cases hk : k = 0
    · rw [hk]
    · rw [hx_const_nz k hk, heq]
  have hx0_mul_x1 : x 0 * x 1 = -1 := by
    rcases hx.1 0 with h0 | h0 <;> rcases hx.1 1 with h1 | h1 <;> simp [h0, h1] at hx0_ne_x1 ⊢
  -- Compute autocorr x 1 = n - 4
  have hneg1_ne0 : (-1 : ZMod n) ≠ 0 := neg_ne_zero.mpr h1ne0
  have hterm : ∀ k : ZMod n,
      x k * x (k + 1) = (1 : ℤ) - (if k = 0 then 2 else 0) - (if k = -1 then 2 else 0) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      simp [zero_add, hx0_mul_x1, show (0 : ZMod n) ≠ -1 from hneg1_ne0.symm]
    · by_cases hkm1 : k = -1
      · subst hkm1
        have hsum : (-1 : ZMod n) + 1 = 0 := neg_add_cancel 1
        rw [hsum, hx_const_nz (-1) hneg1_ne0, mul_comm, hx0_mul_x1]
        simp [hneg1_ne0]
      · have hk1_ne0 : k + 1 ≠ 0 := by
          intro h
          apply hkm1
          exact eq_neg_of_add_eq_zero_left h
        rw [hx_const_nz k hk0, hx_const_nz (k + 1) hk1_ne0, hx.1.mul_self 1]
        simp [hk0, hkm1]
  have hR1 : autocorr x 1 = (n : ℤ) - 4 := by
    unfold autocorr
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp [ZMod.card]
    ring
  have hn5 : n = 5 := by
    have := hR 1 h1ne0
    omega
  refine ⟨hn5, ?_⟩
  rcases hx.1 0 with h0 | h0
  · left
    have h1 : x 1 = -1 := by rcases hx.1 1 with h | h <;> [exact absurd (h0.trans h.symm) hx0_ne_x1; exact h]
    intro k
    split_ifs with hk
    · rw [hk, h0]
    · rw [hx_const_nz k hk, h1]
  · right
    have h1 : x 1 = 1 := by rcases hx.1 1 with h | h <;> [exact h; exact absurd (h0.trans h.symm) hx0_ne_x1]
    intro k
    split_ifs with hk
    · rw [hk, h0]
    · rw [hx_const_nz k hk, h1]

end Lemma4

section Proposition5

/-- An admissible symmetric sign vector of order `n ≥ 2` cannot be constant. -/
lemma isAdmissible_nonconstant {n : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    {x : ZMod n → ℤ} (hx : IsAdmissible x) :
    ¬ ∀ k : ZMod n, x k = x 0 := by
  intro hconst
  have h1ne0 : (1 : ZMod n) ≠ 0 := by
    intro h
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
    have hle : n ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  have hw1 : dftW x 1 = 0 := by
    unfold dftW
    simp_rw [hconst]
    rw [← Finset.mul_sum, sum_cos_two_pi_mul]
    simp [h1ne0]
  exact hx.2 1 hw1

/-- Exact DFT and `avgPhi = 0` for the exceptional `n = 5` pattern `U = ±((2/5) J_5 - I_5)`. -/
theorem five_exceptional_dft_and_avgPhi {n : ℕ} [NeZero n] {x : ZMod n → ℤ}
    (h5 : IsFiveExceptional x) :
    IsAdmissible x ∧
      (∀ r : ZMod n, (dftW x r) ^ 2 = qWeight n r) ∧
      avgPhi x = 0 := by
  rcases h5 with ⟨rfl, hpat | hpat⟩
  · have hsym : IsSymSignVec x := by
      refine ⟨fun k => ?_, fun k => ?_⟩
      · rw [hpat k]; split_ifs <;> simp
      · rw [hpat (-k), hpat k]; simp
    have hw : ∀ r : ZMod 5, dftW x r = if r = 0 then -3 else 2 := by
      intro r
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
    have hadm : IsAdmissible x := ⟨hsym, fun r => by rw [hw r]; split_ifs <;> norm_num⟩
    have hq : ∀ r : ZMod 5, (dftW x r) ^ 2 = qWeight 5 r := by
      intro r
      have hodd5 : Odd (5 : ℕ) := ⟨2, by omega⟩
      unfold qWeight
      simp only [specialCard_odd hodd5, two_mul_eq_zero_iff_odd hodd5, hw r]
      split_ifs <;> norm_num
    refine ⟨hadm, hq, ?_⟩
    rw [avgPhi_exact_reduction hadm]
    simp_rw [hq, sub_self, zero_div, Finset.sum_const_zero, mul_zero]
  · have hsym : IsSymSignVec x := by
      refine ⟨fun k => ?_, fun k => ?_⟩
      · rw [hpat k]; split_ifs <;> simp
      · rw [hpat (-k), hpat k]; simp
    have hw : ∀ r : ZMod 5, dftW x r = if r = 0 then 3 else -2 := by
      intro r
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
    have hadm : IsAdmissible x := ⟨hsym, fun r => by rw [hw r]; split_ifs <;> norm_num⟩
    have hq : ∀ r : ZMod 5, (dftW x r) ^ 2 = qWeight 5 r := by
      intro r
      have hodd5 : Odd (5 : ℕ) := ⟨2, by omega⟩
      unfold qWeight
      simp only [specialCard_odd hodd5, two_mul_eq_zero_iff_odd hodd5, hw r]
      split_ifs <;> norm_num
    refine ⟨hadm, hq, ?_⟩
    rw [avgPhi_exact_reduction hadm]
    simp_rw [hq, sub_self, zero_div, Finset.sum_const_zero, mul_zero]

/-- Exact tangent remainder `g_q(t) = (t - q)(√t - √q) / (√q √t)` from equation (8). -/
noncomputable def gOdd (q t : ℝ) : ℝ :=
  (t - q) * (Real.sqrt t - Real.sqrt q) / (Real.sqrt q * Real.sqrt t)

lemma gOdd_tangent {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    (t - q) / Real.sqrt t = (t - q) / Real.sqrt q - gOdd q t := by
  unfold gOdd
  have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp [hsq, hst]
  ring

lemma gOdd_eq_sq {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    gOdd q t = (t - q) ^ 2 / (Real.sqrt q * Real.sqrt t * (Real.sqrt t + Real.sqrt q)) := by
  unfold gOdd
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsum : 0 < Real.sqrt t + Real.sqrt q := add_pos hst hsq
  have hdiff : (Real.sqrt t - Real.sqrt q) * (Real.sqrt t + Real.sqrt q) = t - q := by
    nlinarith [Real.sq_sqrt hq.le, Real.sq_sqrt ht.le]
  field_simp [hsq.ne', hst.ne', hsum.ne']
  nlinarith [hdiff]

lemma gOdd_nonneg {q t : ℝ} (hq : 0 < q) (ht : 0 < t) : 0 ≤ gOdd q t := by
  rw [gOdd_eq_sq hq ht]
  positivity

lemma gOdd_eq_zero_iff {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    gOdd q t = 0 ↔ t = q := by
  rw [gOdd_eq_sq hq ht]
  have hden : 0 < Real.sqrt q * Real.sqrt t * (Real.sqrt t + Real.sqrt q) := by positivity
  rw [div_eq_zero_iff]
  simp [hden.ne', sub_eq_zero]

/-- `g_q(t)` is strictly increasing on `[q, ∞)`. -/
lemma gOdd_strictMonoOn {q : ℝ} (hq : 0 < q) : StrictMonoOn (gOdd q) (Set.Ici q) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le hq ht₁
  have ht₂_pos : 0 < t₂ := lt_trans ht₁_pos hlt
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  let s₁ := Real.sqrt t₁ / Real.sqrt q
  let s₂ := Real.sqrt t₂ / Real.sqrt q
  have hs₁_ge : 1 ≤ s₁ := by
    unfold s₁
    rw [one_le_div hsq]
    exact Real.sqrt_le_sqrt ht₁
  have hs₁_lt : s₁ < s₂ := by
    unfold s₁ s₂
    exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt ht₁_pos.le hlt) hsq
  have hs₁_pos : 0 < s₁ := by linarith
  have hs₂_pos : 0 < s₂ := by linarith
  have hrepr : ∀ t : ℝ, 0 < t →
      gOdd q t = Real.sqrt q * ((Real.sqrt t / Real.sqrt q) ^ 2 - (Real.sqrt t / Real.sqrt q) - 1 +
        1 / (Real.sqrt t / Real.sqrt q)) := by
    intro t ht
    unfold gOdd
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
    field_simp [hsq.ne', hst.ne']
    nlinarith [hqt, hqq]
  rw [hrepr t₁ ht₁_pos, hrepr t₂ ht₂_pos]
  change Real.sqrt q * (s₁ ^ 2 - s₁ - 1 + 1 / s₁) < Real.sqrt q * (s₂ ^ 2 - s₂ - 1 + 1 / s₂)
  refine mul_lt_mul_of_pos_left ?_ hsq
  have hdiff :
      (s₂ ^ 2 - s₂ - 1 + 1 / s₂) - (s₁ ^ 2 - s₁ - 1 + 1 / s₁) =
        (s₂ - s₁) * (s₁ + s₂ - 1 - 1 / (s₁ * s₂)) := by
    field_simp [hs₁_pos.ne', hs₂_pos.ne']
    ring
  have hprod : 1 < s₁ * s₂ := by nlinarith
  have hinv : 1 / (s₁ * s₂) < 1 := (div_lt_one (by positivity)).mpr hprod
  have hpos : 0 < (s₂ - s₁) * (s₁ + s₂ - 1 - 1 / (s₁ * s₂)) :=
    mul_pos (by linarith) (by linarith)
  linarith

lemma gOdd_four_mul {q : ℝ} (hq : 0 < q) : gOdd q (4 * q) = (3 / 2) * Real.sqrt q := by
  rw [gOdd_eq_sq hq (by linarith)]
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have h4 : Real.sqrt (4 * q) = 2 * Real.sqrt q := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [h4]
  have hqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  field_simp [hsq.ne']
  nlinarith [hqq]

lemma gOdd_ge_of_le_four_mul {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (hle : t ≤ 4 * q) :
    (t - q) ^ 2 / (6 * q * Real.sqrt q) ≤ gOdd q t := by
  rw [gOdd_eq_sq hq ht]
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hst_le : Real.sqrt t ≤ 2 * Real.sqrt q := by
    have h4 : Real.sqrt (4 * q) = 2 * Real.sqrt q := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact h4 ▸ Real.sqrt_le_sqrt hle
  have hden_le : Real.sqrt q * Real.sqrt t * (Real.sqrt t + Real.sqrt q) ≤ 6 * q * Real.sqrt q := by
    have hqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
    have h1 : Real.sqrt t * (Real.sqrt t + Real.sqrt q) ≤ 6 * q := by nlinarith [hsq, hst, hst_le, hqq]
    have h2 : Real.sqrt q * (Real.sqrt t * (Real.sqrt t + Real.sqrt q)) ≤ Real.sqrt q * (6 * q) :=
      mul_le_mul_of_nonneg_left h1 hsq.le
    linarith
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le

/-- Proposition 5 (Odd Orders `n ≥ 5`):
    `avgPhi x ≤ 0`, with equality iff `IsFiveExceptional x`, and strict `< 0` for all odd `n ≥ 7`. -/
theorem odd_orders_ge_five {n : ℕ} [NeZero n]
    (hodd : Odd n) (hn5 : 5 ≤ n) {x : ZMod n → ℤ} (hx : IsAdmissible x) :
    avgPhi x ≤ 0 ∧ (avgPhi x = 0 ↔ IsFiveExceptional x) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hn5R : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  let Q : ℝ := 2 * (n : ℝ) - 1
  let q : ℝ := (n : ℝ) - 1
  let T : ℝ := (dftW x 0) ^ 2
  let D : ℝ := Q - T
  let G_odd : ℝ := ∑ j ∈ Finset.univ.erase (0 : ZMod n), gOdd q ((dftW x j) ^ 2)
  have hq_pos : 0 < q := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hT_pos : 0 < T := sq_pos_of_ne_zero (hx.2 0)
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hsQ_pos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ_pos
  have hsT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hqWeight_odd : ∀ r : ZMod n, qWeight n r = if r = 0 then Q else q := by
    intro r
    unfold qWeight
    simp only [specialCard_odd hodd, two_mul_eq_zero_iff_odd hodd, Q, q]
    simp
  have hGodd_nonneg : 0 ≤ G_odd :=
    Finset.sum_nonneg fun j _ => gOdd_nonneg hq_pos (sq_pos_of_ne_zero (hx.2 j))
  -- Sum of (w_j^2 - q) over j ≠ 0 equals D = Q - T
  have hsum_diff : ∑ j ∈ Finset.univ.erase (0 : ZMod n), ((dftW x j) ^ 2 - q) = D := by
    have hparseval := dftW_parseval hx.1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))] at hparseval
    have hcard : (Finset.univ.erase (0 : ZMod n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast]
    dsimp only [D, Q, q, T]
    nlinarith [hparseval]
  -- Master identity (9): n * avgPhi x = D * (1 / √q - 1 / √T) - G_odd
  have hmaster : (n : ℝ) * avgPhi x = D * (1 / Real.sqrt q - 1 / Real.sqrt T) - G_odd := by
    rw [avgPhi_exact_reduction hx]
    have hcancel : (n : ℝ) * ((1 / (n : ℝ)) *
        ∑ r : ZMod n, ((dftW x r) ^ 2 - qWeight n r) / |dftW x r|) =
        ∑ r : ZMod n, ((dftW x r) ^ 2 - qWeight n r) / |dftW x r| := by
      field_simp [hn_pos.ne']
    rw [hcancel, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))]
    rw [hqWeight_odd 0]
    simp only [↓reduceIte]
    have h0 : (T - Q) / |dftW x 0| = (T - Q) / Real.sqrt T := by
      simp [T, Real.sqrt_sq_eq_abs]
    change (T - Q) / |dftW x 0| +
        ∑ j ∈ Finset.univ.erase (0 : ZMod n), ((dftW x j) ^ 2 - qWeight n j) / |dftW x j| = _
    rw [h0]
    have hrest : ∑ j ∈ Finset.univ.erase (0 : ZMod n),
        ((dftW x j) ^ 2 - qWeight n j) / |dftW x j| = D / Real.sqrt q - G_odd := by
      have hterm : ∀ j ∈ Finset.univ.erase (0 : ZMod n),
          ((dftW x j) ^ 2 - qWeight n j) / |dftW x j| =
            ((dftW x j) ^ 2 - q) / Real.sqrt q - gOdd q ((dftW x j) ^ 2) := by
        intro j hj
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        rw [hqWeight_odd j]
        simp only [hj0, ↓reduceIte, ← Real.sqrt_sq_eq_abs]
        exact gOdd_tangent hq_pos (sq_pos_of_ne_zero (hx.2 j))
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hdiv : ∑ j ∈ Finset.univ.erase (0 : ZMod n), ((dftW x j) ^ 2 - q) / Real.sqrt q =
          D / Real.sqrt q := by
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, hsum_diff]
      rw [hdiv]
    rw [hrest]
    dsimp only [D]
    ring
  -- Helper: if n * avgPhi x < 0, we immediately conclude avgPhi x ≤ 0 and avgPhi x ≠ 0
  -- First prove n * avgPhi x ≤ 0 and characterize equality
  have hmain_le_and_eq :
      (n : ℝ) * avgPhi x ≤ 0 ∧ ((n : ℝ) * avgPhi x = 0 ↔ IsFiveExceptional x) := by
    by_cases hTQ : T ≤ q ∨ Q ≤ T
    · -- Case A: T ≤ q or T ≥ Q
      have hfirst : D * (1 / Real.sqrt q - 1 / Real.sqrt T) ≤ 0 := by
        rcases hTQ with hle | hge
        · have hDpos : 0 < D := by dsimp [D, Q, q]; linarith
          have hinv : 1 / Real.sqrt q ≤ 1 / Real.sqrt T :=
            one_div_le_one_div_of_le hsT_pos (Real.sqrt_le_sqrt hle)
          nlinarith
        · have hDle : D ≤ 0 := by dsimp [D]; linarith
          have hqltT : q < T := by dsimp [Q, q] at hge ⊢; linarith
          have hinv : 1 / Real.sqrt T < 1 / Real.sqrt q :=
            one_div_lt_one_div_of_lt hsq_pos (Real.sqrt_lt_sqrt hq_pos.le hqltT)
          nlinarith
      have hle0 : (n : ℝ) * avgPhi x ≤ 0 := by linarith [hmaster]
      refine ⟨hle0, ?_⟩
      constructor
      · intro heq0
        have hG0 : G_odd = 0 := by linarith [hmaster]
        have hall_q : ∀ j : ZMod n, j ≠ 0 → (dftW x j) ^ 2 = q := by
          intro j hj
          have hj_mem : j ∈ Finset.univ.erase (0 : ZMod n) := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
          have hg0 : gOdd q ((dftW x j) ^ 2) = 0 := by
            have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
              gOdd_nonneg hq_pos (sq_pos_of_ne_zero (hx.2 i))).mp hG0 j hj_mem
            exact this
          exact (gOdd_eq_zero_iff hq_pos (sq_pos_of_ne_zero (hx.2 j))).mp hg0
        have hT_eq_Q : T = Q := by
          have hsum0 : ∑ j ∈ Finset.univ.erase (0 : ZMod n), ((dftW x j) ^ 2 - q) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [hall_q j (Finset.mem_erase.mp hj).1, sub_self]
          linarith [hsum_diff]
        have hw_all : ∀ j : ZMod n, (dftW x j) ^ 2 = q + if j = 0 then (n : ℝ) else 0 := by
          intro j
          by_cases hj : j = 0
          · subst hj
            dsimp [T, Q, q] at hT_eq_Q ⊢
            simp; linarith
          · rw [hall_q j hj]; simp [hj]
        have hR1 : ∀ t : ZMod n, t ≠ 0 → autocorr x t = 1 := by
          intro t ht
          have hinv := inverse_dft_autocorr hx.1.2 t
          simp_rw [hw_all, add_mul, Finset.sum_add_distrib] at hinv
          rw [← Finset.mul_sum, sum_cos_two_pi_mul] at hinv
          have h2 : ∑ j : ZMod n, (if j = 0 then (n : ℝ) else 0) *
              Real.cos (2 * Real.pi * (j.val : ℝ) * (t.val : ℝ) / (n : ℝ)) = (n : ℝ) := by
            simp
          rw [h2, ite_eq_right_iff.mpr (fun h => absurd h ht)] at hinv
          have hR_real : (autocorr x t : ℝ) = 1 := by
            rw [hinv]
            field_simp [hn_pos.ne']
            ring
          exact_mod_cast hR_real
        exact no_nontrivial_sym_autocorr_one_odd hodd (by omega) hx.1
          (isAdmissible_nonconstant (by omega) hx) hR1
      · intro h5
        rw [(five_exceptional_dft_and_avgPhi h5).2.2, mul_zero]
    · -- Case B: q < T < Q; we prove strict inequality n * avgPhi x < 0
      push Not at hTQ
      rcases hTQ with ⟨hqltT, hTltQ⟩
      have hD_pos : 0 < D := by dsimp [D]; linarith
      have hD_lt_n : D < (n : ℝ) := by dsimp [D, Q, q]; linarith
      have hstrict : (n : ℝ) * avgPhi x < 0 := by
        -- Useful bound: 1 - √(q/Q) ≤ 1/3 for n ≥ 5, and < 1/3 for n ≥ 7
        have hratio_ge : (4 : ℝ) / 9 ≤ q / Q := by
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 9) hQ_pos]
          dsimp [Q, q]; linarith
        have hsqrt_ge : (2 : ℝ) / 3 ≤ Real.sqrt (q / Q) := by
          have h49 : Real.sqrt ((4 : ℝ) / 9) = 2 / 3 := by
            rw [show ((4 : ℝ) / 9) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          exact h49 ▸ Real.sqrt_le_sqrt hratio_ge
        have hsqrt_div : Real.sqrt (q / Q) = Real.sqrt q / Real.sqrt Q :=
          Real.sqrt_div hq_pos.le Q
        have hfirst_lt_Q : D * (1 / Real.sqrt q - 1 / Real.sqrt T) <
            D * (1 / Real.sqrt q - 1 / Real.sqrt Q) := by
          refine mul_lt_mul_of_pos_left ?_ hD_pos
          have : 1 / Real.sqrt Q < 1 / Real.sqrt T :=
            one_div_lt_one_div_of_lt hsT_pos (Real.sqrt_lt_sqrt hT_pos.le hTltQ)
          linarith
        have hQ_rewrite : 1 / Real.sqrt q - 1 / Real.sqrt Q =
            (1 / Real.sqrt q) * (1 - Real.sqrt (q / Q)) := by
          rw [hsqrt_div]
          field_simp [hsq_pos.ne', hsQ_pos.ne']
        by_cases hlarge : ∃ j ∈ Finset.univ.erase (0 : ZMod n), 4 * q < (dftW x j) ^ 2
        · -- Subcase B1: Large coordinate (w_j^2 > 4q for some j ≠ 0)
          rcases hlarge with ⟨j₀, hj₀, hj₀_gt⟩
          have hG_gt : (3 / 2) * Real.sqrt q < G_odd := by
            have hsingle : gOdd q (4 * q) < gOdd q ((dftW x j₀) ^ 2) :=
              gOdd_strictMonoOn hq_pos (Set.mem_Ici.mpr (by linarith))
                (Set.mem_Ici.mpr (by linarith)) hj₀_gt
            have hle_sum : gOdd q ((dftW x j₀) ^ 2) ≤ G_odd :=
              Finset.single_le_sum (fun j _ => gOdd_nonneg hq_pos (sq_pos_of_ne_zero (hx.2 j))) hj₀
            rw [gOdd_four_mul hq_pos] at hsingle
            linarith
          have hn_over_q : (n : ℝ) / q ≤ 5 / 4 := by
            rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 4)]
            dsimp [q]; linarith
          have hfirst_bound : D * (1 / Real.sqrt q - 1 / Real.sqrt T) < (5 / 12) * Real.sqrt q := by
            have h1 : D * (1 / Real.sqrt q - 1 / Real.sqrt Q) <
                (n : ℝ) * (1 / Real.sqrt q - 1 / Real.sqrt Q) := by
              refine mul_lt_mul_of_pos_right hD_lt_n ?_
              rw [hQ_rewrite]
              have hlt1 : Real.sqrt (q / Q) < 1 := by
                rw [hsqrt_div, div_lt_one hsQ_pos]
                exact Real.sqrt_lt_sqrt hq_pos.le (by dsimp [Q, q]; linarith)
              exact mul_pos (one_div_pos.mpr hsq_pos) (by linarith)
            have h2 : (n : ℝ) * (1 / Real.sqrt q - 1 / Real.sqrt Q) =
                Real.sqrt q * ((n : ℝ) / q) * (1 - Real.sqrt (q / Q)) := by
              rw [hQ_rewrite]
              have hqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq_pos.le
              field_simp [hsq_pos.ne', hq_pos.ne']
              nlinarith [hqq]
            have h3 : Real.sqrt q * ((n : ℝ) / q) * (1 - Real.sqrt (q / Q)) ≤
                Real.sqrt q * (5 / 4) * (1 / 3) := by
              have h1m : 0 ≤ 1 - Real.sqrt (q / Q) := by
                rw [hsqrt_div]
                have : Real.sqrt q / Real.sqrt Q ≤ 1 :=
                  (div_le_one hsQ_pos).mpr (Real.sqrt_le_sqrt (by dsimp [Q, q]; linarith))
                linarith
              have hleft : Real.sqrt q * ((n : ℝ) / q) ≤ Real.sqrt q * (5 / 4) :=
                mul_le_mul_of_nonneg_left hn_over_q hsq_pos.le
              exact mul_le_mul hleft (by linarith) h1m (by positivity)
            linarith
          linarith [hmaster]
        · -- Subcase B2: Bounded coordinates (w_j^2 ≤ 4q for all j ≠ 0)
          push Not at hlarge
          let W : ℝ := ∑ j ∈ Finset.univ.erase (0 : ZMod n), ((dftW x j) ^ 2 - q) ^ 2
          have hG_ge_W : W / (6 * q * Real.sqrt q) ≤ G_odd := by
            dsimp only [W, G_odd]
            simp only [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_le_sum fun j hj => ?_
            rw [← div_eq_mul_inv]
            exact gOdd_ge_of_le_four_mul hq_pos (sq_pos_of_ne_zero (hx.2 j)) (hlarge j hj)
          -- Parseval for d_t = R_t - 1 (t ≠ 0), d_0 = 0
          let d : ZMod n → ℤ := fun t => if t = 0 then 0 else autocorr x t - 1
          have hd_dft : ∀ j : ZMod n,
              (((dftW x j) ^ 2 - qWeight n j : ℝ) : ℂ) =
                ∑ t : ZMod n, ((d t : ℝ) : ℂ) * charZMod n (j * t) := by
            intro j
            have hwk := wiener_khinchin_complex hx.1.2 j
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))] at hwk
            rw [autocorr_zero hx.1.1, mul_zero, charZMod_zero, mul_one] at hwk
            have hsum_char := sum_charZMod n j
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))] at hsum_char
            rw [zero_mul, charZMod_zero] at hsum_char
            have hsum_char' : ∑ t ∈ Finset.univ.erase (0 : ZMod n), charZMod n (j * t) =
                (if j = 0 then (n : ℂ) else 0) - 1 := by
              have hcomm : ∑ t ∈ Finset.univ.erase (0 : ZMod n), charZMod n (j * t) =
                  ∑ t ∈ Finset.univ.erase (0 : ZMod n), charZMod n (t * j) :=
                Finset.sum_congr rfl fun t _ => by rw [mul_comm]
              rw [hcomm]
              linear_combination hsum_char
            have hsum_d : ∑ t : ZMod n, ((d t : ℝ) : ℂ) * charZMod n (j * t) =
                ∑ t ∈ Finset.univ.erase (0 : ZMod n),
                  ((autocorr x t : ℂ) - 1) * charZMod n (j * t) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))]
              simp only [d, ↓reduceIte, Int.cast_zero, Complex.ofReal_zero, zero_mul, zero_add]
              refine Finset.sum_congr rfl fun t ht => ?_
              have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
              simp [ht0]
            rw [hsum_d]
            simp_rw [sub_mul, one_mul]
            rw [Finset.sum_sub_distrib, hsum_char']
            rw [hqWeight_odd j]
            split_ifs with hj0
            · subst hj0
              simp only [Complex.ofReal_sub, Complex.ofReal_pow, Q, Complex.ofReal_mul,
                Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_one]
              linear_combination hwk
            · simp only [Complex.ofReal_sub, Complex.ofReal_pow, q, Complex.ofReal_natCast,
                Complex.ofReal_one]
              linear_combination hwk
          have hparseval_d := dft_parseval_real (fun t => (d t : ℝ))
            (fun j => (dftW x j) ^ 2 - qWeight n j) hd_dft
          have hW_plus_D2 : W + D ^ 2 = (n : ℝ) * ∑ t ∈ Finset.univ.erase (0 : ZMod n), (d t : ℝ) ^ 2 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))] at hparseval_d
            have hlhs0 : ((dftW x 0) ^ 2 - qWeight n 0) ^ 2 = D ^ 2 := by
              rw [hqWeight_odd 0]; simp only [↓reduceIte]
              dsimp [D, T]; ring
            have hlhs_rest : ∑ j ∈ Finset.univ.erase (0 : ZMod n), ((dftW x j) ^ 2 - qWeight n j) ^ 2 = W := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
              rw [hqWeight_odd j]; simp only [hj0, ↓reduceIte]
            have hrhs : ∑ t : ZMod n, (d t : ℝ) ^ 2 =
                ∑ t ∈ Finset.univ.erase (0 : ZMod n), (d t : ℝ) ^ 2 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))]
              simp [d]
            rw [hlhs0, hlhs_rest, hrhs] at hparseval_d
            linarith
          have hsum_d_eq : ∑ t ∈ Finset.univ.erase (0 : ZMod n), (d t : ℝ) = -D := by
            have h0 := congrArg Complex.re (hd_dft 0)
            rw [Complex.ofReal_re, Complex.re_sum] at h0
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))] at h0
            simp only [d, ↓reduceIte, Int.cast_zero, Complex.ofReal_zero, zero_mul,
              Complex.zero_re, zero_add] at h0
            have hre_rest : ∑ t ∈ Finset.univ.erase (0 : ZMod n),
                (((if t = 0 then (0 : ℤ) else autocorr x t - 1 : ℤ) : ℝ) *
                  charZMod n 0).re =
                ∑ t ∈ Finset.univ.erase (0 : ZMod n), (d t : ℝ) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              simp [d, charZMod_zero]
            rw [hre_rest, hqWeight_odd 0] at h0
            simp only [↓reduceIte] at h0
            dsimp [D, T]
            linarith
          -- Split on n % 4 = 1 vs n % 4 = 3 (since n is odd)
          have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by
            rcases hodd with ⟨m, rfl⟩
            omega
          rcases hmod4 with h1mod4 | h3mod4
          · -- Subcase n ≡ 1 (mod 4), n ≥ 5
            have hd_sq_ge : 4 * D ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod n), (d t : ℝ) ^ 2 := by
              have h4abs : 4 * ∑ t ∈ Finset.univ.erase (0 : ZMod n), |(d t : ℝ)| ≤
                  ∑ t ∈ Finset.univ.erase (0 : ZMod n), (d t : ℝ) ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun t ht => ?_
                have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
                have hd4 : (4 : ℤ) ∣ d t := by
                  simp only [d, ht0, ↓reduceIte]
                  rcases autocorr_sub_dvd_four hx.1.1 t with ⟨k, hk⟩
                  refine ⟨k + (n / 4 : ℕ), ?_⟩
                  omega
                rcases hd4 with ⟨z, hz⟩
                have hdt : (d t : ℝ) = 4 * (z : ℝ) := by exact_mod_cast hz
                rw [hdt, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
                have hz_le : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
                  have habsZ : |z| ≤ z ^ 2 := by
                    rcases eq_or_ne z 0 with rfl | hne
                    · simp
                    · have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hne
                      have h2 : |z| * 1 ≤ |z| * |z| := Int.mul_le_mul_of_nonneg_left h1 (abs_nonneg z)
                      simpa [sq, sq_abs] using h2
                  exact_mod_cast habsZ
                nlinarith
              have habs_sum : D ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod n), |(d t : ℝ)| := by
                calc D = |-D| := by rw [abs_neg, abs_of_pos hD_pos]
                  _ = |∑ t ∈ Finset.univ.erase (0 : ZMod n), (d t : ℝ)| := by rw [hsum_d_eq]
                  _ ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod n), |(d t : ℝ)| :=
                    Finset.abs_sum_le_sum_abs _ _
              linarith
            have hW_gt : 3 * (n : ℝ) * D < W := by
              have hmul := mul_le_mul_of_nonneg_left hd_sq_ge hn_pos.le
              have hD2 : D ^ 2 < (n : ℝ) * D := by
                have := mul_lt_mul_of_pos_right hD_lt_n hD_pos
                linarith [sq D]
              linarith [hW_plus_D2, hmul, hD2]
            have hG_gt : (D / Real.sqrt q) * ((n : ℝ) / (2 * q)) < G_odd := by
              have hstep : (3 * (n : ℝ) * D) / (6 * q * Real.sqrt q) < W / (6 * q * Real.sqrt q) :=
                div_lt_div_of_pos_right hW_gt (by positivity)
              have hsimp : (3 * (n : ℝ) * D) / (6 * q * Real.sqrt q) =
                  (D / Real.sqrt q) * ((n : ℝ) / (2 * q)) := by
                field_simp [hq_pos.ne', hsq_pos.ne']
                ring
              linarith
            have hhalf_lt : 1 - Real.sqrt (q / Q) < (n : ℝ) / (2 * q) := by
              have hqQ_gt : (1 : ℝ) / 4 < q / Q := by
                rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hQ_pos]
                dsimp [Q, q]; linarith
              have hsqrt_gt : (1 : ℝ) / 2 < Real.sqrt (q / Q) := by
                have h14 : Real.sqrt ((1 : ℝ) / 4) = 1 / 2 := by
                  rw [show ((1 : ℝ) / 4) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                exact h14 ▸ Real.sqrt_lt_sqrt (by norm_num) hqQ_gt
              have hnq_gt : (1 : ℝ) / 2 < (n : ℝ) / (2 * q) := by
                rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith)]
                dsimp [q]; linarith
              linarith
            have hcmp : D * (1 / Real.sqrt q - 1 / Real.sqrt Q) <
                (D / Real.sqrt q) * ((n : ℝ) / (2 * q)) := by
              rw [hQ_rewrite]
              have : D * (1 / Real.sqrt q * (1 - Real.sqrt (q / Q))) =
                  (D / Real.sqrt q) * (1 - Real.sqrt (q / Q)) := by ring
              rw [this]
              exact mul_lt_mul_of_pos_left hhalf_lt (div_pos hD_pos hsq_pos)
            linarith [hmaster]
          · -- Subcase n ≡ 3 (mod 4), so n ≥ 7
            have hn7 : 7 ≤ n := by omega
            have hn7R : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
            have hd_sq_ge : 4 * q ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod n), (d t : ℝ) ^ 2 := by
              have hterm_ge : ∀ t ∈ Finset.univ.erase (0 : ZMod n), (4 : ℝ) ≤ (d t : ℝ) ^ 2 := by
                intro t ht
                have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
                have hgeZ : (4 : ℤ) ≤ (d t) ^ 2 := by
                  simp only [d, ht0, ↓reduceIte]
                  rcases autocorr_sub_dvd_four hx.1.1 t with ⟨k, hk⟩
                  have hd_eq : autocorr x t - 1 = 2 * (2 * k + 2 * ((n / 4 : ℕ) : ℤ) + 1) := by omega
                  have hodd_f : 2 * k + 2 * ((n / 4 : ℕ) : ℤ) + 1 ≠ 0 := by omega
                  have hsq1 : (1 : ℤ) ≤ (2 * k + 2 * ((n / 4 : ℕ) : ℤ) + 1) ^ 2 := by
                    have hne := pow_ne_zero 2 hodd_f
                    have hnn := sq_nonneg (2 * k + 2 * ((n / 4 : ℕ) : ℤ) + 1)
                    omega
                  rw [hd_eq, mul_pow]
                  nlinarith
                exact_mod_cast hgeZ
              have hsum := Finset.sum_le_sum hterm_ge
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
              have hcast : ((n - 1 : ℕ) : ℝ) = q := by
                dsimp [q]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
              rw [hcast] at hsum
              linarith
            have hW_gt : (n : ℝ) * (3 * (n : ℝ) - 4) < W := by
              have hmul : (n : ℝ) * (4 * q) ≤ (n : ℝ) * ∑ t ∈ Finset.univ.erase (0 : ZMod n), (d t : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hd_sq_ge hn_pos.le
              have hD2 : D ^ 2 < (n : ℝ) ^ 2 := by
                have h1 : D * D < (n : ℝ) * D := mul_lt_mul_of_pos_right hD_lt_n hD_pos
                have h2 : (n : ℝ) * D < (n : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_left hD_lt_n hn_pos
                have : D * D < (n : ℝ) * (n : ℝ) := lt_trans h1 h2
                simpa [sq] using this
              have halg : (n : ℝ) * (3 * (n : ℝ) - 4) = (n : ℝ) * (4 * q) - (n : ℝ) ^ 2 := by
                dsimp [q]; ring
              linarith [hW_plus_D2, hmul, hD2, halg]
            have hG_gt : ((n : ℝ) / Real.sqrt q) * ((3 * (n : ℝ) - 4) / (6 * q)) < G_odd := by
              have hstep : ((n : ℝ) * (3 * (n : ℝ) - 4)) / (6 * q * Real.sqrt q) <
                  W / (6 * q * Real.sqrt q) :=
                div_lt_div_of_pos_right hW_gt (by positivity)
              have hsimp : ((n : ℝ) * (3 * (n : ℝ) - 4)) / (6 * q * Real.sqrt q) =
                  ((n : ℝ) / Real.sqrt q) * ((3 * (n : ℝ) - 4) / (6 * q)) := by
                field_simp [hq_pos.ne', hsq_pos.ne']
              linarith
            have h3n4_gt : (1 : ℝ) / 3 < (3 * (n : ℝ) - 4) / (6 * q) := by
              rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by linarith)]
              dsimp [q]; linarith
            have hratio_gt : (4 : ℝ) / 9 < q / Q := by
              rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 9) hQ_pos]
              dsimp [Q, q]; linarith
            have hsqrt_gt : (2 : ℝ) / 3 < Real.sqrt (q / Q) := by
              have h49 : Real.sqrt ((4 : ℝ) / 9) = 2 / 3 := by
                rw [show ((4 : ℝ) / 9) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              exact h49 ▸ Real.sqrt_lt_sqrt (by norm_num) hratio_gt
            have h1m_pos : 0 < 1 - Real.sqrt (q / Q) := by
              rw [hsqrt_div]
              have : Real.sqrt q / Real.sqrt Q < 1 :=
                (div_lt_one hsQ_pos).mpr (Real.sqrt_lt_sqrt hq_pos.le (by dsimp [Q, q]; linarith))
              linarith
            have hcmp : D * (1 / Real.sqrt q - 1 / Real.sqrt Q) <
                ((n : ℝ) / Real.sqrt q) * ((3 * (n : ℝ) - 4) / (6 * q)) := by
              rw [hQ_rewrite]
              calc D * (1 / Real.sqrt q * (1 - Real.sqrt (q / Q)))
                  < (n : ℝ) * (1 / Real.sqrt q * (1 - Real.sqrt (q / Q))) :=
                    mul_lt_mul_of_pos_right hD_lt_n (mul_pos (one_div_pos.mpr hsq_pos) h1m_pos)
                _ = ((n : ℝ) / Real.sqrt q) * (1 - Real.sqrt (q / Q)) := by ring
                _ < ((n : ℝ) / Real.sqrt q) * ((3 * (n : ℝ) - 4) / (6 * q)) :=
                    mul_lt_mul_of_pos_left (by linarith) (div_pos hn_pos hsq_pos)
            linarith [hmaster]
      refine ⟨hstrict.le, ?_⟩
      constructor
      · intro heq0; exact absurd heq0 hstrict.ne
      · intro h5
        have hzero : avgPhi x = 0 := (five_exceptional_dft_and_avgPhi h5).2.2
        rw [hzero, mul_zero] at hstrict
        exact absurd hstrict (lt_irrefl 0)
  constructor
  · exact nonpos_of_mul_nonpos_right hmain_le_and_eq.1 hn_pos
  · rw [← hmain_le_and_eq.2]
    exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.mp h).resolve_left hn_pos.ne'⟩

/-- Strict inequality for all odd `n ≥ 7`. -/
theorem odd_orders_ge_seven_strict {n : ℕ} [NeZero n]
    (hodd : Odd n) (hn7 : 7 ≤ n) {x : ZMod n → ℤ} (hx : IsAdmissible x) :
    avgPhi x < 0 := by
  have ⟨hle, heq⟩ := odd_orders_ge_five hodd (by omega) hx
  refine lt_of_le_of_ne hle ?_
  intro h0
  have h5 := heq.mp h0
  have : n = 5 := h5.1
  omega

end Proposition5

end CirculantInequality
