import Cyclotomic31.CombinatorialMap
import Cyclotomic31.SignedProjection
import Cyclotomic31.PentagonalPrism
import Cyclotomic31.Data
import Cyclotomic31.MapCheck
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Exact Combinatorial Genus Bounds, Excess Identities, and Explicit Genus-14 Witness for `C₃₁`

Formalizes the core theorems of the paper on `C₃₁ = Cay(ℤ/31ℤ, S)` with
`S = {1, 2, 4, 8, 15, 16, 23, 27, 29, 30} = ⟨-2⟩` (`V = 31`, `E = 155`, `|D| = 310`):
1. **Connectivity & Euler Lower Bound (`c31_connected`, `c31_euler_lower_bound`)**:
   `C₃₁` is connected, and for EVERY orientable rotation system `R`, `F(R) ≤ 102`,
   `2 * R.genus = 126 - R.faceCount`, `24 ≤ R.twoGenus`, and `12 ≤ R.genus`.
2. **Excess Identities (`c31_excess_identities`)** (Eq. 5–6):
   `∑ (L - 3) f_L + 3F = 310`, `∑ (L - 4) f_L + 4F = 310 + f_3`,
   `4 * R.faceCount ≤ 310 + R.faceCountOfLen 3`, so
   `R.faceCount ≥ 102 → R.faceCountOfLen 3 ≥ 98` and
   `R.faceCount = 100 → R.faceCountOfLen 3 ≥ 90`.
3. **Symmetry–Asymmetry Paradox (`c31_z31_invariant_no_triangles`)**:
   Every directed triangle in `C₃₁` is step-isosceles; no `ℤ/31ℤ`-translation-invariant
   rotation system admits any triangular face, forcing `F(R) ≤ 76` and `g(R) ≥ 25`.
4. **Constructive Genus-14 Witness (`c31_witness_genus_14`, `c31_witness_face_spectrum`)**:
   Explicit rotation system `R_C31 : RotationSystem C31` with `F = 98`, `g = 14`, and
   exact face-length spectrum `{3: 85, 4: 12, 7: 1}`.
-/

namespace Cyclotomic31.Genus

open Equiv Equiv.Perm SimpleGraph
open Cyclotomic31.CombinatorialMap
open Cyclotomic31.PentagonalPrism
open Cyclotomic31.Data
open Cyclotomic31.MapCheck

theorem c31_card_vertices : Fintype.card (Fin 31) = 31 := Fintype.card_fin 31

theorem c31_degree (v : Fin 31) : C31.degree v = 10 := by
  revert v
  decide

theorem c31_card_darts : Fintype.card C31.Dart = 310 := by
  have h : Fintype.card C31.Dart = ∑ v : Fin 31, C31.degree v := by
    let e : C31.Dart ≃ Σ v : Fin 31, C31.neighborSet v :=
      { toFun := fun d => ⟨d.fst, ⟨d.snd, d.adj⟩⟩
        invFun := fun ⟨v, ⟨w, h⟩⟩ => ⟨(v, w), h⟩
        left_inv := fun d => by cases d; rfl
        right_inv := fun ⟨v, ⟨w, h⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [← SimpleGraph.card_neighborSet_eq_degree]
  rw [h]
  simp [c31_degree]

theorem c31_card_edges : Fintype.card C31.edgeSet = 155 := by
  have h := card_dart_eq_two_mul_card_edgeSet C31
  rw [c31_card_darts] at h
  omega

/-- `C31` is connected (since step `1 ∈ S` connects `0 - 1 - 2 - ... - 30`), justifying
    Heffter–Edmonds orientable genus `g = (2 - V + E - F) / 2` with `c = 1` component. -/
theorem c31_connected : C31.Connected := by
  have hstep : ∀ n : ℕ, (hn : n + 1 < 31) → C31.Adj ⟨n, by omega⟩ ⟨n + 1, hn⟩ := by
    intro n hn
    change c31StepSet ((n + 1 + 31 - n) % 31) = true
    have h1 : (n + 1 + 31 - n) % 31 = 1 := by omega
    rw [h1]
    decide
  have hreach0 : ∀ n : ℕ, (hn : n < 31) → C31.Reachable 0 ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro _; exact SimpleGraph.Reachable.refl 0
    | succ n ih =>
      intro hn
      exact (ih (by omega)).trans (hstep n hn).reachable
  refine SimpleGraph.Connected.mk (fun u v => ?_)
  exact (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)

/-- **Unconditional Topological Lower Bound**:
    For EVERY orientable rotation system `R` on `C31`, `F(R) ≤ 102`, `2g(R) = 126 - F(R)`,
    `24 ≤ twoGenus(R)`, and `g(R) ≥ 12`. -/
theorem c31_euler_lower_bound (R : RotationSystem C31) :
    R.faceCount ≤ 102 ∧ 12 ≤ R.genus ∧ 2 * R.genus = 126 - R.faceCount ∧ 24 ≤ R.twoGenus := by
  have hdeg2 : ∀ v : Fin 31, 2 ≤ C31.degree v := fun v => by rw [c31_degree v]; omega
  have hdeg1 : ∀ v : Fin 31, 1 ≤ C31.degree v := fun v => by rw [c31_degree v]; omega
  have htri := R.three_mul_faceCount_le_card_dart hdeg2
  rw [c31_card_darts] at htri
  have hpar := R.euler_parity hdeg1
  rw [c31_card_vertices, c31_card_edges, Nat.even_iff] at hpar
  have hF : R.faceCount ≤ 102 := by omega
  have h2g := R.two_mul_genus hdeg1 (by rw [c31_card_vertices, c31_card_edges]; omega)
  have h2gz := R.twoGenus_eq_two_mul_genus hdeg1 (by rw [c31_card_vertices, c31_card_edges]; omega)
  rw [c31_card_vertices, c31_card_edges] at h2g
  refine ⟨hF, ?_, ?_, ?_⟩ <;> omega

/-- **Excess Identities on `C31` (Eq. 5–6)**:
    For EVERY orientable rotation system `R` on `C31`:
    1. `∑_{L=0}^{310} (L - 3) f_L + 3F = 310`
    2. `∑_{L=0}^{310} (L - 4) f_L + 4F = 310 + f_3`
    3. `4F ≤ 310 + f_3` (equivalently `t ≥ 4F - 310`)
    4. `F ≥ 102 → f_3 ≥ 98`
    5. `F = 100 → f_3 ≥ 90`. -/
theorem c31_excess_identities (R : RotationSystem C31) :
    (∑ L ∈ Finset.range 311, (L - 3) * R.faceCountOfLen L) + 3 * R.faceCount = 310 ∧
    (∑ L ∈ Finset.range 311, (L - 4) * R.faceCountOfLen L) + 4 * R.faceCount =
      310 + R.faceCountOfLen 3 ∧
    4 * R.faceCount ≤ 310 + R.faceCountOfLen 3 ∧
    (102 ≤ R.faceCount → 98 ≤ R.faceCountOfLen 3) ∧
    (R.faceCount = 100 → 90 ≤ R.faceCountOfLen 3) := by
  have hdeg2 : ∀ v : Fin 31, 2 ≤ C31.degree v := fun v => by rw [c31_degree v]; omega
  have h3 := (R.excess_identity_three hdeg2).2
  have h4 := (R.excess_identity_four hdeg2).2
  have hlb := R.four_mul_faceCount_le_card_dart_add_triangles hdeg2
  rw [c31_card_darts] at h3 h4 hlb
  refine ⟨h3, h4, hlb, fun h102 => by omega, fun h100 => by omega⟩

/-! ### Symmetry–Asymmetry Paradox: No `ℤ/31ℤ`-Invariant Embedding Has Any Triangular Face -/

/-- Step difference in `Fin 31` (`(v - u) mod 31`). -/
def fin31Sub (v u : Fin 31) : Fin 31 :=
  ⟨(v.val + 31 - u.val) % 31, Nat.mod_lt _ (by decide)⟩

/-- Every directed triangle in `C31` is step-isosceles: for any two steps `s₀, s₁ ∈ S`
    whose sum `-s₂` is in `S`, at least two of `s₀, s₁, s₂` are equal. -/
theorem c31_step_triangle_isosceles :
    ∀ s0 s1 : Fin 31,
      c31StepSet s0.val = true → c31StepSet s1.val = true →
      c31StepSet ((62 - s0.val - s1.val) % 31) = true →
      s0.val = s1.val ∨ s1.val = (62 - s0.val - s1.val) % 31 ∨
      (62 - s0.val - s1.val) % 31 = s0.val := by
  decide

private theorem fin31Sub_rev_eq {x₁ y₁ x₂ y₂ : Fin 31}
    (h : fin31Sub y₁ x₁ = fin31Sub y₂ x₂) : fin31Sub x₁ y₁ = fin31Sub x₂ y₂ := by
  have hv : (y₁.val + 31 - x₁.val) % 31 = (y₂.val + 31 - x₂.val) % 31 := congrArg Fin.val h
  apply Fin.ext
  change (x₁.val + 31 - y₁.val) % 31 = (x₂.val + 31 - y₂.val) % 31
  omega

/-- A rotation system on `C31` is `ℤ/31ℤ`-translation invariant if the step after a dart's step
    depends only on the step, not on the base vertex. -/
def IsZ31Invariant (R : RotationSystem C31) : Prop :=
  ∀ d₁ d₂ : C31.Dart,
    fin31Sub d₁.snd d₁.fst = fin31Sub d₂.snd d₂.fst →
    fin31Sub (R.rho d₁).snd (R.rho d₁).fst = fin31Sub (R.rho d₂).snd (R.rho d₂).fst

/-- **Symmetry–Asymmetry Paradox**:
    No `ℤ/31ℤ`-invariant rotation system on `C31` admits any triangular facial walk!
    Consequently every face has length ≥ 4, forcing `F(R) ≤ 76` and `g(R) ≥ 25`. -/
theorem c31_z31_invariant_no_triangles (R : RotationSystem C31) (hinv : IsZ31Invariant R) :
    (∀ d : C31.Dart, R.facePerm (R.facePerm (R.facePerm d)) ≠ d) ∧
    R.faceCount ≤ 76 ∧ 25 ≤ R.genus := by
  have hno3 : ∀ d : C31.Dart, R.facePerm (R.facePerm (R.facePerm d)) ≠ d := by
    intro d h3
    set d1 := R.facePerm d
    set d2 := R.facePerm d1
    have hd1_fst : d1.fst = d.snd := by
      rw [show d1 = R.rho d.symm from rfl, R.fst_rho]; rfl
    have hd2_fst : d2.fst = d1.snd := by
      rw [show d2 = R.rho d1.symm from rfl, R.fst_rho]; rfl
    have hd_fst : d.fst = d2.snd := by
      have := congrArg (fun x : C31.Dart => x.fst) h3
      rw [RotationSystem.facePerm_apply, R.fst_rho] at this
      exact this.symm
    have hstep_face : ∀ a b : C31.Dart,
        fin31Sub a.snd a.fst = fin31Sub b.snd b.fst →
        fin31Sub (R.facePerm a).snd (R.facePerm a).fst =
        fin31Sub (R.facePerm b).snd (R.facePerm b).fst := by
      intro a b hab
      exact hinv a.symm b.symm (fin31Sub_rev_eq hab)
    set s0 := fin31Sub d.snd d.fst
    set s1 := fin31Sub d1.snd d1.fst
    set s2 := fin31Sub d2.snd d2.fst
    have hs0_mem : c31StepSet s0.val = true := d.adj
    have hs1_mem : c31StepSet s1.val = true := d1.adj
    have hs2_mem : c31StepSet s2.val = true := d2.adj
    have hs2_val : s2.val = (62 - s0.val - s1.val) % 31 := by
      change (d2.snd.val + 31 - d2.fst.val) % 31 =
        (62 - (d.snd.val + 31 - d.fst.val) % 31 - (d1.snd.val + 31 - d1.fst.val) % 31) % 31
      rw [hd1_fst, hd2_fst, ← hd_fst]
      omega
    have hiso_val := c31_step_triangle_isosceles s0 s1 hs0_mem hs1_mem (hs2_val ▸ hs2_mem)
    have hiso : s0 = s1 ∨ s1 = s2 ∨ s2 = s0 := by
      rcases hiso_val with h | h | h
      · left; exact Fin.ext h
      · right; left; exact Fin.ext (h.trans hs2_val.symm)
      · right; right; exact Fin.ext (hs2_val.trans h)
    have hall : s0 = s1 ∧ s1 = s2 := by
      rcases hiso with h01 | h12 | h20
      · exact ⟨h01, hstep_face d d1 h01⟩
      · have h20' : s2 = s0 := by
          have := hstep_face d1 d2 h12
          simpa [d1, d2, s2, s0, h3] using this
        exact ⟨h20'.symm.trans h12.symm, h12⟩
      · have h01' : s0 = s1 := by
          have := hstep_face d2 d h20
          simpa [d1, d2, s0, s1, h3] using this
        exact ⟨h01', h01'.symm.trans h20.symm⟩
    have hs0_zero : s0.val = 0 := by
      have h01 : s0.val = s1.val := congrArg Fin.val hall.1
      have h12 : s1.val = s2.val := congrArg Fin.val hall.2
      omega
    rw [hs0_zero] at hs0_mem
    exact absurd hs0_mem (by decide)
  have hdeg2 : ∀ v : Fin 31, 2 ≤ C31.degree v := fun v => by rw [c31_degree v]; omega
  have hdeg1 : ∀ v : Fin 31, 1 ≤ C31.degree v := fun v => by rw [c31_degree v]; omega
  have h4 := R.four_mul_faceCount_le_card_dart hdeg2 hno3
  rw [c31_card_darts] at h4
  have hpar := R.euler_parity hdeg1
  rw [c31_card_vertices, c31_card_edges, Nat.even_iff] at hpar
  have hF : R.faceCount ≤ 76 := by omega
  have h2g := R.two_mul_genus hdeg1 (by rw [c31_card_vertices, c31_card_edges]; omega)
  rw [c31_card_vertices, c31_card_edges] at h2g
  exact ⟨hno3, hF, by omega⟩

/-! ### Constructive Upper Bound: Verified `g(C31) ≤ 14` (`F = 98`) Witness -/

/-- Map from indexed darts `Fin 31 × Fin 10` to `C31.Dart`. -/
def c31DartOfIdx (p : Fin 31 × Fin 10) : C31.Dart :=
  ⟨(p.1, c31Rot p.1 p.2), c31_rot_adj p.1 p.2⟩

theorem c31DartOfIdx_bijective : Function.Bijective c31DartOfIdx := by
  have hinj : Function.Injective c31DartOfIdx := by
    rintro ⟨v₁, i₁⟩ ⟨v₂, i₂⟩ h
    have hv : v₁ = v₂ := congrArg (fun d : C31.Dart => d.fst) h
    subst hv
    have hu : c31Rot v₁ i₁ = c31Rot v₁ i₂ := congrArg (fun d : C31.Dart => d.snd) h
    exact Prod.ext rfl (c31_rot_inj v₁ i₁ i₂ hu)
  have hcard : Fintype.card (Fin 31 × Fin 10) = Fintype.card C31.Dart := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, c31_card_darts]
  exact (Fintype.bijective_iff_injective_and_card c31DartOfIdx).mpr ⟨hinj, hcard⟩

/-- Equivalence between `Fin 31 × Fin 10` and `C31.Dart`. -/
noncomputable def c31DartEquiv : (Fin 31 × Fin 10) ≃ C31.Dart :=
  Equiv.ofBijective c31DartOfIdx c31DartOfIdx_bijective

/-- Cyclic shift `(v, i) ↦ (v, (i + 1) mod 10)` on indexed darts. -/
def c31Shift : Perm (Fin 31 × Fin 10) where
  toFun p := (p.1, ⟨(p.2.val + 1) % 10, Nat.mod_lt _ (by decide)⟩)
  invFun p := (p.1, ⟨(p.2.val + 9) % 10, Nat.mod_lt _ (by decide)⟩)
  left_inv := by rintro ⟨v, ⟨i, hi⟩⟩; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  right_inv := by rintro ⟨v, ⟨i, hi⟩⟩; exact Prod.ext rfl (Fin.ext (by dsimp; omega))

/-- Explicit genus-14 (`F = 98`) orientable rotation system on `C31`. -/
noncomputable def R_C31 : RotationSystem C31 where
  rho := c31DartEquiv.symm.trans (c31Shift.trans c31DartEquiv)
  fst_rho d := by
    set p := c31DartEquiv.symm d
    have hp : c31DartEquiv p = d := c31DartEquiv.apply_symm_apply d
    change (c31DartOfIdx (c31Shift p)).fst = d.fst
    rw [← hp]
    rfl
  vertex_transitive d₁ d₂ hfst := by
    set p₁ := c31DartEquiv.symm d₁
    set p₂ := c31DartEquiv.symm d₂
    have hp₁ : c31DartEquiv p₁ = d₁ := c31DartEquiv.apply_symm_apply d₁
    have hp₂ : c31DartEquiv p₂ = d₂ := c31DartEquiv.apply_symm_apply d₂
    have hv : p₁.1 = p₂.1 := by
      have h1 : p₁.1 = d₁.fst := congrArg (fun d : C31.Dart => d.fst) hp₁
      have h2 : p₂.1 = d₂.fst := congrArg (fun d : C31.Dart => d.fst) hp₂
      exact h1.trans (hfst.trans h2.symm)
    refine ⟨(p₂.2.val + 10 - p₁.2.val) % 10, ?_⟩
    have hconj : ∀ k : ℕ, ((c31DartEquiv.symm.trans (c31Shift.trans c31DartEquiv)) ^ k) d₁ =
        c31DartEquiv ((c31Shift ^ k) p₁) := by
      intro k
      induction k with
      | zero => simp [hp₁]
      | succ k ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
        simp [Equiv.trans_apply]
    rw [hconj, ← hp₂]
    congr 1
    have hpow_shift : ∀ (k : ℕ) (p : Fin 31 × Fin 10),
        (c31Shift ^ k) p = (p.1, ⟨(p.2.val + k) % 10, Nat.mod_lt _ (by decide)⟩) := by
      intro k p
      induction k with
      | zero =>
        ext
        · rfl
        · simp [Nat.mod_eq_of_lt p.2.isLt]
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, ih]
        refine Prod.ext rfl (Fin.ext ?_)
        change ((p.2.val + k) % 10 + 1) % 10 = (p.2.val + (k + 1)) % 10
        rw [Nat.mod_add_mod, Nat.add_assoc]
    rw [hpow_shift]
    refine Prod.ext hv (Fin.ext ?_)
    have hi1 := p₁.2.isLt
    have hi2 := p₂.2.isLt
    change (p₁.2.val + (p₂.2.val + 10 - p₁.2.val) % 10) % 10 = p₂.2.val
    rw [Nat.add_mod_mod]
    omega

theorem R_C31_facePerm_eq (p : Fin 31 × Fin 10) :
    R_C31.facePerm (c31DartEquiv p) = c31DartEquiv (c31Phi p) := by
  change (c31DartEquiv.symm.trans (c31Shift.trans c31DartEquiv)) (c31DartEquiv p).symm =
    c31DartEquiv (c31Phi p)
  have hsymm : (c31DartEquiv p).symm = c31DartEquiv (c31Rot p.1 p.2, c31RevIdx p.1 p.2) := by
    apply SimpleGraph.Dart.ext
    change (c31Rot p.1 p.2, p.1) = (c31Rot p.1 p.2, c31Rot (c31Rot p.1 p.2) (c31RevIdx p.1 p.2))
    rw [c31_rev_target p.1 p.2]
  rw [hsymm]
  simp [Equiv.trans_apply, c31Shift, c31Phi]

theorem R_C31_facePerm_pow (n : ℕ) (p : Fin 31 × Fin 10) :
    (R_C31.facePerm ^ n) (c31DartEquiv p) = c31DartEquiv (iter c31Phi n p) := by
  induction n generalizing p with
  | zero => simp [iter]
  | succ n ih =>
    rw [pow_succ, Perm.mul_apply, R_C31_facePerm_eq, ih]
    rfl

/-- **Constructive Upper Bound (`g(C31) ≤ 14`)**:
    The explicit rotation system `R_C31` achieves `F = 98` faces and `g = 14`. -/
theorem c31_witness_genus_14 :
    R_C31.faceCount = 98 ∧ R_C31.genus = 14 ∧ R_C31.twoGenus = 28 := by
  have hF : R_C31.faceCount = 98 := by
    apply numOrbits_of_certificate R_C31.facePerm
      (fun d => let p := c31DartEquiv.symm d; c31FaceOf p.1 p.2)
      (fun k => c31DartEquiv (c31Rep k))
      (fun d => let p := c31DartEquiv.symm d; c31PosOf p.1 p.2)
    · intro d
      set p := c31DartEquiv.symm d
      have hp : c31DartEquiv p = d := c31DartEquiv.apply_symm_apply d
      dsimp only
      rw [← hp, R_C31_facePerm_eq, Equiv.symm_apply_apply]
      exact c31_face_inv p.1 p.2
    · intro k
      simp only [Equiv.symm_apply_apply]
      exact c31_rep_face k
    · intro d
      set p := c31DartEquiv.symm d
      have hp : c31DartEquiv p = d := c31DartEquiv.apply_symm_apply d
      dsimp only
      rw [← hp, R_C31_facePerm_pow]
      congr 1
      exact c31_reach p.1 p.2
  have hg : R_C31.genus = 14 := by
    unfold RotationSystem.genus
    rw [c31_card_vertices, c31_card_edges, hF]
  have h2g : R_C31.twoGenus = 28 := by
    unfold RotationSystem.twoGenus
    rw [c31_card_vertices, c31_card_edges, hF]
    norm_num
  exact ⟨hF, hg, h2g⟩

private theorem sumPow2_eq_sum_range (f : Nat → Nat) (hi : Nat) :
    ∀ d lo, sumPow2 f hi d lo = ∑ i ∈ Finset.range (2 ^ d), (if lo + i < hi then f (lo + i) else 0)
  | 0, lo => by rw [pow_zero, Finset.sum_range_one, add_zero, sumPow2]
  | d + 1, lo => by
      rw [sumPow2, sumPow2_eq_sum_range f hi d lo, sumPow2_eq_sum_range f hi d (lo + 2 ^ d)]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
      rw [hpow, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => by rw [Nat.add_assoc])

private theorem sumPow2_eq_sum_fin (f : Nat → Nat) (hi d : Nat) (hhi : hi ≤ 2 ^ d) :
    sumPow2 f hi d 0 = ∑ k : Fin hi, f k.val := by
  rw [sumPow2_eq_sum_range]
  have hsplit : 2 ^ d = hi + (2 ^ d - hi) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ i ∈ Finset.range (2 ^ d - hi), (if 0 + (hi + i) < hi then f (0 + (hi + i)) else 0) = 0 :=
    Finset.sum_eq_zero (fun i _ => by
      have hge : ¬ 0 + (hi + i) < hi := by omega
      simp [hge])
  rw [hzero, add_zero]
  have hleft : ∑ i ∈ Finset.range hi, (if 0 + i < hi then f (0 + i) else 0) = ∑ i ∈ Finset.range hi, f i :=
    Finset.sum_congr rfl (fun i hi' => by simp [Finset.mem_range.mp hi'])
  rw [hleft, Fin.sum_univ_eq_sum_range]

private theorem countPow2_eq_sum_range (p : Nat → Bool) (hi : Nat) :
    ∀ d lo, countPow2 p hi d lo = ∑ i ∈ Finset.range (2 ^ d), (if lo + i < hi && p (lo + i) then 1 else 0)
  | 0, lo => by rw [pow_zero, Finset.sum_range_one, add_zero, countPow2]
  | d + 1, lo => by
      rw [countPow2, countPow2_eq_sum_range p hi d lo, countPow2_eq_sum_range p hi d (lo + 2 ^ d)]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
      rw [hpow, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => by rw [Nat.add_assoc])

private theorem countPow2_eq_card_filter_fin (p : Nat → Bool) (hi d : Nat) (hhi : hi ≤ 2 ^ d) :
    countPow2 p hi d 0 = (Finset.univ.filter (fun k : Fin hi => p k.val = true)).card := by
  rw [countPow2_eq_sum_range]
  have hsplit : 2 ^ d = hi + (2 ^ d - hi) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ i ∈ Finset.range (2 ^ d - hi), (if 0 + (hi + i) < hi && p (0 + (hi + i)) then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun i _ => by
      have hge : ¬ 0 + (hi + i) < hi := by omega
      simp [hge])
  rw [hzero, add_zero]
  have hleft : ∑ i ∈ Finset.range hi, (if 0 + i < hi && p (0 + i) then 1 else 0) =
      ∑ i ∈ Finset.range hi, (if p i = true then 1 else 0) :=
    Finset.sum_congr rfl (fun i hi' => by simp [Finset.mem_range.mp hi'])
  rw [hleft, ← Fin.sum_univ_eq_sum_range (fun k => if p k = true then 1 else 0), Finset.card_filter]

/-- **Exact Face-Length Spectrum Theorem**:
    Bridges the certificate to the true orbit cardinalities of `R_C31.facePerm`:
    85 triangles, 12 quadrangles, 1 heptagon, and 0 faces of any other length. -/
theorem c31_witness_face_spectrum :
    R_C31.faceCountOfLen 3 = 85 ∧
    R_C31.faceCountOfLen 4 = 12 ∧
    R_C31.faceCountOfLen 7 = 1 ∧
    (∀ L : ℕ, L ≠ 3 → L ≠ 4 → L ≠ 7 → R_C31.faceCountOfLen L = 0) := by
  have hsum : (∑ k : Fin 98, c31FaceLen k) = Fintype.card C31.Dart := by
    rw [c31_card_darts, ← c31_sum_faceLen]
    exact (sumPow2_eq_sum_fin faceLenNat 98 7 (by decide)).symm
  have hspec := (count_cycleLen_of_certificate R_C31.facePerm
    (fun d => let p := c31DartEquiv.symm d; c31FaceOf p.1 p.2)
    (fun k => c31DartEquiv (c31Rep k))
    (fun d => let p := c31DartEquiv.symm d; c31PosOf p.1 p.2)
    c31FaceLen
    (fun d => by
      set p := c31DartEquiv.symm d
      have hp : c31DartEquiv p = d := c31DartEquiv.apply_symm_apply d
      dsimp only
      rw [← hp, R_C31_facePerm_eq, Equiv.symm_apply_apply]
      exact c31_face_inv p.1 p.2)
    (fun k => by simp only [Equiv.symm_apply_apply]; exact c31_rep_face k)
    (fun d => by
      set p := c31DartEquiv.symm d
      have hp : c31DartEquiv p = d := c31DartEquiv.apply_symm_apply d
      dsimp only
      rw [← hp, R_C31_facePerm_pow]
      congr 1
      exact c31_reach p.1 p.2)
    (fun d => by
      set p := c31DartEquiv.symm d
      exact c31_pos_lt_len p.1 p.2)
    hsum).2
  have hcount : ∀ L : ℕ,
      R_C31.faceCountOfLen L = countPow2 (fun k => faceLenNat k == L) 98 7 0 := by
    intro L
    change countCycleLen R_C31.facePerm L = _
    rw [hspec L, countPow2_eq_card_filter_fin _ 98 7 (by decide)]
    refine congrArg Finset.card (Finset.filter_congr (fun k _ => ?_))
    simp [c31FaceLen]
  refine ⟨by rw [hcount 3]; exact c31_hist_3,
          by rw [hcount 4]; exact c31_hist_4,
          by rw [hcount 7]; exact c31_hist_7,
          fun L h3 h4 h7 => ?_⟩
  change countCycleLen R_C31.facePerm L = 0
  rw [hspec L, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hEq
  have hother := countPow2_eq_card_filter_fin (fun k =>
    faceLenNat k != 3 && faceLenNat k != 4 && faceLenNat k != 7) 98 7 (by decide)
  rw [c31_hist_other] at hother
  have hempty : Finset.univ.filter (fun j : Fin 98 =>
      (faceLenNat j.val != 3 && faceLenNat j.val != 4 && faceLenNat j.val != 7) = true) = ∅ :=
    Finset.card_eq_zero.mp hother.symm
  have hmem : k ∈ Finset.univ.filter (fun j : Fin 98 =>
      (faceLenNat j.val != 3 && faceLenNat j.val != 4 && faceLenNat j.val != 7) = true) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨by rw [show faceLenNat k.val = c31FaceLen k from rfl, hEq]; exact h3,
            by rw [show faceLenNat k.val = c31FaceLen k from rfl, hEq]; exact h4⟩,
           by rw [show faceLenNat k.val = c31FaceLen k from rfl, hEq]; exact h7⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty k hmem

/-- **Combined Lean 4 Summary Theorem for `C31`**:
    `C31` is connected, every orientable rotation system satisfies the Euler lower bound
    `12 ≤ R.genus` (`24 ≤ R.twoGenus`) and excess inequality `4 * F ≤ 310 + f_3`, and there
    exists an explicit witness rotation system `R_C31` realizing `F = 98`, `g = 14`
    (`2g = 28`) with exact face-length spectrum `{3:85, 4:12, 7:1}` (proving `12 ≤ g(C31) ≤ 14`
    within Lean 4; the optimality lower bound `g(C31) ≥ 14`, Theorem 4 of the paper, is certified
    externally via two independent `drat-trim` UNSAT archives documented in `certificates/`). -/
theorem c31_main :
    C31.Connected ∧
    (∀ R : RotationSystem C31, 12 ≤ R.genus ∧ 24 ≤ R.twoGenus ∧
      4 * R.faceCount ≤ 310 + R.faceCountOfLen 3) ∧
    (∃ R : RotationSystem C31,
      R.faceCount = 98 ∧ R.genus = 14 ∧ R.twoGenus = 28 ∧
      R.faceCountOfLen 3 = 85 ∧
      R.faceCountOfLen 4 = 12 ∧
      R.faceCountOfLen 7 = 1 ∧
      (∀ L : ℕ, L ≠ 3 → L ≠ 4 → L ≠ 7 → R.faceCountOfLen L = 0)) :=
  ⟨c31_connected,
   fun R => ⟨(c31_euler_lower_bound R).2.1, (c31_euler_lower_bound R).2.2.2,
             (c31_excess_identities R).2.2.1⟩,
   ⟨R_C31, c31_witness_genus_14.1, c31_witness_genus_14.2.1, c31_witness_genus_14.2.2,
    c31_witness_face_spectrum.1, c31_witness_face_spectrum.2.1,
    c31_witness_face_spectrum.2.2.1, c31_witness_face_spectrum.2.2.2⟩⟩

end Cyclotomic31.Genus
