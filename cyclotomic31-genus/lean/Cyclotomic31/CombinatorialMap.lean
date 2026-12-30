import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.BigOperators

/-!
# Combinatorial Surface Embeddings (Heffter–Edmonds Rotation Systems)

Graph-agnostic formalization of orientable 2-cell embeddings via rotation systems:
- `RotationSystem G`: cyclic permutation of outgoing darts at each vertex.
- `facePerm`: facial walk permutation `(u, v) ↦ (v, ρ_v(u))`.
- `three_mul_faceCount_le_two_mul_edges`: for any simple graph with `δ(G) ≥ 2`, `3 * F ≤ 2 * E`.
- **Excess Identities**: exact identities for `∑ (L - 3) f_L + 3F = |D|` and
  `∑ (L - 4) f_L + 4F = |D| + f_3`, yielding `4F ≤ |D| + f_3`.
- `euler_parity`: algebraic proof via `Equiv.Perm.sign` that `Even (V + E + F)` for any `R`.
- `numOrbits_of_certificate` and `count_cycleLen_of_certificate`: kernel-checkable orbit-count
  and exact cycle-length spectrum certificates.
- **Proposition 1(1) (`single_vertex_projection_ceiling`)**: reflection-length ceiling
  `c(π * ρ) ≤ d + 1 - c(π)` across all single-cycle local rotations `ρ`.
- **Proposition 1(2) (`exists_optimal_single_cycle_projection`)**: constructive spanning-tree
  merge proving that `c(π * ρ) = d + 1 - c(π)` is ALWAYS attained by a single-cycle rotation `ρ`.
-/

namespace Cyclotomic31.CombinatorialMap

open Equiv Equiv.Perm SimpleGraph

section Helpers

private theorem neg_one_pow_eq_of_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b := by
  have hpow : ∀ n : ℕ, (-1 : ℤˣ) ^ n = (-1 : ℤˣ) ^ (n % 2) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n 2]
    rw [pow_add, pow_mul]
    have hsq : (-1 : ℤˣ) ^ 2 = 1 := by decide
    rw [hsq, one_pow, one_mul]
  rw [hpow a, hpow b, h]

private theorem mod_two_eq_of_neg_one_pow_eq {a b : ℕ} (h : (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b) :
    a % 2 = b % 2 := by
  have hpow : ∀ n : ℕ, (-1 : ℤˣ) ^ n = (-1 : ℤˣ) ^ (n % 2) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n 2]
    rw [pow_add, pow_mul]
    have hsq : (-1 : ℤˣ) ^ 2 = 1 := by decide
    rw [hsq, one_pow, one_mul]
  rw [hpow a, hpow b] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [ha, hb] at h ⊢

theorem zpow_fixed {α : Type*} (σ : Perm α) {x : α} (hx : σ x = x) (k : ℤ) :
    (σ ^ k) x = x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, ih, hx]
  | pred n ih =>
    have hinv : σ⁻¹ x = x := by
      have := congrArg (fun z => σ⁻¹ z) hx
      simpa using this.symm
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, ih, hinv]

theorem zpow_invariant {α β : Type*} (σ : Perm α) (f : α → β)
    (hf : ∀ x, f (σ x) = f x) (x : α) (k : ℤ) :
    f ((σ ^ k) x) = f x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hf, ih]
  | pred n ih =>
    have hfinv : ∀ z, f (σ⁻¹ z) = f z := fun z => by
      simpa using (hf (σ⁻¹ z)).symm
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, hfinv, ih]

end Helpers

section Orbits

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of orbits (cycles, including fixed points) of a permutation `σ` on a finite type `α`. -/
noncomputable def numOrbits (σ : Perm α) : ℕ :=
  @Fintype.card (Quotient (SameCycle.setoid σ)) (by classical exact inferInstance)

/-- `numOrbits` of the identity permutation equals `Fintype.card α`. -/
theorem numOrbits_one : numOrbits (1 : Perm α) = Fintype.card α := by
  classical
  have hwd : ∀ x y : α, (1 : Perm α).SameCycle x y → x = y := by
    intro x y ⟨k, hk⟩
    simpa using hk
  let fwd : Quotient (SameCycle.setoid (1 : Perm α)) → α := Quotient.lift id hwd
  let bwd : α → Quotient (SameCycle.setoid (1 : Perm α)) := Quotient.mk _
  have heq : Quotient (SameCycle.setoid (1 : Perm α)) ≃ α :=
    ⟨fwd, bwd, fun q => Quotient.inductionOn q (fun _ => rfl), fun _ => rfl⟩
  rw [numOrbits, Fintype.card_congr heq]

/-- `numOrbits` is invariant under taking inverses. -/
theorem numOrbits_inv (σ : Perm α) : numOrbits σ⁻¹ = numOrbits σ := by
  classical
  have hiff : ∀ x y : α, σ⁻¹.SameCycle x y ↔ σ.SameCycle x y := by
    intro x y
    constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨-k, ?_⟩
    · simpa [inv_zpow, zpow_neg] using hk
    · simpa [inv_zpow, zpow_neg] using hk
  let fwd : Quotient (SameCycle.setoid σ⁻¹) → Quotient (SameCycle.setoid σ) :=
    Quotient.lift (Quotient.mk (SameCycle.setoid σ)) (fun _ _ h => Quotient.sound ((hiff _ _).mp h))
  let bwd : Quotient (SameCycle.setoid σ) → Quotient (SameCycle.setoid σ⁻¹) :=
    Quotient.lift (Quotient.mk (SameCycle.setoid σ⁻¹)) (fun _ _ h => Quotient.sound ((hiff _ _).mpr h))
  have heq : Quotient (SameCycle.setoid σ⁻¹) ≃ Quotient (SameCycle.setoid σ) :=
    ⟨fwd, bwd, fun q => Quotient.inductionOn q (fun _ => rfl),
               fun q => Quotient.inductionOn q (fun _ => rfl)⟩
  rw [numOrbits, numOrbits, Fintype.card_congr heq]

/-- `numOrbits` is invariant under conjugation by any equivalence `e : α ≃ β`. -/
theorem numOrbits_conjEquiv {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (σ : Perm α) :
    numOrbits (e.symm.trans (σ.trans e)) = numOrbits σ := by
  classical
  set τ : Perm β := e.symm.trans (σ.trans e)
  have hpow : ∀ (k : ℤ) (x : α), (τ ^ k) (e x) = e ((σ ^ k) x) := by
    intro k x
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, zpow_add, zpow_one, Perm.mul_apply, Perm.mul_apply, ih]
      simp [τ, Equiv.trans_apply]
    | pred n ih =>
      have hτinv : ∀ y : α, τ⁻¹ (e y) = e (σ⁻¹ y) := fun y => by
        apply τ.injective
        simp [τ, Equiv.trans_apply]
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
          Perm.mul_apply, Perm.mul_apply, ih, hτinv]
  let fwd : Quotient (SameCycle.setoid σ) → Quotient (SameCycle.setoid τ) :=
    Quotient.lift (fun x => Quotient.mk (SameCycle.setoid τ) (e x)) (by
      intro x y ⟨k, hk⟩
      apply Quotient.sound
      exact ⟨k, by rw [hpow, hk]⟩)
  let bwd : Quotient (SameCycle.setoid τ) → Quotient (SameCycle.setoid σ) :=
    Quotient.lift (fun y => Quotient.mk (SameCycle.setoid σ) (e.symm y)) (by
      intro y₁ y₂ ⟨k, hk⟩
      apply Quotient.sound
      refine ⟨k, ?_⟩
      apply e.injective
      rw [← hpow, e.apply_symm_apply, hk, e.apply_symm_apply])
  have heq : Quotient (SameCycle.setoid σ) ≃ Quotient (SameCycle.setoid τ) :=
    ⟨fwd, bwd,
     fun q => Quotient.inductionOn q (fun x => by simp [fwd, bwd]),
     fun q => Quotient.inductionOn q (fun y => by simp [fwd, bwd])⟩
  rw [numOrbits, numOrbits, ← Fintype.card_congr heq]

/-- `numOrbits` is invariant under conjugation inside `Perm α`. -/
theorem numOrbits_conj (g σ : Perm α) : numOrbits (g * σ * g⁻¹) = numOrbits σ := by
  have heq : g * σ * g⁻¹ = g.symm.trans (σ.trans g) := by
    ext x; simp [Perm.mul_apply, Equiv.trans_apply]
  rw [heq]
  exact numOrbits_conjEquiv g σ

/-- `numOrbits (π * ρ) = numOrbits (ρ * π)`. -/
theorem numOrbits_mul_comm (π ρ : Perm α) : numOrbits (π * ρ) = numOrbits (ρ * π) := by
  have h : ρ * π = π⁻¹ * (π * ρ) * (π⁻¹)⁻¹ := by group
  rw [h, numOrbits_conj]

/-- Every permutation on a nonempty finite type has at least 1 orbit. -/
theorem one_le_numOrbits [Nonempty α] (σ : Perm α) : 1 ≤ numOrbits σ := by
  classical
  unfold numOrbits
  haveI : Nonempty (Quotient (SameCycle.setoid σ)) := ⟨Quotient.mk _ (Classical.arbitrary α)⟩
  exact Fintype.card_pos

/-- Orbit count never exceeds the size of the ground type. -/
theorem numOrbits_le_card (σ : Perm α) : numOrbits σ ≤ Fintype.card α := by
  classical
  unfold numOrbits
  exact Fintype.card_le_of_surjective (Quotient.mk (SameCycle.setoid σ)) Quotient.mk_surjective

private theorem cycleOf_eq_of_mem_cycleFactorsFinset {σ c : Perm α}
    (hc : c ∈ σ.cycleFactorsFinset) {a : α} (ha : c a ≠ a) :
    σ.cycleOf a = c := by
  classical
  rcases mem_cycleFactorsFinset_iff.mp hc with ⟨hcyc, hagree⟩
  have hpow_c : ∀ n : ℤ, (c ^ n) a ∈ c.supportFinset ∧ (c ^ n) a = (σ ^ n) a := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      exact ⟨Perm.mem_supportFinset_iff.mpr ha, rfl⟩
    | succ k ih =>
      have hmem : (c ^ (k : ℤ)) a ∈ c.supportFinset := ih.1
      have hstep : c ((c ^ (k : ℤ)) a) = σ ((c ^ (k : ℤ)) a) := hagree _ hmem
      have hmem' : c ((c ^ (k : ℤ)) a) ∈ c.supportFinset :=
        Perm.mem_supportFinset_iff.mpr (fun h => (Perm.mem_supportFinset_iff.mp hmem) (c.injective h))
      refine ⟨by rwa [add_comm, zpow_add, zpow_one, Perm.mul_apply], ?_⟩
      rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, zpow_add, zpow_one, Perm.mul_apply, hstep, ih.2]
    | pred k ih =>
      have hmem : (c ^ (-(k : ℤ))) a ∈ c.supportFinset := ih.1
      have hmem' : c⁻¹ ((c ^ (-(k : ℤ))) a) ∈ c.supportFinset :=
        Perm.mem_supportFinset_iff.mpr (fun h => (Perm.mem_supportFinset_iff.mp hmem) (by
          have := congrArg (fun z => c z) h; simpa using this))
      have hstep : c⁻¹ ((c ^ (-(k : ℤ))) a) = σ⁻¹ ((c ^ (-(k : ℤ))) a) := by
        have h1 := hagree _ hmem'
        have h2 : c (c⁻¹ ((c ^ (-(k : ℤ))) a)) = (c ^ (-(k : ℤ))) a := c.apply_symm_apply _
        rw [h2] at h1
        have h3 := congrArg (fun z => σ⁻¹ z) h1.symm
        simpa using h3
      refine ⟨by rwa [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply], ?_⟩
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply,
          zpow_add, zpow_neg_one, Perm.mul_apply, hstep, ih.2]
  ext x
  rw [cycleOf_apply]
  by_cases hxc : c x ≠ x
  · have hsc_c : c.SameCycle a x := hcyc.sameCycle ha hxc
    rcases hsc_c with ⟨k, rfl⟩
    have hsc_σ : σ.SameCycle a ((c ^ k) a) := ⟨k, (hpow_c k).2.symm⟩
    rw [if_pos hsc_σ]
    exact (hagree _ (Perm.mem_supportFinset_iff.mpr hxc)).symm
  · push_neg at hxc
    have hnot : ¬ σ.SameCycle a x := by
      intro ⟨k, hk⟩
      have hmem : x ∈ c.supportFinset := hk ▸ (hpow_c k).2 ▸ (hpow_c k).1
      exact Perm.mem_supportFinset_iff.mp hmem hxc
    rw [if_neg hnot, hxc]

/-- Bijection between orbits of `σ` and `fixedPoints σ ⊕ {c // c ∈ σ.cycleFactorsFinset}`. -/
theorem numOrbits_eq_card_fixedPoints_add_card_cycleType (σ : Perm α) :
    numOrbits σ = Fintype.card (Function.fixedPoints σ) + Multiset.card σ.cycleType := by
  classical
  have hct : Multiset.card σ.cycleType = σ.cycleFactorsFinset.card := by
    rw [cycleType_def, Multiset.card_map, Finset.card_def]
  rw [hct, numOrbits]
  let toSum : α → Function.fixedPoints σ ⊕ {c // c ∈ σ.cycleFactorsFinset} := fun x =>
    if hx : σ x = x then
      Sum.inl ⟨x, hx⟩
    else
      Sum.inr ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_supportFinset_iff.mpr hx)⟩
  have hwd : ∀ x y : α, σ.SameCycle x y → toSum x = toSum y := by
    intro x y hxy
    by_cases hx : σ x = x
    · have hyx : y = x := by
        rcases hxy with ⟨k, rfl⟩
        exact zpow_fixed σ hx k
      subst hyx
      rfl
    · have hy : σ y ≠ y := by
        intro hy_eq
        rcases hxy.symm with ⟨k, hk⟩
        rw [zpow_fixed σ hy_eq k] at hk
        exact hx (hk ▸ hy_eq)
      simp only [toSum, dite_eq_right, hx, hy, not_false_eq_true, Sum.inr.injEq, Subtype.mk.injEq]
      exact hxy.cycleOf_eq
  let fwd : Quotient (SameCycle.setoid σ) →
      Function.fixedPoints σ ⊕ {c // c ∈ σ.cycleFactorsFinset} :=
    Quotient.lift toSum hwd
  let bwd : Function.fixedPoints σ ⊕ {c // c ∈ σ.cycleFactorsFinset} →
      Quotient (SameCycle.setoid σ) := fun s =>
    match s with
    | Sum.inl ⟨x, _⟩ => Quotient.mk (SameCycle.setoid σ) x
    | Sum.inr ⟨c, hc⟩ =>
      let hcyc : c.IsCycle := (mem_cycleFactorsFinset_iff.mp hc).1
      Quotient.mk (SameCycle.setoid σ) (Classical.choose hcyc)
  have hleft : Function.LeftInverse bwd fwd := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      change bwd (toSum x) = Quotient.mk (SameCycle.setoid σ) x
      by_cases hx : σ x = x
      · simp [toSum, hx, bwd]
      · simp only [toSum, hx, ↓reduceDIte, bwd]
        apply Quotient.sound
        set hc := cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_supportFinset_iff.mpr hx)
        have hspec := Classical.choose_spec (mem_cycleFactorsFinset_iff.mp hc).1
        have hmem_supp : Classical.choose (mem_cycleFactorsFinset_iff.mp hc).1 ∈ (σ.cycleOf x).supportFinset :=
          Perm.mem_supportFinset_iff.mpr hspec.1
        have hsc : σ.SameCycle x (Classical.choose (mem_cycleFactorsFinset_iff.mp hc).1) :=
          (Perm.mem_supportFinset_cycleOf_iff.mp hmem_supp).1
        exact hsc.symm
  have hright : Function.RightInverse bwd fwd := by
    intro s
    cases s with
    | inl x =>
      rcases x with ⟨x, hx⟩
      have hx' : σ x = x := hx
      change toSum x = Sum.inl ⟨x, hx⟩
      simp [toSum, hx']
    | inr c =>
      rcases c with ⟨c, hc⟩
      have hcyc : c.IsCycle := (mem_cycleFactorsFinset_iff.mp hc).1
      set a := Classical.choose hcyc
      have ha_c : c a ≠ a := (Classical.choose_spec hcyc).1
      have ha_eq : c a = σ a := (mem_cycleFactorsFinset_iff.mp hc).2 a (Perm.mem_supportFinset_iff.mpr ha_c)
      have ha_σ : σ a ≠ a := ha_eq ▸ ha_c
      change toSum a = Sum.inr ⟨c, hc⟩
      simp only [toSum, ha_σ, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq]
      exact cycleOf_eq_of_mem_cycleFactorsFinset hc ha_c
  have heq : Quotient (SameCycle.setoid σ) ≃
      Function.fixedPoints σ ⊕ {c // c ∈ σ.cycleFactorsFinset} :=
    ⟨fwd, bwd, hleft, hright⟩
  rw [Fintype.card_congr heq, Fintype.card_sum, Fintype.card_coe]

/-- Parity relation between permutation sign and orbit count:
    `sign σ = (-1)^(card α + numOrbits σ)`. -/
theorem sign_eq_neg_one_pow_card_add_numOrbits (σ : Perm α) :
    Perm.sign σ = (-1 : ℤˣ) ^ (Fintype.card α + numOrbits σ) := by
  rw [sign_of_cycleType, numOrbits_eq_card_fixedPoints_add_card_cycleType, card_fixedPoints]
  have hle : σ.cycleType.sum ≤ Fintype.card α := sum_cycleType_le σ
  exact neg_one_pow_eq_of_mod_two_eq (by omega)

/-- Orbit-count certificate lemma: if `faceOf : α → Fin F` is `σ`-invariant, surjective via `rep`,
    and every `x` is reachable from `rep (faceOf x)` under `σ`, then `numOrbits σ = F`. -/
theorem numOrbits_of_certificate {F : ℕ} (σ : Perm α)
    (faceOf : α → Fin F) (rep : Fin F → α) (posOf : α → ℕ)
    (hinv : ∀ x, faceOf (σ x) = faceOf x)
    (hrep : ∀ k, faceOf (rep k) = k)
    (hreach : ∀ x, (σ ^ posOf x) (rep (faceOf x)) = x) :
    numOrbits σ = F := by
  classical
  have hwd : ∀ x y, σ.SameCycle x y → faceOf x = faceOf y := by
    intro x y ⟨k, hk⟩
    subst hk
    exact (zpow_invariant σ faceOf hinv x k).symm
  let fwd : Quotient (SameCycle.setoid σ) → Fin F := Quotient.lift faceOf hwd
  let bwd : Fin F → Quotient (SameCycle.setoid σ) := fun k => Quotient.mk (SameCycle.setoid σ) (rep k)
  have hleft : Function.LeftInverse bwd fwd := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      change Quotient.mk (SameCycle.setoid σ) (rep (faceOf x)) = Quotient.mk (SameCycle.setoid σ) x
      apply Quotient.sound
      exact ⟨(posOf x : ℤ), by simpa [zpow_natCast] using hreach x⟩
  have hright : Function.RightInverse bwd fwd := fun k => hrep k
  have heq : Quotient (SameCycle.setoid σ) ≃ Fin F := ⟨fwd, bwd, hleft, hright⟩
  rw [numOrbits, Fintype.card_congr heq, Fintype.card_fin]

/-- Cardinality (length) of a single orbit `c` of a permutation `σ` on a finite type `α`. -/
noncomputable def cycleLen (σ : Perm α) (c : Quotient (SameCycle.setoid σ)) : ℕ :=
  @Fintype.card { x : α // Quotient.mk (SameCycle.setoid σ) x = c } (by classical exact inferInstance)

/-- Number of orbits of `σ` having exact cardinality `L`. -/
noncomputable def countCycleLen (σ : Perm α) (L : ℕ) : ℕ :=
  @Fintype.card { c : Quotient (SameCycle.setoid σ) // cycleLen σ c = L }
    (by classical exact inferInstance)

section
open Classical
/-- The lengths of all orbits of `σ` sum to `Fintype.card α`. -/
theorem sum_cycleLen (σ : Perm α) :
    ∑ c : Quotient (SameCycle.setoid σ), cycleLen σ c = Fintype.card α := by
  let e : α ≃ Σ c : Quotient (SameCycle.setoid σ), { x : α // Quotient.mk (SameCycle.setoid σ) x = c } :=
    { toFun := fun x => ⟨Quotient.mk (SameCycle.setoid σ) x, ⟨x, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  rfl
end

/-- Every orbit length is at most `Fintype.card α`. -/
theorem cycleLen_le_card (σ : Perm α) (c : Quotient (SameCycle.setoid σ)) :
    cycleLen σ c ≤ Fintype.card α := by
  classical
  unfold cycleLen
  exact Fintype.card_subtype_le _

/-- Exact cycle-length spectrum certificate lemma. -/
theorem count_cycleLen_of_certificate {F : ℕ} (σ : Perm α)
    (faceOf : α → Fin F) (rep : Fin F → α) (posOf : α → ℕ) (lenOf : Fin F → ℕ)
    (hinv : ∀ x, faceOf (σ x) = faceOf x)
    (hrep : ∀ k, faceOf (rep k) = k)
    (hreach : ∀ x, (σ ^ posOf x) (rep (faceOf x)) = x)
    (hpos : ∀ x, posOf x < lenOf (faceOf x))
    (hsum : (∑ k : Fin F, lenOf k) = Fintype.card α) :
    (∀ k : Fin F, cycleLen σ (Quotient.mk (SameCycle.setoid σ) (rep k)) = lenOf k) ∧
    (∀ L : ℕ, countCycleLen σ L = (Finset.univ.filter (fun k : Fin F => lenOf k = L)).card) := by
  classical
  have hwd : ∀ x y, σ.SameCycle x y → faceOf x = faceOf y := by
    intro x y ⟨k, hk⟩
    subst hk
    exact (zpow_invariant σ faceOf hinv x k).symm
  let fwd : Quotient (SameCycle.setoid σ) → Fin F := Quotient.lift faceOf hwd
  let bwd : Fin F → Quotient (SameCycle.setoid σ) := fun k => Quotient.mk (SameCycle.setoid σ) (rep k)
  have hleft : Function.LeftInverse bwd fwd := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      change Quotient.mk (SameCycle.setoid σ) (rep (faceOf x)) = Quotient.mk (SameCycle.setoid σ) x
      apply Quotient.sound
      exact ⟨(posOf x : ℤ), by simpa [zpow_natCast] using hreach x⟩
  have hright : Function.RightInverse bwd fwd := fun k => hrep k
  let e : Quotient (SameCycle.setoid σ) ≃ Fin F := ⟨fwd, bwd, hleft, hright⟩
  have hfiber_iff : ∀ (k : Fin F) (x : α),
      Quotient.mk (SameCycle.setoid σ) x = bwd k ↔ faceOf x = k := by
    intro k x
    constructor
    · intro h
      have := congrArg fwd h
      simpa [fwd, bwd, hrep k] using this
    · intro h
      have h1 : fwd (Quotient.mk (SameCycle.setoid σ) x) = fwd (bwd k) := by
        simpa [fwd, bwd, hrep k] using h
      exact e.injective h1
  have hcycleLen_eq_fiber : ∀ k : Fin F,
      cycleLen σ (bwd k) = Fintype.card { x : α // faceOf x = k } := by
    intro k
    unfold cycleLen
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨x, (hfiber_iff k x).mp hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, (hfiber_iff k x).mpr hx⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hfiber_le : ∀ k : Fin F, Fintype.card { x : α // faceOf x = k } ≤ lenOf k := by
    intro k
    let g : { x : α // faceOf x = k } → Fin (lenOf k) :=
      fun ⟨x, hx⟩ => ⟨posOf x, hx ▸ hpos x⟩
    have hginj : Function.Injective g := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hp : posOf x = posOf y := congrArg Fin.val hxy
      apply Subtype.ext
      calc x = (σ ^ posOf x) (rep (faceOf x)) := (hreach x).symm
        _ = (σ ^ posOf y) (rep (faceOf y)) := by rw [hp, hx, hy]
        _ = y := hreach y
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective g hginj
  have hsum_fiber : (∑ k : Fin F, Fintype.card { x : α // faceOf x = k }) = Fintype.card α := by
    let part : α ≃ Σ k : Fin F, { x : α // faceOf x = k } :=
      { toFun := fun x => ⟨faceOf x, ⟨x, rfl⟩⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl }
    rw [Fintype.card_congr part, Fintype.card_sigma]
  have hfiber_eq : ∀ k : Fin F, Fintype.card { x : α // faceOf x = k } = lenOf k := by
    intro k₀
    have h1 := Finset.add_sum_erase Finset.univ (fun k : Fin F => Fintype.card { x : α // faceOf x = k })
      (Finset.mem_univ k₀)
    have h2 := Finset.add_sum_erase Finset.univ lenOf (Finset.mem_univ k₀)
    have hrest : (∑ k ∈ Finset.univ.erase k₀, Fintype.card { x : α // faceOf x = k }) ≤
        ∑ k ∈ Finset.univ.erase k₀, lenOf k :=
      Finset.sum_le_sum (fun k _ => hfiber_le k)
    have hk₀ : Fintype.card { x : α // faceOf x = k₀ } ≤ lenOf k₀ := hfiber_le k₀
    omega
  have hcl : ∀ k : Fin F, cycleLen σ (bwd k) = lenOf k := fun k => by
    rw [hcycleLen_eq_fiber k, hfiber_eq k]
  have hcl_any : ∀ c : Quotient (SameCycle.setoid σ), cycleLen σ c = lenOf (e c) := by
    intro c
    have hc : bwd (e c) = c := e.symm_apply_apply c
    conv_lhs => rw [← hc]
    exact hcl (e c)
  refine ⟨hcl, fun L => ?_⟩
  unfold countCycleLen
  have hcard : @Fintype.card { c : Quotient (SameCycle.setoid σ) // cycleLen σ c = L }
      (by classical exact inferInstance) =
      Fintype.card { k : Fin F // lenOf k = L } := by
    refine Fintype.card_congr
      { toFun := fun ⟨c, hc⟩ => ⟨e c, by rw [← hcl_any c]; exact hc⟩
        invFun := fun ⟨k, hk⟩ => ⟨bwd k, by rw [hcl k]; exact hk⟩
        left_inv := fun ⟨c, _⟩ => Subtype.ext (e.symm_apply_apply c)
        right_inv := fun ⟨k, _⟩ => Subtype.ext (e.apply_symm_apply k) }
  rw [hcard, Fintype.card_subtype]

/-- Multiplying by a transposition on the left increases `numOrbits` by at most 1. -/
theorem numOrbits_swap_mul_le (a b : α) (σ : Perm α) :
    numOrbits (Equiv.swap a b * σ) ≤ numOrbits σ + 1 := by
  classical
  by_cases hab : a = b
  · subst hab
    have h1 : Equiv.swap a a = 1 := Equiv.swap_self a
    rw [h1, one_mul]
    omega
  set τ : Perm α := Equiv.swap a b * σ
  have hstep : ∀ x, σ x ≠ a → σ x ≠ b → τ x = σ x := by
    intro x ha hb
    simp [τ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha hb]
  have hreach_ab : ∀ x y : α, σ.SameCycle x y →
      τ.SameCycle y x ∨ τ.SameCycle y a ∨ τ.SameCycle y b := by
    intro x y hsc
    rcases hsc with ⟨k, rfl⟩
    have hfin : ∃ n : ℕ, (σ ^ n) x = (σ ^ k) x := by
      have hord : 0 < orderOf σ := orderOf_pos σ
      refine ⟨(k % (orderOf σ : ℤ)).toNat, ?_⟩
      have hnn : 0 ≤ k % (orderOf σ : ℤ) := Int.emod_nonneg k (by omega)
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      have hdiv := Int.emod_add_mul_ediv k (orderOf σ : ℤ)
      calc (σ ^ (k % (orderOf σ : ℤ))) x
          = (σ ^ (k % (orderOf σ : ℤ)) * (σ ^ (orderOf σ : ℤ)) ^ (k / (orderOf σ : ℤ))) x := by
              rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
        _ = (σ ^ (k % (orderOf σ : ℤ) + (orderOf σ : ℤ) * (k / (orderOf σ : ℤ)))) x := by
              rw [zpow_add, zpow_mul]
        _ = (σ ^ k) x := by rw [hdiv]
    rcases hfin with ⟨n, hn⟩
    rw [← hn]
    clear k hn
    induction n with
    | zero => left; simp [SameCycle.refl]
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      set z := (σ ^ n) x
      by_cases hza : σ z = a
      · right; left; rw [hza]
      · by_cases hzb : σ z = b
        · right; right; rw [hzb]
        · have hstepz : τ z = σ z := hstep z hza hzb
          rw [← hstepz]
          have hτz : τ.SameCycle (τ z) z := ⟨(-1 : ℤ), by rw [zpow_neg_one]; exact τ.symm_apply_apply z⟩
          rcases ih with h1 | h2 | h3
          · left; exact hτz.trans h1
          · right; left; exact hτz.trans h2
          · right; right; exact hτz.trans h3
  have hmerge : ∀ x y, σ.SameCycle x y → ¬ τ.SameCycle x a → ¬ τ.SameCycle y a → τ.SameCycle x y := by
    intro x y hxy hxa hya
    rcases hreach_ab y x hxy.symm with h1 | h2 | h3
    · exact h1
    · exact absurd h2 hxa
    · rcases hreach_ab x y hxy with h4 | h5 | h6
      · exact h4.symm
      · exact absurd h5 hya
      · exact h3.trans h6.symm
  let qa : Quotient (SameCycle.setoid τ) := Quotient.mk (SameCycle.setoid τ) a
  let inj : Quotient (SameCycle.setoid τ) → Option (Quotient (SameCycle.setoid σ)) := fun q =>
    if q = qa then none else some (Quotient.mk (SameCycle.setoid σ) (Quotient.out q))
  have hinj : Function.Injective inj := by
    intro q₁ q₂ h
    by_cases h1 : q₁ = qa
    · by_cases h2 : q₂ = qa
      · exact h1.trans h2.symm
      · simp [inj, h1, h2] at h
    · by_cases h2 : q₂ = qa
      · simp [inj, h1, h2] at h
      · simp only [inj, h1, h2, ↓reduceIte, Option.some.injEq] at h
        have hσ : σ.SameCycle (Quotient.out q₁) (Quotient.out q₂) := Quotient.exact h
        have hna1 : ¬ τ.SameCycle (Quotient.out q₁) a := by
          intro hca
          apply h1
          rw [← Quotient.out_eq q₁]
          exact Quotient.sound hca
        have hna2 : ¬ τ.SameCycle (Quotient.out q₂) a := by
          intro hca
          apply h2
          rw [← Quotient.out_eq q₂]
          exact Quotient.sound hca
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
        exact Quotient.sound (hmerge _ _ hσ hna1 hna2)
  have hcard := Fintype.card_le_of_injective inj hinj
  simpa [numOrbits, Fintype.card_option] using hcard

/-- Multiplying by a transposition on the right increases `numOrbits` by at most 1. -/
theorem numOrbits_mul_swap_le (σ : Perm α) (a b : α) :
    numOrbits (σ * Equiv.swap a b) ≤ numOrbits σ + 1 := by
  rw [numOrbits_mul_comm]
  exact numOrbits_swap_mul_le a b σ

/-- Reflection-length bound: `numOrbits (π * ρ) ≤ numOrbits ρ + (|α| - numOrbits π)`. -/
theorem numOrbits_mul_le_add_reflLen (π ρ : Perm α) :
    numOrbits (π * ρ) ≤ numOrbits ρ + (Fintype.card α - numOrbits π) := by
  classical
  have hcycle : ∀ (c : Perm α), c.IsCycle →
      ∀ (σ : Perm α), numOrbits (c * σ) ≤ numOrbits σ + (c.supportFinset.card - 1) := by
    intro c hc
    generalize hn : c.supportFinset.card = n
    induction n using Nat.strong_induction_on generalizing c with
    | ind n ih =>
      intro σ
      rcases hc with ⟨x, hx, hsame⟩
      have hcard_ge2 : 2 ≤ c.supportFinset.card := by
        have h1 : x ∈ c.supportFinset := Perm.mem_supportFinset_iff.mpr hx
        have h2 : c x ∈ c.supportFinset := Perm.mem_supportFinset_iff.mpr (fun h => hx (c.injective h))
        calc 2 = ({x, c x} : Finset α).card := (Finset.card_pair hx.symm).symm
          _ ≤ c.supportFinset.card := Finset.card_le_card
              (Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩)
      by_cases h2 : c.supportFinset.card = 2
      · have hswap : c = Equiv.swap x (c x) := by
          ext y
          have hsub : ({x, c x} : Finset α) = c.supportFinset := by
            apply Finset.eq_of_subset_of_card_le
            · exact Finset.insert_subset_iff.mpr
                ⟨Perm.mem_supportFinset_iff.mpr hx,
                 Finset.singleton_subset_iff.mpr (Perm.mem_supportFinset_iff.mpr (fun h => hx (c.injective h)))⟩
            · rw [h2, Finset.card_pair hx.symm]
          by_cases hyx : y = x
          · subst hyx; simp
          · by_cases hycx : y = c x
            · subst hycx
              rw [Equiv.swap_apply_right]
              have hmem : c (c x) ∈ c.supportFinset :=
                Perm.mem_supportFinset_iff.mpr (fun h => hx (c.injective (c.injective h)))
              rw [← hsub, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h_eq | h_eq
              · exact h_eq
              · exact absurd (c.injective h_eq) hx
            · rw [Equiv.swap_apply_of_ne_of_ne hyx hycx]
              by_contra hny
              have hym : y ∈ ({x, c x} : Finset α) := hsub ▸ (Perm.mem_supportFinset_iff.mpr hny)
              simp [hyx, hycx] at hym
        rw [hswap, ← hn, h2]
        exact numOrbits_swap_mul_le x (c x) σ
      · set c' : Perm α := Equiv.swap x (c x) * c
        have hc_eq : c = Equiv.swap x (c x) * c' := by
          simp [c', ← mul_assoc]
        have hccx_ne_x : c (c x) ≠ x := by
          intro h
          have hsub : c.supportFinset ⊆ {x, c x} := by
            intro y hy
            have hsc := hsame (Perm.mem_supportFinset_iff.mp hy)
            rcases hsc with ⟨k, rfl⟩
            have h2k : ∀ m : ℤ, (c ^ m) x = x ∨ (c ^ m) x = c x := by
              intro m
              induction m using Int.induction_on with
              | zero => left; simp
              | succ m ihm =>
                rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
                rcases ihm with h0 | h1
                · right; rw [h0]
                · left; rw [h1, h]
              | pred m ihm =>
                have hinvx : c⁻¹ x = c x := by
                  have := congrArg (fun z => c⁻¹ z) h; simpa using this.symm
                have hinvcx : c⁻¹ (c x) = x := by simp
                rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
                rcases ihm with h0 | h1
                · right; rw [h0, hinvx]
                · left; rw [h1, hinvcx]
            rcases h2k k with h0 | h0 <;> simp [h0]
          have hle := Finset.card_le_card hsub
          have hpair : ({x, c x} : Finset α).card = 2 := Finset.card_pair hx.symm
          omega
        have hc'_supp : c'.supportFinset = c.supportFinset.erase x := by
          ext y
          simp only [Perm.mem_supportFinset_iff, Finset.mem_erase, c', Perm.mul_apply]
          by_cases hyx : y = x
          · subst hyx; simp
          · by_cases hycx : c y = x
            · constructor
              · intro _; exact ⟨hyx, fun h => hyx (h ▸ hycx)⟩
              · intro _
                rw [hycx, Equiv.swap_apply_left]
                intro heq
                exact hccx_ne_x (heq ▸ hycx)
            · have hy_ne_cx : c y ≠ c x := fun h => hyx (c.injective h)
              rw [Equiv.swap_apply_of_ne_of_ne hycx hy_ne_cx]
              simp [hyx]
        have hc'_card : c'.supportFinset.card = n - 1 := by
          rw [hc'_supp, Finset.card_erase_of_mem (Perm.mem_supportFinset_iff.mpr hx), hn]
        have hc'_cyc : c'.IsCycle := by
          refine ⟨c x, ?_, ?_⟩
          · simp only [c', Perm.mul_apply]
            have hne1 : c (c x) ≠ x := hccx_ne_x
            have hne2 : c (c x) ≠ c x := fun h => hx (c.injective h)
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            exact hne2
          · intro y hy
            have hy_mem : y ∈ c.supportFinset.erase x := hc'_supp ▸ Perm.mem_supportFinset_iff.mpr hy
            have hyx : y ≠ x := (Finset.mem_erase.mp hy_mem).1
            have hy_c : c y ≠ y := Perm.mem_supportFinset_iff.mp (Finset.mem_erase.mp hy_mem).2
            have hsc : c.SameCycle (c x) y :=
              SameCycle.trans ⟨(-1 : ℤ), by rw [zpow_neg_one]; exact c.symm_apply_apply x⟩ (hsame hy_c)
            have hex0 : ∃ m : ℕ, (c ^ m) (c x) = y := by
              rcases hsc with ⟨k, rfl⟩
              have hord : 0 < orderOf c := orderOf_pos c
              refine ⟨(k % (orderOf c : ℤ)).toNat, ?_⟩
              have hnn : 0 ≤ k % (orderOf c : ℤ) := Int.emod_nonneg k (by omega)
              rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
              have hdiv := Int.emod_add_mul_ediv k (orderOf c : ℤ)
              calc (c ^ (k % (orderOf c : ℤ))) (c x)
                  = (c ^ (k % (orderOf c : ℤ)) * (c ^ (orderOf c : ℤ)) ^ (k / (orderOf c : ℤ))) (c x) := by
                      rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
                _ = (c ^ (k % (orderOf c : ℤ) + (orderOf c : ℤ) * (k / (orderOf c : ℤ)))) (c x) := by
                      rw [zpow_add, zpow_mul]
                _ = (c ^ k) (c x) := by rw [hdiv]
            let m := Nat.find hex0
            have hm_eq : (c ^ m) (c x) = y := Nat.find_spec hex0
            have hm_avoid : ∀ j < m, (c ^ j) (c x) ≠ x := by
              intro j hj hxj
              have hper : (c ^ (j + 1)) (c x) = c x := by rw [pow_succ', Perm.mul_apply, hxj]
              have hlt : m - (j + 1) < m := by omega
              have hsm : (c ^ (m - (j + 1))) (c x) = y := by
                have hsplit : m = (m - (j + 1)) + (j + 1) := by omega
                have hspec := hm_eq
                rw [hsplit, pow_add, Perm.mul_apply, hper] at hspec
                exact hspec
              exact Nat.find_min hex0 hlt hsm
            refine ⟨(m : ℤ), ?_⟩
            rw [zpow_natCast]
            suffices ∀ j ≤ m, (c' ^ j) (c x) = (c ^ j) (c x) by rw [this m le_rfl, hm_eq]
            intro j hj
            induction j with
            | zero => simp
            | succ j ihj =>
              rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihj (by omega)]
              have hj_ne_x : (c ^ j) (c x) ≠ x := hm_avoid j (by omega)
              have hcj_ne_cx : c ((c ^ j) (c x)) ≠ c x := fun h => hj_ne_x (c.injective h)
              have hcj_ne_x : c ((c ^ j) (c x)) ≠ x := by
                by_cases hjm : j + 1 = m
                · rw [← Perm.mul_apply, ← pow_succ', hjm, hm_eq]; exact hyx
                · have := hm_avoid (j + 1) (by omega)
                  simpa [pow_succ', Perm.mul_apply] using this
              simp [c', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hcj_ne_x hcj_ne_cx]
        have hstep1 := numOrbits_swap_mul_le x (c x) (c' * σ)
        have hstep2 := ih (n - 1) (by omega) c' hc'_cyc hc'_card σ
        rw [hc_eq, mul_assoc]
        omega
  have hdisj : ∀ π : Perm α,
      numOrbits (π * ρ) ≤ numOrbits ρ + (π.cycleType.sum - Multiset.card π.cycleType) := by
    intro π
    induction π using cycle_induction_on generalizing ρ with
    | base_one => simp
    | base_cycles c hc =>
      have hct : c.cycleType = {c.supportFinset.card} := hc.cycleType
      rw [hct]
      simpa using hcycle c hc ρ
    | induction_disjoint σ₁ σ₂ hd _ ih₁ ih₂ =>
      rw [mul_assoc, hd.cycleType_mul, Multiset.sum_add, Multiset.card_add]
      have h1 := ih₁ (σ₂ * ρ)
      have h2 := ih₂ ρ
      have hle1 : Multiset.card σ₁.cycleType ≤ σ₁.cycleType.sum := by
        have : ∀ m ∈ σ₁.cycleType, 1 ≤ m := fun m hm =>
          le_trans (by decide : 1 ≤ 2) (two_le_of_mem_cycleType hm)
        simpa using Multiset.card_nsmul_le_sum this
      have hle2 : Multiset.card σ₂.cycleType ≤ σ₂.cycleType.sum := by
        have : ∀ m ∈ σ₂.cycleType, 1 ≤ m := fun m hm =>
          le_trans (by decide : 1 ≤ 2) (two_le_of_mem_cycleType hm)
        simpa using Multiset.card_nsmul_le_sum this
      omega
  have h := hdisj π
  have h1 := numOrbits_eq_card_fixedPoints_add_card_cycleType π
  have h2 := card_fixedPoints π
  have h3 := sum_cycleType_le π
  have h4 : Multiset.card π.cycleType ≤ π.cycleType.sum := by
    have : ∀ m ∈ π.cycleType, 1 ≤ m := fun m hm =>
      le_trans (by decide : 1 ≤ 2) (two_le_of_mem_cycleType hm)
    simpa using Multiset.card_nsmul_le_sum this
  omega

/-- **Proposition 1(1) (Single-Vertex Algebraic Projection Ceiling)**:
    For any return permutation `π` and any single-cycle local rotation `ρ` (`numOrbits ρ = 1`)
    on a `d`-element port set, `numOrbits (π * ρ) ≤ d + 1 - numOrbits π`. -/
theorem single_vertex_projection_ceiling (π ρ : Perm α) (hρ : numOrbits ρ = 1) :
    numOrbits (π * ρ) ≤ Fintype.card α + 1 - numOrbits π := by
  have h := numOrbits_mul_le_add_reflLen π ρ
  have hle := numOrbits_le_card π
  omega

/-- Merging two distinct cycles of `σ` by right-multiplying with `swap a b` decreases
    `numOrbits` by exactly 1. -/
theorem numOrbits_mul_swap_of_not_sameCycle (σ : Perm α) {a b : α} (h : ¬ σ.SameCycle a b) :
    numOrbits (σ * Equiv.swap a b) + 1 = numOrbits σ := by
  classical
  set σ' : Perm α := σ * Equiv.swap a b
  -- Helper: from `u`, every element in the σ-cycle of `v` (where `¬ σ.SameCycle u v`) lies in the σ'-cycle of `u`
  have hreach_cycle : ∀ u v : α, ¬ σ.SameCycle u v →
      (σ * Equiv.swap u v).SameCycle u v ∧
      ∀ y : α, σ.SameCycle v y → (σ * Equiv.swap u v).SameCycle u y := by
    intro u v huv
    set τ : Perm α := σ * Equiv.swap u v
    have hex_per : ∃ m : ℕ, (σ ^ (m + 1)) v = v := by
      have hord : 0 < orderOf σ := orderOf_pos σ
      refine ⟨orderOf σ - 1, ?_⟩
      rw [Nat.sub_add_cancel hord, pow_orderOf_eq_one, Perm.one_apply]
    let m := Nat.find hex_per
    have hm_eq : (σ ^ (m + 1)) v = v := Nat.find_spec hex_per
    have hm_ne : ∀ j < m, (σ ^ (j + 1)) v ≠ v := fun j hj => Nat.find_min hex_per hj
    have hstep : ∀ j ≤ m, (τ ^ (j + 1)) u = (σ ^ (j + 1)) v := by
      intro j hj
      induction j with
      | zero =>
        simp [τ, Perm.mul_apply]
      | succ j ih =>
        rw [pow_succ' τ (j + 1), pow_succ' σ (j + 1), Perm.mul_apply, Perm.mul_apply, ih (by omega)]
        have hne_v : (σ ^ (j + 1)) v ≠ v := hm_ne j (by omega)
        have hne_u : (σ ^ (j + 1)) v ≠ u := fun heq =>
          have hvu : σ.SameCycle v u := ⟨((j + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact heq⟩
          huv hvu.symm
        simp [τ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_u hne_v]
    have huv_τ : τ.SameCycle u v := ⟨((m + 1 : ℕ) : ℤ), by rw [zpow_natCast, hstep m le_rfl, hm_eq]⟩
    refine ⟨huv_τ, fun y hy => ?_⟩
    -- Express `y = (σ ^ (r + 1)) v` with `r ≤ m`
    have hex_n : ∃ n : ℕ, (σ ^ n) v = y := by
      rcases hy with ⟨k, rfl⟩
      have hord : 0 < orderOf σ := orderOf_pos σ
      refine ⟨(k % (orderOf σ : ℤ)).toNat, ?_⟩
      have hnn : 0 ≤ k % (orderOf σ : ℤ) := Int.emod_nonneg k (by omega)
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      have hdiv := Int.emod_add_mul_ediv k (orderOf σ : ℤ)
      calc (σ ^ (k % (orderOf σ : ℤ))) v
          = (σ ^ (k % (orderOf σ : ℤ)) * (σ ^ (orderOf σ : ℤ)) ^ (k / (orderOf σ : ℤ))) v := by
              rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
        _ = (σ ^ (k % (orderOf σ : ℤ) + (orderOf σ : ℤ) * (k / (orderOf σ : ℤ)))) v := by
              rw [zpow_add, zpow_mul]
        _ = (σ ^ k) v := by rw [hdiv]
    rcases hex_n with ⟨n, rfl⟩
    have hmod_eq : ∀ q : ℕ, (σ ^ ((m + 1) * q + n % (m + 1))) v = (σ ^ (n % (m + 1))) v := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, add_right_comm, pow_add, Perm.mul_apply, hm_eq, ih]
    have hred : (σ ^ n) v = (σ ^ (n % (m + 1))) v := by
      conv_lhs => rw [← Nat.div_add_mod n (m + 1)]
      exact hmod_eq (n / (m + 1))
    rw [hred]
    by_cases h0 : n % (m + 1) = 0
    · rw [h0, pow_zero, Perm.one_apply]; exact huv_τ
    · have hmod_lt : n % (m + 1) < m + 1 := Nat.mod_lt n (Nat.succ_pos m)
      have hr_le : n % (m + 1) - 1 ≤ m := by omega
      have hr_eq : (n % (m + 1) - 1) + 1 = n % (m + 1) := by omega
      rw [← hr_eq]
      exact ⟨(((n % (m + 1) - 1) + 1 : ℕ) : ℤ), by rw [zpow_natCast, hstep (n % (m + 1) - 1) hr_le]⟩
  have hba : ¬ σ.SameCycle b a := fun h' => h h'.symm
  have hab_σ' : σ'.SameCycle a b := (hreach_cycle a b h).1
  have hb_cyc : ∀ y, σ.SameCycle b y → σ'.SameCycle a y := (hreach_cycle a b h).2
  have ha_cyc : ∀ y, σ.SameCycle a y → σ'.SameCycle b y := by
    have := (hreach_cycle b a hba).2
    simpa [σ', Equiv.swap_comm] using this
  -- Every σ-same-cycle pair is σ'-same-cycle
  have himp : ∀ x y : α, σ.SameCycle x y → σ'.SameCycle x y := by
    intro x y hxy
    by_cases hxa : σ.SameCycle a x
    · exact (hab_σ'.trans (ha_cyc x hxa)).symm.trans (hab_σ'.trans (ha_cyc y (hxa.trans hxy)))
    · by_cases hxb : σ.SameCycle b x
      · exact (hb_cyc x hxb).symm.trans (hb_cyc y (hxb.trans hxy))
      · rcases hxy with ⟨k, rfl⟩
        have hstep_other : ∀ z : α, ¬ σ.SameCycle a z → ¬ σ.SameCycle b z →
            σ' z = σ z ∧ σ'⁻¹ z = σ⁻¹ z := by
          intro z hza hzb
          have hne_a : z ≠ a := fun heq => hza (heq ▸ Perm.SameCycle.refl σ a)
          have hne_b : z ≠ b := fun heq => hzb (heq ▸ Perm.SameCycle.refl σ b)
          have h1 : σ' z = σ z := by simp [σ', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
          have h2 : σ'⁻¹ z = σ⁻¹ z := by
            have hinv_a : σ⁻¹ z ≠ a := fun heq => hza ⟨(1 : ℤ), by rw [zpow_one, ← heq]; simp⟩
            have hinv_b : σ⁻¹ z ≠ b := fun heq => hzb ⟨(1 : ℤ), by rw [zpow_one, ← heq]; simp⟩
            apply σ'.injective
            rw [Equiv.Perm.inv_def, σ'.apply_symm_apply]
            change z = σ (Equiv.swap a b (σ⁻¹ z))
            rw [Equiv.swap_apply_of_ne_of_ne hinv_a hinv_b]
            simp
          exact ⟨h1, h2⟩
        have hzpow : ∀ m : ℤ, (σ' ^ m) x = (σ ^ m) x := by
          intro m
          induction m using Int.induction_on with
          | zero => simp
          | succ n ih =>
            have hna : ¬ σ.SameCycle a ((σ ^ (n : ℤ)) x) := fun hc =>
              hxa (hc.trans ⟨-(n : ℤ), by rw [← Perm.mul_apply, ← zpow_add]; simp⟩)
            have hnb : ¬ σ.SameCycle b ((σ ^ (n : ℤ)) x) := fun hc =>
              hxb (hc.trans ⟨-(n : ℤ), by rw [← Perm.mul_apply, ← zpow_add]; simp⟩)
            rw [add_comm, zpow_add, zpow_one, zpow_add, zpow_one]
            change σ' ((σ' ^ (n : ℤ)) x) = σ ((σ ^ (n : ℤ)) x)
            rw [ih, (hstep_other _ hna hnb).1]
          | pred n ih =>
            have hna : ¬ σ.SameCycle a ((σ ^ (-(n : ℤ))) x) := fun hc =>
              hxa (hc.trans ⟨(n : ℤ), by rw [← Perm.mul_apply, ← zpow_add]; simp⟩)
            have hnb : ¬ σ.SameCycle b ((σ ^ (-(n : ℤ))) x) := fun hc =>
              hxb (hc.trans ⟨(n : ℤ), by rw [← Perm.mul_apply, ← zpow_add]; simp⟩)
            rw [sub_eq_neg_add, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one]
            change σ'⁻¹ ((σ' ^ (-(n : ℤ))) x) = σ⁻¹ ((σ ^ (-(n : ℤ))) x)
            rw [ih, (hstep_other _ hna hnb).2]
        exact ⟨k, hzpow k⟩
  -- Define surjection from `{ q : Quotient σ // q ≠ [b] }` onto `Quotient σ'`
  let qa : Quotient (SameCycle.setoid σ) := Quotient.mk _ a
  let qb : Quotient (SameCycle.setoid σ) := Quotient.mk _ b
  have hqab : qa ≠ qb := fun heq => h (Quotient.exact heq)
  let proj : Quotient (SameCycle.setoid σ) → Quotient (SameCycle.setoid σ') :=
    Quotient.lift (Quotient.mk (SameCycle.setoid σ')) (fun x y hxy => Quotient.sound (himp x y hxy))
  let projRestr : { q : Quotient (SameCycle.setoid σ) // q ≠ qb } → Quotient (SameCycle.setoid σ') :=
    fun q => proj q.1
  have hsurj : Function.Surjective projRestr := by
    intro q'
    induction q' using Quotient.inductionOn with
    | h x =>
      by_cases hx : Quotient.mk (SameCycle.setoid σ) x = qb
      · refine ⟨⟨qa, hqab⟩, ?_⟩
        change Quotient.mk (SameCycle.setoid σ') a = Quotient.mk (SameCycle.setoid σ') x
        have hbx : σ.SameCycle b x := (Quotient.exact hx).symm
        exact Quotient.sound (hb_cyc x hbx)
      · exact ⟨⟨Quotient.mk _ x, hx⟩, rfl⟩
  have hle1 : numOrbits σ' ≤ Fintype.card { q : Quotient (SameCycle.setoid σ) // q ≠ qb } :=
    Fintype.card_le_of_surjective projRestr hsurj
  have hcard_sub : Fintype.card { q : Quotient (SameCycle.setoid σ) // q ≠ qb } + 1 = numOrbits σ := by
    have h := Fintype.card_subtype_compl (fun q : Quotient (SameCycle.setoid σ) => q = qb)
    have h1 : Fintype.card { q : Quotient (SameCycle.setoid σ) // q = qb } = 1 :=
      Fintype.card_unique
    have hne_eq : Fintype.card { q : Quotient (SameCycle.setoid σ) // ¬ q = qb } =
        Fintype.card { q : Quotient (SameCycle.setoid σ) // q ≠ qb } := rfl
    rw [hne_eq, h1] at h
    have hpos : 1 ≤ Fintype.card (Quotient (SameCycle.setoid σ)) := by
      have : Nonempty (Quotient (SameCycle.setoid σ)) := ⟨qb⟩
      exact Fintype.card_pos
    change Fintype.card { q : Quotient (SameCycle.setoid σ) // q ≠ qb } + 1 =
      Fintype.card (Quotient (SameCycle.setoid σ))
    omega
  have hle2 : numOrbits σ ≤ numOrbits σ' + 1 := by
    have := numOrbits_mul_swap_le σ' a b
    have heq : σ' * Equiv.swap a b = σ := by simp [σ', mul_assoc]
    rwa [heq] at this
  have hge : numOrbits σ' + 1 ≤ numOrbits σ := by omega
  change numOrbits σ' + 1 = numOrbits σ
  omega

/-- **Proposition 1(2) (Constructive Attainment via Spanning-Tree Merge)**:
    For any nonempty finite port set `α` and any return permutation `π : Perm α`, there exists
    a single-cycle local rotation `ρ : Perm α` (`numOrbits ρ = 1`) attaining the exact upper
    bound `numOrbits (π * ρ) = |α| + 1 - numOrbits π`. -/
theorem exists_optimal_single_cycle_projection [Nonempty α] (π : Perm α) :
    ∃ ρ : Perm α, numOrbits ρ = 1 ∧ numOrbits (π * ρ) = Fintype.card α + 1 - numOrbits π := by
  classical
  have hstep : ∀ k : ℕ, ∀ ρ : Perm α,
      numOrbits ρ = k + 1 →
      numOrbits (π * ρ) = Fintype.card α + (k + 1) - numOrbits π →
      ∃ ρ' : Perm α, numOrbits ρ' = 1 ∧ numOrbits (π * ρ') = Fintype.card α + 1 - numOrbits π := by
    intro k
    induction k with
    | zero =>
      intro ρ hρ hmul
      exact ⟨ρ, hρ, hmul⟩
    | succ k ih =>
      intro ρ hρ hmul
      -- Since numOrbits ρ = k + 2 ≥ 2, find two elements in distinct orbits of ρ
      have hex : ∃ a b : α, ¬ ρ.SameCycle a b := by
        by_contra hall
        push Not at hall
        have h1 : numOrbits ρ = 1 := by
          unfold numOrbits
          exact Fintype.card_eq_one_iff.mpr
            ⟨Quotient.mk _ (Classical.arbitrary α), fun q =>
              Quotient.inductionOn q (fun x => Quotient.sound (hall x (Classical.arbitrary α)))⟩
        omega
      rcases hex with ⟨a, b, hab⟩
      set ρ₁ : Perm α := ρ * Equiv.swap a b
      have hρ₁ : numOrbits ρ₁ = k + 1 := by
        have := numOrbits_mul_swap_of_not_sameCycle ρ hab
        change numOrbits ρ₁ + 1 = numOrbits ρ at this
        omega
      have hupper : numOrbits (π * ρ₁) ≤ Fintype.card α + (k + 1) - numOrbits π := by
        have h1 := numOrbits_mul_le_add_reflLen π ρ₁
        have hle := numOrbits_le_card π
        rw [hρ₁] at h1
        omega
      have hlower : Fintype.card α + (k + 1) - numOrbits π ≤ numOrbits (π * ρ₁) := by
        have h1 := numOrbits_mul_swap_le (π * ρ₁) a b
        have heq : (π * ρ₁) * Equiv.swap a b = π * ρ := by
          simp [ρ₁, mul_assoc]
        rw [heq, hmul] at h1
        have hle := numOrbits_le_card π
        omega
      exact ih ρ₁ hρ₁ (le_antisymm hupper hlower)
  have hpos : 1 ≤ numOrbits π := one_le_numOrbits π
  have hle := numOrbits_le_card π
  refine hstep (numOrbits π - 1) π⁻¹ ?_ ?_
  · rw [numOrbits_inv]; omega
  · rw [mul_inv_cancel, numOrbits_one]; omega

end Orbits

section SurfaceEmbeddings

/-- Dart-reversal involution `(u, v) ↦ (v, u)` on a simple graph `G`. -/
def dartSymm {V : Type*} (G : SimpleGraph V) : Perm G.Dart where
  toFun := SimpleGraph.Dart.symm
  invFun := SimpleGraph.Dart.symm
  left_inv := SimpleGraph.Dart.symm_symm
  right_inv := SimpleGraph.Dart.symm_symm

@[simp] theorem dartSymm_apply {V : Type*} (G : SimpleGraph V) (d : G.Dart) :
    dartSymm G d = d.symm := rfl

theorem dartSymm_inv {V : Type*} (G : SimpleGraph V) : (dartSymm G)⁻¹ = dartSymm G := by
  ext d <;> rfl

/-- An orientable rotation system (Heffter–Edmonds combinatorial 2-cell embedding) on `G`:
    a permutation `rho` of directed darts preserving source vertices and acting as a single
    cyclic order on the outgoing darts at every vertex. -/
structure RotationSystem {V : Type*} (G : SimpleGraph V) where
  rho : Perm G.Dart
  fst_rho : ∀ d : G.Dart, (rho d).fst = d.fst
  vertex_transitive : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → ∃ k : ℕ, (rho ^ k) d₁ = d₂

/-- Facial walk permutation `φ(u, v) = (v, ρ_v(u)) = (ρ ∘ symm)(u, v)`. -/
def RotationSystem.facePerm {V : Type*} {G : SimpleGraph V} (R : RotationSystem G) : Perm G.Dart :=
  R.rho * dartSymm G

theorem RotationSystem.facePerm_apply {V : Type*} {G : SimpleGraph V} (R : RotationSystem G) (d : G.Dart) :
    R.facePerm d = R.rho d.symm := rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Number of facial walks `F(R)` induced by rotation system `R`. -/
noncomputable def RotationSystem.faceCount (R : RotationSystem G) : ℕ :=
  numOrbits R.facePerm

/-- Number of facial walks of exact length `L` induced by rotation system `R`. -/
noncomputable def RotationSystem.faceCountOfLen (R : RotationSystem G) (L : ℕ) : ℕ :=
  countCycleLen R.facePerm L

/-- Twice the Euler genus `2g = 2 - V + E - F`. -/
noncomputable def RotationSystem.twoGenus (R : RotationSystem G) : ℤ :=
  2 - (Fintype.card V : ℤ) + (Fintype.card G.edgeSet : ℤ) - (R.faceCount : ℤ)

/-- Combinatorial orientable genus `g = (2 + E - V - F) / 2`. -/
noncomputable def RotationSystem.genus (R : RotationSystem G) : ℕ :=
  (2 + Fintype.card G.edgeSet - Fintype.card V - R.faceCount) / 2

theorem RotationSystem.facePerm_ne_self (R : RotationSystem G) (d : G.Dart) :
    R.facePerm d ≠ d := by
  intro h
  have hfst : (R.facePerm d).fst = d.fst := congrArg (fun x : G.Dart => x.fst) h
  rw [RotationSystem.facePerm_apply, R.fst_rho, SimpleGraph.Dart.fst_symm] at hfst
  exact d.snd_ne_fst hfst

theorem RotationSystem.rho_ne_self_of_two_le_deg (R : RotationSystem G)
    (d : G.Dart) (hdeg : 2 ≤ G.degree d.fst) : R.rho d ≠ d := by
  intro hfix
  have hcard : 2 ≤ (G.neighborFinset d.fst).card := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg
  have hex : ∃ w ∈ G.neighborFinset d.fst, w ≠ d.snd := by
    by_contra h
    push Not at h
    have hsub : G.neighborFinset d.fst ⊆ {d.snd} := fun w hw => Finset.mem_singleton.mpr (h w hw)
    have := Finset.card_le_card hsub
    simp at this
    omega
  rcases hex with ⟨w, hw, hne⟩
  let d' : G.Dart := ⟨(d.fst, w), (G.mem_neighborFinset d.fst w).mp hw⟩
  rcases R.vertex_transitive d d' rfl with ⟨k, hk⟩
  have hpow : ∀ n : ℕ, (R.rho ^ n) d = d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hfix]
  rw [hpow k] at hk
  have hsnd : d.snd = w := congrArg (fun x : G.Dart => x.snd) hk
  exact hne hsnd.symm

theorem RotationSystem.facePerm_sq_ne_self (R : RotationSystem G)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) (d : G.Dart) :
    R.facePerm (R.facePerm d) ≠ d := by
  intro h
  set d₁ := R.facePerm d
  have h1 : d₁.fst = d.snd := by
    rw [show d₁ = R.rho d.symm from rfl, R.fst_rho]; rfl
  have h2 : d₁.snd = d.fst := by
    have := congrArg (fun x : G.Dart => x.fst) h
    rw [RotationSystem.facePerm_apply, R.fst_rho] at this
    exact this
  have hEq : d₁ = d.symm := SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
  exact R.rho_ne_self_of_two_le_deg d.symm (hdeg d.snd) hEq

/-- In any simple graph with minimum degree ≥ 2, every facial walk has length ≥ 3. -/
theorem RotationSystem.three_le_cycleLen (R : RotationSystem G)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) (c : Quotient (SameCycle.setoid R.facePerm)) :
    3 ≤ cycleLen R.facePerm c := by
  classical
  induction c using Quotient.inductionOn with
  | h d =>
    let d1 := R.facePerm d
    let d2 := R.facePerm d1
    let s : Finset G.Dart := {d, d1, d2}
    have hne1 : d ≠ d1 := (R.facePerm_ne_self d).symm
    have hne2 : d ≠ d2 := (R.facePerm_sq_ne_self hdeg d).symm
    have hne3 : d1 ≠ d2 := (R.facePerm_ne_self d1).symm
    have hcard_s : s.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne3]
      simp [hne1, hne2]
    have hsub : s ⊆ (Finset.univ : Finset G.Dart).filter
        (fun x => Quotient.mk (SameCycle.setoid R.facePerm) x = Quotient.mk _ d) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rfl
      · exact Quotient.sound ⟨(-1 : ℤ), by rw [zpow_neg_one]; exact R.facePerm.symm_apply_apply d⟩
      · exact Quotient.sound ⟨(-2 : ℤ), by
          change ((R.facePerm ^ (2 : ℕ))⁻¹) (R.facePerm (R.facePerm d)) = d
          rw [pow_two, mul_inv_rev, Perm.mul_apply]
          simp [Equiv.Perm.inv_def]⟩
    have hcl : cycleLen R.facePerm (Quotient.mk _ d) =
        ((Finset.univ : Finset G.Dart).filter
          (fun x => Quotient.mk (SameCycle.setoid R.facePerm) x = Quotient.mk _ d)).card := by
      unfold cycleLen
      rw [Fintype.card_subtype]
    rw [hcl]
    calc 3 = s.card := hcard_s.symm
      _ ≤ _ := Finset.card_le_card hsub

/-- In any simple graph with minimum degree ≥ 2, `3 * F ≤ |D|`. -/
theorem RotationSystem.three_mul_faceCount_le_card_dart (R : RotationSystem G)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    3 * R.faceCount ≤ Fintype.card G.Dart := by
  classical
  calc 3 * R.faceCount
      = ∑ _c : Quotient (SameCycle.setoid R.facePerm), 3 := by
          simp [RotationSystem.faceCount, numOrbits, mul_comm]
    _ ≤ ∑ c : Quotient (SameCycle.setoid R.facePerm), cycleLen R.facePerm c :=
          Finset.sum_le_sum (fun c _ => R.three_le_cycleLen hdeg c)
    _ = Fintype.card G.Dart := sum_cycleLen R.facePerm

section
open Classical
/-- **Excess Identity (Degree-3 Form)**:
    `∑_c (L(c) - 3) + 3 * F = |D|`, and equivalently
    `∑_{L=0}^{|D|} (L - 3) * f_L + 3 * F = |D|`. -/
theorem RotationSystem.excess_identity_three (R : RotationSystem G)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    (∑ c : Quotient (SameCycle.setoid R.facePerm), (cycleLen R.facePerm c - 3)) + 3 * R.faceCount =
      Fintype.card G.Dart ∧
    (∑ L ∈ Finset.range (Fintype.card G.Dart + 1), (L - 3) * R.faceCountOfLen L) + 3 * R.faceCount =
      Fintype.card G.Dart := by
  have h1 : (∑ c : Quotient (SameCycle.setoid R.facePerm), (cycleLen R.facePerm c - 3)) +
      3 * R.faceCount = Fintype.card G.Dart := by
    have h3 : 3 * R.faceCount = ∑ _c : Quotient (SameCycle.setoid R.facePerm), 3 := by
      simp [RotationSystem.faceCount, numOrbits, mul_comm]
    rw [h3, ← Finset.sum_add_distrib, ← sum_cycleLen R.facePerm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have hge := R.three_le_cycleLen hdeg c
    omega
  have h2 : ∑ c : Quotient (SameCycle.setoid R.facePerm), (cycleLen R.facePerm c - 3) =
      ∑ L ∈ Finset.range (Fintype.card G.Dart + 1), (L - 3) * R.faceCountOfLen L := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := cycleLen R.facePerm)
      (t := Finset.range (Fintype.card G.Dart + 1))
      (fun c _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (cycleLen_le_card R.facePerm c)))]
    refine Finset.sum_congr rfl (fun L _ => ?_)
    have hconst : ∑ c ∈ Finset.univ.filter (fun c => cycleLen R.facePerm c = L), (cycleLen R.facePerm c - 3) =
        ∑ _c ∈ Finset.univ.filter (fun c => cycleLen R.facePerm c = L), (L - 3) :=
      Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2])
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    unfold RotationSystem.faceCountOfLen countCycleLen
    rw [Fintype.card_subtype]
  exact ⟨h1, h2 ▸ h1⟩

/-- **Excess Identity (Degree-4 Form)**:
    `∑_c (L(c) - 4) + 4 * F = |D| + f_3`, and equivalently
    `∑_{L=0}^{|D|} (L - 4) * f_L + 4 * F = |D| + f_3`. -/
theorem RotationSystem.excess_identity_four (R : RotationSystem G)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    (∑ c : Quotient (SameCycle.setoid R.facePerm), (cycleLen R.facePerm c - 4)) + 4 * R.faceCount =
      Fintype.card G.Dart + R.faceCountOfLen 3 ∧
    (∑ L ∈ Finset.range (Fintype.card G.Dart + 1), (L - 4) * R.faceCountOfLen L) + 4 * R.faceCount =
      Fintype.card G.Dart + R.faceCountOfLen 3 := by
  have h1 : (∑ c : Quotient (SameCycle.setoid R.facePerm), (cycleLen R.facePerm c - 4)) +
      4 * R.faceCount = Fintype.card G.Dart + R.faceCountOfLen 3 := by
    have h4 : 4 * R.faceCount = ∑ _c : Quotient (SameCycle.setoid R.facePerm), 4 := by
      simp [RotationSystem.faceCount, numOrbits, mul_comm]
    have hf3 : R.faceCountOfLen 3 =
        ∑ c : Quotient (SameCycle.setoid R.facePerm), (if cycleLen R.facePerm c = 3 then 1 else 0) := by
      unfold RotationSystem.faceCountOfLen countCycleLen
      rw [Fintype.card_subtype, Finset.card_filter]
    rw [h4, hf3, ← Finset.sum_add_distrib, ← sum_cycleLen R.facePerm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have hge := R.three_le_cycleLen hdeg c
    split_ifs <;> omega
  have h2 : ∑ c : Quotient (SameCycle.setoid R.facePerm), (cycleLen R.facePerm c - 4) =
      ∑ L ∈ Finset.range (Fintype.card G.Dart + 1), (L - 4) * R.faceCountOfLen L := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := cycleLen R.facePerm)
      (t := Finset.range (Fintype.card G.Dart + 1))
      (fun c _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (cycleLen_le_card R.facePerm c)))]
    refine Finset.sum_congr rfl (fun L _ => ?_)
    have hconst : ∑ c ∈ Finset.univ.filter (fun c => cycleLen R.facePerm c = L), (cycleLen R.facePerm c - 4) =
        ∑ _c ∈ Finset.univ.filter (fun c => cycleLen R.facePerm c = L), (L - 4) :=
      Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2])
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    unfold RotationSystem.faceCountOfLen countCycleLen
    rw [Fintype.card_subtype]
  exact ⟨h1, h2 ▸ h1⟩
end

/-- **Triangle Lower Bound**: in any simple graph with `δ(G) ≥ 2`, `4 * F ≤ |D| + f_3`. -/
theorem RotationSystem.four_mul_faceCount_le_card_dart_add_triangles (R : RotationSystem G)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    4 * R.faceCount ≤ Fintype.card G.Dart + R.faceCountOfLen 3 := by
  have h := (R.excess_identity_four hdeg).1
  omega

theorem card_dart_eq_two_mul_card_edgeSet (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card G.Dart = 2 * Fintype.card G.edgeSet := by
  classical
  have h1 : Fintype.card G.Dart = ∑ v : V, G.degree v := by
    let e : G.Dart ≃ Σ v : V, G.neighborSet v :=
      { toFun := fun d => ⟨d.fst, ⟨d.snd, d.adj⟩⟩
        invFun := fun ⟨v, ⟨w, h⟩⟩ => ⟨(v, w), h⟩
        left_inv := fun d => by cases d; rfl
        right_inv := fun ⟨v, ⟨w, h⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [← SimpleGraph.card_neighborSet_eq_degree]
  rw [h1, SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card]

theorem RotationSystem.three_mul_faceCount_le_two_mul_edges (R : RotationSystem G)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    3 * R.faceCount ≤ 2 * Fintype.card G.edgeSet := by
  rw [← card_dart_eq_two_mul_card_edgeSet]
  exact R.three_mul_faceCount_le_card_dart hdeg

theorem numOrbits_dartSymm (G : SimpleGraph V) [DecidableRel G.Adj] :
    numOrbits (dartSymm G) = Fintype.card G.edgeSet := by
  classical
  let fwd : Quotient (SameCycle.setoid (dartSymm G)) → G.edgeSet :=
    Quotient.lift (fun d => ⟨d.edge, d.edge_mem⟩) (by
      intro d₁ d₂ ⟨k, hk⟩
      subst hk
      exact Subtype.ext (zpow_invariant (dartSymm G) SimpleGraph.Dart.edge
        SimpleGraph.Dart.edge_symm d₁ k).symm)
  have hbij : Function.Bijective fwd := by
    constructor
    · intro q₁ q₂ h
      induction q₁ using Quotient.inductionOn with | h d₁ =>
      induction q₂ using Quotient.inductionOn with | h d₂ =>
      have hedge : d₁.edge = d₂.edge := congrArg Subtype.val h
      simp only [SimpleGraph.Dart.edge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hedge
      apply Quotient.sound
      rcases hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨0, by simpa using SimpleGraph.Dart.ext d₁ d₂ (Prod.ext h1 h2)⟩
      · exact ⟨1, by
          have : d₁.symm = d₂ := SimpleGraph.Dart.ext d₁.symm d₂ (Prod.ext h2 h1)
          simpa using this⟩
    · intro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := he
      exact ⟨Quotient.mk _ ⟨(u, v), hadj⟩, rfl⟩
  rw [numOrbits, Fintype.card_congr (Equiv.ofBijective fwd hbij)]

theorem RotationSystem.numOrbits_rho (R : RotationSystem G)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    numOrbits R.rho = Fintype.card V := by
  classical
  let fwd : Quotient (SameCycle.setoid R.rho) → V :=
    Quotient.lift (fun d => d.fst) (by
      intro d₁ d₂ ⟨k, hk⟩
      subst hk
      exact (zpow_invariant R.rho (fun d : G.Dart => d.fst) R.fst_rho d₁ k).symm)
  have hbij : Function.Bijective fwd := by
    constructor
    · intro q₁ q₂ h
      induction q₁ using Quotient.inductionOn with | h d₁ =>
      induction q₂ using Quotient.inductionOn with | h d₂ =>
      apply Quotient.sound
      rcases R.vertex_transitive d₁ d₂ h with ⟨k, hk⟩
      exact ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩
    · intro v
      have hpos : 0 < (G.neighborFinset v).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v
      rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
      exact ⟨Quotient.mk _ ⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩, rfl⟩
  rw [numOrbits, Fintype.card_congr (Equiv.ofBijective fwd hbij)]

/-- **Orientable Euler Parity Theorem**:
    For ANY finite simple graph `G` with `δ(G) ≥ 1` and ANY rotation system `R`,
    `V + E + F(R)` is even, equivalently `2 ∣ (2 - V + E - F(R))`. -/
theorem RotationSystem.euler_parity (R : RotationSystem G)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    Even (Fintype.card V + Fintype.card G.edgeSet + R.faceCount) := by
  classical
  have hmul : Perm.sign R.facePerm = Perm.sign R.rho * Perm.sign (dartSymm G) :=
    map_mul Perm.sign R.rho (dartSymm G)
  rw [sign_eq_neg_one_pow_card_add_numOrbits R.facePerm,
      sign_eq_neg_one_pow_card_add_numOrbits R.rho,
      sign_eq_neg_one_pow_card_add_numOrbits (dartSymm G),
      ← pow_add,
      R.numOrbits_rho hdeg,
      numOrbits_dartSymm G] at hmul
  change (-1 : ℤˣ) ^ (Fintype.card G.Dart + R.faceCount) =
    (-1 : ℤˣ) ^ (Fintype.card G.Dart + Fintype.card V + (Fintype.card G.Dart + Fintype.card G.edgeSet)) at hmul
  have hmod := mod_two_eq_of_neg_one_pow_eq hmul
  have hcard : Fintype.card G.Dart = 2 * Fintype.card G.edgeSet := card_dart_eq_two_mul_card_edgeSet G
  rw [Nat.even_iff]
  omega

/-- Exactness of integer Euler genus division: `2 * R.genus = 2 + E - V - F` whenever `V + F ≤ 2 + E`. -/
theorem RotationSystem.two_mul_genus (R : RotationSystem G)
    (hdeg : ∀ v : V, 1 ≤ G.degree v)
    (hle : Fintype.card V + R.faceCount ≤ 2 + Fintype.card G.edgeSet) :
    2 * R.genus = 2 + Fintype.card G.edgeSet - Fintype.card V - R.faceCount := by
  have hev := R.euler_parity hdeg
  rw [Nat.even_iff] at hev
  unfold RotationSystem.genus
  omega

/-- Exact integer identity `twoGenus = 2 * genus` whenever no `Nat` underflow occurs. -/
theorem RotationSystem.twoGenus_eq_two_mul_genus (R : RotationSystem G)
    (hdeg : ∀ v : V, 1 ≤ G.degree v)
    (hle : Fintype.card V + R.faceCount ≤ 2 + Fintype.card G.edgeSet) :
    R.twoGenus = 2 * (R.genus : ℤ) := by
  have h := R.two_mul_genus hdeg hle
  unfold RotationSystem.twoGenus
  omega

/-- General face-length ≥ 4 lower bound for triangle-free embeddings. -/
theorem RotationSystem.four_mul_faceCount_le_card_dart (R : RotationSystem G)
    (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hno3 : ∀ d : G.Dart, R.facePerm (R.facePerm (R.facePerm d)) ≠ d) :
    4 * R.faceCount ≤ Fintype.card G.Dart := by
  classical
  have hge4 : ∀ c : Quotient (SameCycle.setoid R.facePerm),
      4 ≤ cycleLen R.facePerm c := by
    intro c
    induction c using Quotient.inductionOn with
    | h d =>
      let d1 := R.facePerm d
      let d2 := R.facePerm d1
      let d3 := R.facePerm d2
      let s : Finset G.Dart := {d, d1, d2, d3}
      have h01 : d ≠ d1 := (R.facePerm_ne_self d).symm
      have h02 : d ≠ d2 := (R.facePerm_sq_ne_self hdeg d).symm
      have h03 : d ≠ d3 := (hno3 d).symm
      have h12 : d1 ≠ d2 := (R.facePerm_ne_self d1).symm
      have h13 : d1 ≠ d3 := (R.facePerm_sq_ne_self hdeg d1).symm
      have h23 : d2 ≠ d3 := (R.facePerm_ne_self d2).symm
      have hcard_s : s.card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h23]
        · simp [h12, h13]
        · simp [h01, h02, h03]
      have hsub : s ⊆ (Finset.univ : Finset G.Dart).filter
          (fun x => Quotient.mk (SameCycle.setoid R.facePerm) x = Quotient.mk _ d) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rfl
        · exact Quotient.sound ⟨(-1 : ℤ), by rw [zpow_neg_one]; exact R.facePerm.symm_apply_apply d⟩
        · exact Quotient.sound ⟨(-2 : ℤ), by
            change ((R.facePerm ^ (2 : ℕ))⁻¹) (R.facePerm (R.facePerm d)) = d
            rw [pow_two, mul_inv_rev, Perm.mul_apply]
            simp [Equiv.Perm.inv_def]⟩
        · exact Quotient.sound ⟨(-3 : ℤ), by
            change ((R.facePerm ^ (3 : ℕ))⁻¹) (R.facePerm (R.facePerm (R.facePerm d))) = d
            rw [pow_succ, pow_two, mul_inv_rev, mul_inv_rev, Perm.mul_apply, Perm.mul_apply]
            simp [Equiv.Perm.inv_def]⟩
      have hcl : cycleLen R.facePerm (Quotient.mk _ d) =
          ((Finset.univ : Finset G.Dart).filter
            (fun x => Quotient.mk (SameCycle.setoid R.facePerm) x = Quotient.mk _ d)).card := by
        unfold cycleLen; rw [Fintype.card_subtype]
      rw [hcl]
      calc 4 = s.card := hcard_s.symm
        _ ≤ _ := Finset.card_le_card hsub
  calc 4 * R.faceCount
      = ∑ _c : Quotient (SameCycle.setoid R.facePerm), 4 := by
          simp [RotationSystem.faceCount, numOrbits, mul_comm]
    _ ≤ ∑ c : Quotient (SameCycle.setoid R.facePerm), cycleLen R.facePerm c :=
          Finset.sum_le_sum (fun c _ => hge4 c)
    _ = Fintype.card G.Dart := sum_cycleLen R.facePerm

end SurfaceEmbeddings

end Cyclotomic31.CombinatorialMap
