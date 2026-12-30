import Cyclotomic31.CombinatorialMap
import Cyclotomic31.MapCheck
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Local Pentagonal Prism Law (Lemma 1)

Formalizes Lemma 1 of the paper completely without `sorry` or `native_decide`:
1. Defines the pentagonal prism `PentagonalPrism = C_5 □ K_2` on `Fin 5 × Bool`, partitioning
   distinct pairs into 10 undirected `A`-edges (pentagon edges), 5 undirected `B`-rungs, and
   30 undirected `C`-non-edges.
2. Constructs an explicit graph isomorphism `c31_neighbor_iso_prism v` between the induced
   neighborhood `C31.induce (C31.neighborSet v)` at EVERY vertex `v : Fin 31` and
   `PentagonalPrism`.
3. For ANY single-cycle local 10-rotation `ρ : Perm (Fin 5 × Bool)` (`numOrbits ρ = 1`), proves
   pure-mathematically:
   - `countA ρ + countB ρ + countC ρ = 10`
   - `countA ρ ≤ 8`
   - `countB ρ ≤ 5`
   - `3 * countA ρ + 4 * countB ρ ≤ 32`
   - `¬ (countA ρ = 7 ∧ countB ρ = 2 ∧ countC ρ = 1)` (strictly tighter than linear bounds!)
4. Links directly to any `RotationSystem C31` at every vertex `v : Fin 31`, proving
   `t_v + C_f(v) ≤ 10` (`c31_local_triangle_corners_add_C_le_ten`).
-/

namespace Cyclotomic31.PentagonalPrism

open Equiv Equiv.Perm SimpleGraph
open Cyclotomic31.CombinatorialMap
open Cyclotomic31.Data
open Cyclotomic31.MapCheck

/-- Pentagon-edge test (`A`-edge): same pentagon (`b₁ = b₂`) and adjacent in `C_5`. -/
def isAEdge (p q : Fin 5 × Bool) : Bool :=
  (p.2 == q.2) && ((q.1 == p.1 + 1) || (p.1 == q.1 + 1))

/-- Prism-rung test (`B`-edge): same `C_5` index and opposite pentagons (`b₁ ≠ b₂`). -/
def isBEdge (p q : Fin 5 × Bool) : Bool :=
  (p.1 == q.1) && (p.2 != q.2)

/-- Non-edge test (`C`-pair): distinct vertices that are neither `A`- nor `B`-adjacent. -/
def isCEdge (p q : Fin 5 × Bool) : Bool :=
  (p != q) && !(isAEdge p q) && !(isBEdge p q)

/-- The pentagonal prism graph `C_5 □ K_2` on `Fin 5 × Bool`. -/
def PentagonalPrism : SimpleGraph (Fin 5 × Bool) where
  Adj p q := isAEdge p q = true ∨ isBEdge p q = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel PentagonalPrism.Adj := fun p q =>
  inferInstanceAs (Decidable (isAEdge p q = true ∨ isBEdge p q = true))

/-- Exact ordered-pair counts on `C_5 □ K_2`: 20 directed `A`-edges (10 undirected),
    10 directed `B`-rungs (5 undirected), 60 directed `C`-non-edges (30 undirected),
    and 15 total undirected edges. -/
theorem prism_edge_counts :
    (Finset.univ.filter (fun pq : (Fin 5 × Bool) × (Fin 5 × Bool) => isAEdge pq.1 pq.2 = true)).card = 20 ∧
    (Finset.univ.filter (fun pq : (Fin 5 × Bool) × (Fin 5 × Bool) => isBEdge pq.1 pq.2 = true)).card = 10 ∧
    (Finset.univ.filter (fun pq : (Fin 5 × Bool) × (Fin 5 × Bool) => isCEdge pq.1 pq.2 = true)).card = 60 ∧
    Fintype.card PentagonalPrism.edgeSet = 15 := by
  have h1 : (Finset.univ.filter (fun pq : (Fin 5 × Bool) × (Fin 5 × Bool) => isAEdge pq.1 pq.2 = true)).card = 20 := by
    decide
  have h2 : (Finset.univ.filter (fun pq : (Fin 5 × Bool) × (Fin 5 × Bool) => isBEdge pq.1 pq.2 = true)).card = 10 := by
    decide
  have h3 : (Finset.univ.filter (fun pq : (Fin 5 × Bool) × (Fin 5 × Bool) => isCEdge pq.1 pq.2 = true)).card = 60 := by
    decide
  have h4 : Fintype.card PentagonalPrism.edgeSet = 15 := by
    have hd := card_dart_eq_two_mul_card_edgeSet PentagonalPrism
    have hdart : Fintype.card PentagonalPrism.Dart = 30 := by
      let e : PentagonalPrism.Dart ≃
          { pq : (Fin 5 × Bool) × (Fin 5 × Bool) // isAEdge pq.1 pq.2 = true ∨ isBEdge pq.1 pq.2 = true } :=
        { toFun := fun d => ⟨d.toProd, d.adj⟩
          invFun := fun ⟨pq, h⟩ => ⟨pq, h⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Fintype.card_congr e]
      decide
    omega
  exact ⟨h1, h2, h3, h4⟩

/-- The 10 cyclotomic steps `S = P_+ ∪ P_-` indexed by `Fin 5 × Bool`:
    `P_+ = (1, 2, 4, 8, 16)` and `P_- = (30, 29, 27, 23, 15)`. -/
def prismStep (p : Fin 5 × Bool) : Fin 31 :=
  match p with
  | (⟨0, _⟩, false) => ⟨1, by decide⟩
  | (⟨1, _⟩, false) => ⟨2, by decide⟩
  | (⟨2, _⟩, false) => ⟨4, by decide⟩
  | (⟨3, _⟩, false) => ⟨8, by decide⟩
  | (⟨4, _⟩, false) => ⟨16, by decide⟩
  | (⟨0, _⟩, true)  => ⟨30, by decide⟩
  | (⟨1, _⟩, true)  => ⟨29, by decide⟩
  | (⟨2, _⟩, true)  => ⟨27, by decide⟩
  | (⟨3, _⟩, true)  => ⟨23, by decide⟩
  | (⟨4, _⟩, true)  => ⟨15, by decide⟩

/-- The 31-vertex cyclotomic graph `C31 = Cay(ℤ/31ℤ, S)` with `S = {±1, ±2, ±4, ±8, ±15}`. -/
def C31 : SimpleGraph (Fin 31) where
  Adj u v := c31Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel C31.Adj := fun u v =>
  inferInstanceAs (Decidable (c31Adj u v = true))

private theorem c31Adj_add_left (v s₁ s₂ : Fin 31) :
    c31Adj (v + s₁) (v + s₂) = c31Adj s₁ s₂ := by
  unfold c31Adj
  congr 1
  have hv := v.isLt; have h1 := s₁.isLt; have h2 := s₂.isLt
  change ((v.val + s₂.val) % 31 + 31 - (v.val + s₁.val) % 31) % 31 = (s₂.val + 31 - s₁.val) % 31
  omega

private theorem c31Adj_zero_add (v s : Fin 31) :
    c31Adj v (v + s) = c31StepSet s.val := by
  unfold c31Adj
  congr 1
  have hv := v.isLt; have hs := s.isLt
  change ((v.val + s.val) % 31 + 31 - v.val) % 31 = s.val
  omega

private theorem prismStep_in_S : ∀ p : Fin 5 × Bool, c31StepSet (prismStep p).val = true := by
  decide

private theorem prismStep_injective : Function.Injective prismStep := by
  decide

private theorem prismStep_adj_iff : ∀ p q : Fin 5 × Bool,
    (c31Adj (prismStep p) (prismStep q) = true) ↔ PentagonalPrism.Adj p q := by
  decide

private theorem prismStep_surj_S : ∀ s : Fin 31, c31StepSet s.val = true →
    ∃ p : Fin 5 × Bool, prismStep p = s := by
  decide

/-- **Lemma 1(0) (Explicit Neighborhood Isomorphism)**:
    At EVERY vertex `v : Fin 31`, the induced neighborhood graph `C31Graph.induce (C31Graph.neighborSet v)`
    is isomorphic to the pentagonal prism `PentagonalPrism = C_5 □ K_2`. -/
noncomputable def c31_neighbor_iso_prism (v : Fin 31) :
    C31.induce (C31.neighborSet v) ≃g PentagonalPrism := by
  let f : (Fin 5 × Bool) → C31.neighborSet v :=
    fun p => ⟨v + prismStep p, by
      change c31Adj v (v + prismStep p) = true
      rw [c31Adj_zero_add]
      exact prismStep_in_S p⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro p₁ p₂ h
      have hval : v + prismStep p₁ = v + prismStep p₂ := congrArg Subtype.val h
      exact prismStep_injective (add_left_cancel hval)
    · rintro ⟨w, hw⟩
      have hadj : c31Adj v w = true := hw
      set s : Fin 31 := w - v
      have hs_eq : v + s = w := add_sub_cancel v w
      have hs_S : c31StepSet s.val = true := by
        rw [← c31Adj_zero_add v s, hs_eq]
        exact hadj
      rcases prismStep_surj_S s hs_S with ⟨p, hp⟩
      exact ⟨p, Subtype.ext (by simp [f, hp, hs_eq])⟩
  exact SimpleGraph.Iso.symm
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := by
        intro p q
        change (c31Adj (v + prismStep p) (v + prismStep q) = true) ↔ PentagonalPrism.Adj p q
        rw [c31Adj_add_left]
        exact prismStep_adj_iff p q }

/-! ### Local 10-Cycle Corner Counts `(A_f, B_f, C_f)` on `C_5 □ K_2` -/

/-- Number of `A`-edge (pentagon) corners in a local permutation `ρ` on `C_5 □ K_2`. -/
def countA (ρ : Perm (Fin 5 × Bool)) : ℕ :=
  (Finset.univ.filter (fun p : Fin 5 × Bool => isAEdge p (ρ p) = true)).card

/-- Number of `B`-edge (rung) corners in a local permutation `ρ` on `C_5 □ K_2`. -/
def countB (ρ : Perm (Fin 5 × Bool)) : ℕ :=
  (Finset.univ.filter (fun p : Fin 5 × Bool => isBEdge p (ρ p) = true)).card

/-- Number of `C`-non-edge corners in a local permutation `ρ` on `C_5 □ K_2`. -/
def countC (ρ : Perm (Fin 5 × Bool)) : ℕ :=
  (Finset.univ.filter (fun p : Fin 5 × Bool => isCEdge p (ρ p) = true)).card

/-- Number of steps of `ρ` crossing between the two pentagons `P_+` and `P_-`. -/
def crossCount (ρ : Perm (Fin 5 × Bool)) : ℕ :=
  (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 ≠ (ρ p).2)).card

private theorem sameCycle_of_numOrbits_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Perm α} (hρ : numOrbits ρ = 1) (x y : α) : ρ.SameCycle x y := by
  classical
  have hcard : Fintype.card (Quotient (SameCycle.setoid ρ)) = 1 := by
    unfold numOrbits at hρ
    convert hρ
  have hsub : Subsingleton (Quotient (SameCycle.setoid ρ)) :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact Quotient.exact (hsub.elim (Quotient.mk (SameCycle.setoid ρ) x) (Quotient.mk (SameCycle.setoid ρ) y))

private theorem exists_nat_pow_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Perm α} {x y : α} (h : ρ.SameCycle x y) : ∃ n : ℕ, (ρ ^ n) x = y := by
  rcases h with ⟨k, hk⟩
  have hord : 0 < orderOf ρ := orderOf_pos ρ
  refine ⟨(k % (orderOf ρ : ℤ)).toNat, ?_⟩
  have hnn : 0 ≤ k % (orderOf ρ : ℤ) := Int.emod_nonneg k (by omega)
  rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
  have hdiv := Int.emod_add_mul_ediv k (orderOf ρ : ℤ)
  calc (ρ ^ (k % (orderOf ρ : ℤ))) x
      = (ρ ^ (k % (orderOf ρ : ℤ)) * (ρ ^ (orderOf ρ : ℤ)) ^ (k / (orderOf ρ : ℤ))) x := by
          rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
    _ = (ρ ^ (k % (orderOf ρ : ℤ) + (orderOf ρ : ℤ) * (k / (orderOf ρ : ℤ)))) x := by
          rw [zpow_add, zpow_mul]
    _ = y := by rw [hdiv, hk]

/-- A single-cycle permutation on `Fin 5 × Bool` has no fixed points. -/
theorem single_cycle_ne_self {ρ : Perm (Fin 5 × Bool)} (hρ : numOrbits ρ = 1)
    (p : Fin 5 × Bool) : ρ p ≠ p := by
  intro hfix
  have hother : ∃ q : Fin 5 × Bool, q ≠ p := ⟨(p.1, !p.2), fun h => by
    have := congrArg Prod.snd h; cases p.2 <;> simp at this⟩
  rcases hother with ⟨q, hne⟩
  rcases sameCycle_of_numOrbits_eq_one hρ p q with ⟨k, hk⟩
  rw [zpow_fixed ρ hfix k] at hk
  exact hne hk.symm

/-- A single-cycle permutation on `Fin 5 × Bool` has no 2-cycles (`ρ (ρ p) ≠ p`). -/
theorem single_cycle_sq_ne_self {ρ : Perm (Fin 5 × Bool)} (hρ : numOrbits ρ = 1)
    (p : Fin 5 × Bool) : ρ (ρ p) ≠ p := by
  intro h2
  have hpow : ∀ k : ℤ, (ρ ^ k) p = p ∨ (ρ ^ k) p = ρ p := by
    intro k
    induction k using Int.induction_on with
    | zero => left; simp
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
      rcases ih with h | h
      · right; rw [h]
      · left; rw [h, h2]
    | pred n ih =>
      have hinv1 : ρ⁻¹ p = ρ p := by
        have := congrArg (fun x => ρ⁻¹ x) h2; simpa using this.symm
      have hinv2 : ρ⁻¹ (ρ p) = p := by simp
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
      rcases ih with h | h
      · right; rw [h, hinv1]
      · left; rw [h, hinv2]
  have hsub : (Finset.univ : Finset (Fin 5 × Bool)) ⊆ {p, ρ p} := by
    intro q _
    rcases sameCycle_of_numOrbits_eq_one hρ p q with ⟨k, rfl⟩
    rcases hpow k with h | h <;> simp [h]
  have hle := Finset.card_le_card hsub
  have hcard10 : (Finset.univ : Finset (Fin 5 × Bool)).card = 10 := by decide
  have hcard2 : ({p, ρ p} : Finset (Fin 5 × Bool)).card ≤ 2 := Finset.card_le_two
  omega

/-- Partition identity: for any single-cycle local 10-rotation, `A_f + B_f + C_f = 10`. -/
theorem countA_add_countB_add_countC {ρ : Perm (Fin 5 × Bool)} (hρ : numOrbits ρ = 1) :
    countA ρ + countB ρ + countC ρ = 10 := by
  have hpart : ∀ p q : Fin 5 × Bool, p ≠ q →
      (if isAEdge p q = true then 1 else 0) +
      (if isBEdge p q = true then 1 else 0) +
      (if isCEdge p q = true then 1 else 0) = 1 := by
    decide
  unfold countA countB countC
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hsum : ∑ p : Fin 5 × Bool,
      ((if isAEdge p (ρ p) = true then 1 else 0) +
       (if isBEdge p (ρ p) = true then 1 else 0) +
       (if isCEdge p (ρ p) = true then 1 else 0)) = ∑ _p : Fin 5 × Bool, 1 :=
    Finset.sum_congr rfl (fun p _ => hpart p (ρ p) (single_cycle_ne_self hρ p).symm)
  rw [hsum]
  decide

/-- Crossing parity and lower bound: for any single-cycle `ρ` on `C_5 □ K_2`, the number of
    cross-pentagon steps `crossCount ρ` is EVEN and `≥ 2`, with equal counts `false → true`
    and `true → false`. -/
theorem prism_cross_even_and_ge_two {ρ : Perm (Fin 5 × Bool)} (hρ : numOrbits ρ = 1) :
    let f2t := (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = false ∧ (ρ p).2 = true)).card
    let t2f := (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = true ∧ (ρ p).2 = false)).card
    f2t = t2f ∧ crossCount ρ = 2 * f2t ∧ Even (crossCount ρ) ∧ 2 ≤ crossCount ρ := by
  set f2t := (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = false ∧ (ρ p).2 = true)).card
  set t2f := (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = true ∧ (ρ p).2 = false)).card
  set f2f := (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = false ∧ (ρ p).2 = false)).card
  have hsrc : f2t + f2f = 5 := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = false ∧ (ρ p).2 = true))
        (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = false ∧ (ρ p).2 = false)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2.2
      have := (Finset.mem_filter.mp h2).2.2
      simp_all
    have hunion :
        (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = false ∧ (ρ p).2 = true)) ∪
        (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = false ∧ (ρ p).2 = false)) =
        Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = false) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases (ρ p).2 <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    decide
  have hdst : t2f + f2f = 5 := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = true ∧ (ρ p).2 = false))
        (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = false ∧ (ρ p).2 = false)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2.1
      have := (Finset.mem_filter.mp h2).2.1
      simp_all
    have hunion :
        (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = true ∧ (ρ p).2 = false)) ∪
        (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = false ∧ (ρ p).2 = false)) =
        Finset.univ.filter (fun p : Fin 5 × Bool => (ρ p).2 = false) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases p.2 <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hbij : (Finset.univ.filter (fun p : Fin 5 × Bool => (ρ p).2 = false)).card =
        (Finset.univ.filter (fun q : Fin 5 × Bool => q.2 = false)).card := by
      refine Finset.card_bij (fun p _ => ρ p) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; exact ρ.injective h
      · intro q hq
        refine ⟨ρ⁻¹ q, ?_, ρ.apply_symm_apply q⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        simpa using hq
    rw [hbij]
    decide
  have heq : f2t = t2f := by omega
  have hcross : crossCount ρ = f2t + t2f := by
    unfold crossCount
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = false ∧ (ρ p).2 = true))
        (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = true ∧ (ρ p).2 = false)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2.1
      have := (Finset.mem_filter.mp h2).2.1
      simp_all
    have hunion :
        (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = false ∧ (ρ p).2 = true)) ∪
        (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = true ∧ (ρ p).2 = false)) =
        Finset.univ.filter (fun p : Fin 5 × Bool => p.2 ≠ (ρ p).2) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases p.2 <;> cases (ρ p).2 <;> simp
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hf2t_pos : 1 ≤ f2t := by
    by_contra h0
    have hzero : f2t = 0 := by omega
    have hstay : ∀ p : Fin 5 × Bool, p.2 = false → (ρ p).2 = false := by
      intro p hp
      by_contra hne
      have ht : (ρ p).2 = true := by cases h : (ρ p).2 <;> simp_all
      have hmem : p ∈ Finset.univ.filter (fun x : Fin 5 × Bool => x.2 = false ∧ (ρ x).2 = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, ht⟩
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    have hstay_nat : ∀ n : ℕ, ((ρ ^ n) (0, false)).2 = false := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hstay _ ih
    rcases exists_nat_pow_of_sameCycle (sameCycle_of_numOrbits_eq_one hρ (0, false) (0, true)) with ⟨n, hn⟩
    have := hstay_nat n
    rw [hn] at this
    exact Bool.noConfusion this
  exact ⟨heq, by omega, ⟨f2t, by omega⟩, by omega⟩

/-- **Lemma 1(2a)**: `A_f ≤ 8` for every single-cycle local 10-rotation on `C_5 □ K_2`. -/
theorem prism_countA_le_eight {ρ : Perm (Fin 5 × Bool)} (hρ : numOrbits ρ = 1) :
    countA ρ ≤ 8 := by
  have hcross := (prism_cross_even_and_ge_two hρ).2.2.2
  have hdisj : Disjoint
      (Finset.univ.filter (fun p : Fin 5 × Bool => isAEdge p (ρ p) = true))
      (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 ≠ (ρ p).2)) := by
    rw [Finset.disjoint_left]
    intro p hA hC
    have h1 := (Finset.mem_filter.mp hA).2
    have h2 := (Finset.mem_filter.mp hC).2
    simp only [isAEdge, Bool.and_eq_true, beq_iff_eq] at h1
    exact h2 h1.1
  have hle : countA ρ + crossCount ρ ≤ 10 := by
    unfold countA crossCount
    rw [← Finset.card_union_of_disjoint hdisj]
    have h10 : (Finset.univ : Finset (Fin 5 × Bool)).card = 10 := by decide
    rw [← h10]
    exact Finset.card_le_univ _
  omega

/-- **Lemma 1(2b)**: `B_f ≤ 5` for every single-cycle local 10-rotation on `C_5 □ K_2`. -/
theorem prism_countB_le_five {ρ : Perm (Fin 5 × Bool)} (hρ : numOrbits ρ = 1) :
    countB ρ ≤ 5 := by
  unfold countB
  have h1 : ∀ p : Fin 5 × Bool, isBEdge p (ρ p) = true → ρ p = (p.1, !p.2) := by
    intro p hB
    simp only [isBEdge, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hB
    apply Prod.ext
    · exact hB.1.symm
    · cases hp : p.2 <;> cases hq : (ρ p).2 <;> simp_all
  have hinj : ∀ p₁ ∈ Finset.univ.filter (fun p : Fin 5 × Bool => isBEdge p (ρ p) = true),
      ∀ p₂ ∈ Finset.univ.filter (fun p : Fin 5 × Bool => isBEdge p (ρ p) = true),
      p₁.1 = p₂.1 → p₁ = p₂ := by
    intro p₁ h1' p₂ h2' hfst
    have hb1 := h1 p₁ (Finset.mem_filter.mp h1').2
    have hb2 := h1 p₂ (Finset.mem_filter.mp h2').2
    by_contra hne
    have hsnd : p₂.2 = !p₁.2 := by
      cases h1b : p₁.2 <;> cases h2b : p₂.2
      · exfalso; exact hne (Prod.ext hfst (h1b.trans h2b.symm))
      · rfl
      · rfl
      · exfalso; exact hne (Prod.ext hfst (h1b.trans h2b.symm))
    have hp2_eq : p₂ = (p₁.1, !p₁.2) := Prod.ext hfst.symm hsnd
    have hsq : ρ (ρ p₁) = p₁ := by
      rw [hb1, ← hp2_eq, hb2, hp2_eq]
      exact Prod.ext rfl (Bool.not_not p₁.2)
    exact single_cycle_sq_ne_self hρ p₁ hsq
  have hle := Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

/-- Helper: when `countC ρ = 0`, `crossCount ρ = countB ρ`. -/
private theorem crossCount_eq_countB_of_countC_zero {ρ : Perm (Fin 5 × Bool)}
    (hρ : numOrbits ρ = 1) (hC : countC ρ = 0) :
    crossCount ρ = countB ρ := by
  have hnoC : ∀ p : Fin 5 × Bool, isCEdge p (ρ p) = false := by
    intro p
    by_contra h
    have ht : isCEdge p (ρ p) = true := by cases hc : isCEdge p (ρ p) <;> simp_all
    have hpos : 0 < countC ρ := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
    omega
  have hiff : ∀ p q : Fin 5 × Bool, p ≠ q → isCEdge p q = false →
      (p.2 ≠ q.2 ↔ isBEdge p q = true) := by decide
  unfold crossCount countB
  refine congrArg Finset.card (Finset.filter_congr (fun p _ => ?_))
  exact hiff p (ρ p) (single_cycle_ne_self hρ p).symm (hnoC p)

/-- Helper: `(A_f, B_f, C_f) = (6, 4, 0)` is impossible for a single 10-cycle on `C_5 □ K_2`
    (the 4 `B`-rungs force a 4-cycle and a 6-cycle instead of a single 10-cycle). -/
theorem prism_triple_6_4_0_impossible {ρ : Perm (Fin 5 × Bool)} (hρ : numOrbits ρ = 1) :
    ¬ (countA ρ = 6 ∧ countB ρ = 4 ∧ countC ρ = 0) := by
  rintro ⟨hA, hB, hC⟩
  have hnoC : ∀ p : Fin 5 × Bool, isCEdge p (ρ p) = false := by
    intro p
    by_contra h
    have ht : isCEdge p (ρ p) = true := by cases hc : isCEdge p (ρ p) <;> simp_all
    have hpos : 0 < countC ρ := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
    omega
  have hAB : ∀ p : Fin 5 × Bool, isAEdge p (ρ p) = true ∨ isBEdge p (ρ p) = true := by
    intro p
    have hdisj : ∀ a b : Fin 5 × Bool, a ≠ b → isCEdge a b = false →
        isAEdge a b = true ∨ isBEdge a b = true := by decide
    exact hdisj p (ρ p) (single_cycle_ne_self hρ p).symm (hnoC p)
  -- The set of indices i ∈ Fin 5 carrying a B-rung step has cardinality 4, leaving a unique rung-free i₀
  let Bset : Finset (Fin 5 × Bool) := Finset.univ.filter (fun p => isBEdge p (ρ p) = true)
  let Bidx : Finset (Fin 5) := Bset.image Prod.fst
  have hB1 : ∀ p : Fin 5 × Bool, isBEdge p (ρ p) = true → ρ p = (p.1, !p.2) := by
    intro p hb
    simp only [isBEdge, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb
    exact Prod.ext hb.1.symm (by cases h1 : p.2 <;> cases h2 : (ρ p).2 <;> simp_all)
  have hBidx_card : Bidx.card = 4 := by
    rw [Finset.card_image_of_injOn]
    · exact hB
    · intro p₁ h1 p₂ h2 hfst
      have hb1 := hB1 p₁ (Finset.mem_filter.mp h1).2
      have hb2 := hB1 p₂ (Finset.mem_filter.mp h2).2
      by_contra hne
      have hp2 : p₂ = (p₁.1, !p₁.2) := Prod.ext hfst.symm (by
        cases h1b : p₁.2 <;> cases h2b : p₂.2
        · exact absurd (Prod.ext hfst (h1b.trans h2b.symm)) hne
        · rfl
        · rfl
        · exact absurd (Prod.ext hfst (h1b.trans h2b.symm)) hne)
      have hsq : ρ (ρ p₁) = p₁ := by
        rw [hb1, ← hp2, hb2, hp2]; exact Prod.ext rfl (Bool.not_not p₁.2)
      exact single_cycle_sq_ne_self hρ p₁ hsq
  have hex_i0 : ∃ i₀ : Fin 5, i₀ ∉ Bidx := by
    by_contra hall
    push Not at hall
    have : Bidx = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [this] at hBidx_card
    simp at hBidx_card
  rcases hex_i0 with ⟨i₀, hi₀⟩
  -- Every index i ≠ i₀ IS in Bidx!
  have hall_ne : ∀ i : Fin 5, i ≠ i₀ → i ∈ Bidx := by
    intro i hne
    have hsub : Bidx ⊆ Finset.univ.erase i₀ := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hi₀ (h ▸ hx), Finset.mem_univ _⟩
    have hcard_er : (Finset.univ.erase i₀).card = 4 := by simp
    have heq : Bidx = Finset.univ.erase i₀ := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  -- Helper: for any p = (i, b) with i ∈ Bidx, either ρ p = (i, !b) or ρ⁻¹ p = (i, !b)
  have hrung_inc : ∀ (i : Fin 5) (b : Bool), i ≠ i₀ →
      ρ (i, b) = (i, !b) ∨ ρ (i, !b) = (i, b) := by
    intro i b hne
    rcases Finset.mem_image.mp (hall_ne i hne) with ⟨q, hq, hqfst⟩
    have hqb := hB1 q (Finset.mem_filter.mp hq).2
    by_cases hqb2 : q.2 = b
    · left
      have hqeq : q = (i, b) := Prod.ext hqfst hqb2
      simpa [hqeq] using hqb
    · right
      have hqb2' : q.2 = !b := by cases h1 : q.2 <;> cases h2 : b <;> simp_all
      have hqeq : q = (i, !b) := Prod.ext hqfst hqb2'
      have hnb : !(!b) = b := by cases b <;> rfl
      simpa [hqeq, hnb] using hqb
  -- At (i₀, b), both outgoing ρ (i₀, b) and incoming ρ⁻¹ (i₀, b) are A-neighbors of (i₀, b)
  have hi0_nb : ∀ b : Bool,
      (ρ (i₀, b) = (i₀ + 1, b) ∨ ρ (i₀, b) = (i₀ + 4, b)) ∧
      (ρ⁻¹ (i₀, b) = (i₀ + 1, b) ∨ ρ⁻¹ (i₀, b) = (i₀ + 4, b)) := by
    intro b
    have hA_char : ∀ (x y : Fin 5) (bx by' : Bool), isAEdge (x, bx) (y, by') = true →
        by' = bx ∧ (y = x + 1 ∨ y = x + 4) := by decide
    have hnoB0 : ∀ b' : Bool, isBEdge (i₀, b') (ρ (i₀, b')) = false := by
      intro b'
      by_contra h
      have ht : isBEdge (i₀, b') (ρ (i₀, b')) = true := by cases h' : isBEdge (i₀, b') (ρ (i₀, b')) <;> simp_all
      exact hi₀ (Finset.mem_image.mpr ⟨(i₀, b'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩)
    constructor
    · have hAout : isAEdge (i₀, b) (ρ (i₀, b)) = true := by
        rcases hAB (i₀, b) with h | h
        · exact h
        · rw [hnoB0 b] at h; exact Bool.noConfusion h
      rcases hA_char i₀ (ρ (i₀, b)).1 b (ρ (i₀, b)).2 hAout with ⟨hb', hy | hy⟩
      · left; exact Prod.ext hy hb'
      · right; exact Prod.ext hy hb'
    · set q := ρ⁻¹ (i₀, b)
      have hqρ : ρ q = (i₀, b) := ρ.apply_symm_apply _
      have hAin : isAEdge q (i₀, b) = true := by
        rcases hAB q with h | h
        · rwa [hqρ] at h
        · rw [hqρ] at h
          have hq1 : q.1 = i₀ := by
            simp only [isBEdge, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
          have hnoBq := hnoB0 q.2
          have hq_eq : q = (i₀, q.2) := Prod.ext hq1 rfl
          rw [← hq_eq, hqρ] at hnoBq
          rw [hnoBq] at h; exact Bool.noConfusion h
      have hsymm : ∀ x y : Fin 5 × Bool, isAEdge x y = true → isAEdge y x = true := by decide
      rcases hA_char i₀ q.1 b q.2 (hsymm q (i₀, b) hAin) with ⟨hb', hy | hy⟩
      · left; exact Prod.ext hy hb'
      · right; exact Prod.ext hy hb'
  -- Consequently, for both k ∈ {1, 4}, (i₀ + k, b) is connected in the cycle to (i₀, b) AND to (i₀ + k, !b)!
  -- Therefore NO edge of ρ enters or leaves S = {(i₀ + 2, _), (i₀ + 3, _)}!
  let S : Finset (Fin 5 × Bool) :=
    Finset.univ.filter (fun p : Fin 5 × Bool => p.1 = i₀ + 2 ∨ p.1 = i₀ + 3)
  have hS_inv : ∀ p ∈ S, ρ p ∈ S := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hAB p with hA' | hB'
    · -- ρ p is an A-neighbor of p; if it were (i₀ + 1, p.2) or (i₀ + 4, p.2), reach contradiction!
      have hA_char : ∀ (x y : Fin 5) (bx by' : Bool), isAEdge (x, bx) (y, by') = true →
          by' = bx ∧ (y = x + 1 ∨ y = x + 4) := by decide
      rcases hA_char p.1 (ρ p).1 p.2 (ρ p).2 hA' with ⟨hb_eq, hy⟩
      -- Show (ρ p).1 cannot be i₀ + 1 or i₀ + 4
      have hnot1 : (ρ p).1 ≠ i₀ + 1 := by
        intro h1
        have hq : ρ p = (i₀ + 1, p.2) := Prod.ext h1 hb_eq
        have hne1 : i₀ + 1 ≠ i₀ := (by decide : ∀ a : Fin 5, a + 1 ≠ a) i₀
        -- (i₀, p.2) has TWO distinct cycle neighbors: ρ (i₀, p.2) and ρ⁻¹ (i₀, p.2), which MUST be {(i₀+1,p.2), (i₀+4,p.2)}
        have hdistinct : ρ (i₀, p.2) ≠ ρ⁻¹ (i₀, p.2) := fun heq => by
          have := congrArg ρ heq; simp at this; exact single_cycle_sq_ne_self hρ (i₀, p.2) this
        have hinc_i0 : ρ (i₀, p.2) = (i₀ + 1, p.2) ∨ ρ⁻¹ (i₀, p.2) = (i₀ + 1, p.2) := by
          rcases hi0_nb p.2 with ⟨ho1 | ho4, hi1 | hi4⟩
          · left; exact ho1
          · left; exact ho1
          · right; exact hi1
          · exfalso; exact hdistinct (ho4.trans hi4.symm)
        -- Also at (i₀ + 1, p.2), one of ρ / ρ⁻¹ is (i₀ + 1, !p.2)!
        rcases hrung_inc (i₀ + 1) p.2 hne1 with hr_out | hr_in
        · rcases hinc_i0 with ho | hi
          · have hp0 : p = (i₀, p.2) := ρ.injective (hq.trans ho.symm)
            have hp01 : p.1 = i₀ := congrArg Prod.fst hp0
            rw [hp01] at hp
            exact (by decide : ∀ a : Fin 5, ¬ (a = a + 2 ∨ a = a + 3)) i₀ hp
          · have hρ1 : ρ (i₀ + 1, p.2) = (i₀, p.2) := by
              have := congrArg ρ hi; simpa using this.symm
            rw [hr_out] at hρ1
            have := congrArg Prod.fst hρ1; exact hne1 this
        · have hp1 : p = (i₀ + 1, !p.2) := ρ.injective (hq.trans hr_in.symm)
          have hp11 : p.1 = i₀ + 1 := congrArg Prod.fst hp1
          rw [hp11] at hp
          exact (by decide : ∀ a : Fin 5, ¬ (a + 1 = a + 2 ∨ a + 1 = a + 3)) i₀ hp
      have hnot4 : (ρ p).1 ≠ i₀ + 4 := by
        intro h4
        have hq : ρ p = (i₀ + 4, p.2) := Prod.ext h4 hb_eq
        have hne4 : i₀ + 4 ≠ i₀ := (by decide : ∀ a : Fin 5, a + 4 ≠ a) i₀
        have hdistinct : ρ (i₀, p.2) ≠ ρ⁻¹ (i₀, p.2) := fun heq => by
          have := congrArg ρ heq; simp at this; exact single_cycle_sq_ne_self hρ (i₀, p.2) this
        have hinc_i0 : ρ (i₀, p.2) = (i₀ + 4, p.2) ∨ ρ⁻¹ (i₀, p.2) = (i₀ + 4, p.2) := by
          rcases hi0_nb p.2 with ⟨ho1 | ho4, hi1 | hi4⟩
          · exfalso; exact hdistinct (ho1.trans hi1.symm)
          · right; exact hi4
          · left; exact ho4
          · left; exact ho4
        rcases hrung_inc (i₀ + 4) p.2 hne4 with hr_out | hr_in
        · rcases hinc_i0 with ho | hi
          · have hp0 : p = (i₀, p.2) := ρ.injective (hq.trans ho.symm)
            have hp01 : p.1 = i₀ := congrArg Prod.fst hp0
            rw [hp01] at hp
            exact (by decide : ∀ a : Fin 5, ¬ (a = a + 2 ∨ a = a + 3)) i₀ hp
          · have hρ4 : ρ (i₀ + 4, p.2) = (i₀, p.2) := by
              have := congrArg ρ hi; simpa using this.symm
            rw [hr_out] at hρ4
            have := congrArg Prod.fst hρ4; exact hne4 this
        · have hp4 : p = (i₀ + 4, !p.2) := ρ.injective (hq.trans hr_in.symm)
          have hp41 : p.1 = i₀ + 4 := congrArg Prod.fst hp4
          rw [hp41] at hp
          exact (by decide : ∀ a : Fin 5, ¬ (a + 4 = a + 2 ∨ a + 4 = a + 3)) i₀ hp
      -- Combine hp (p.1 = i₀ + 2 ∨ i₀ + 3), hy ((ρ p).1 = p.1 + 1 ∨ p.1 + 4), hnot1, hnot4
      have hfin5 : ∀ (a x y : Fin 5), (x = a + 2 ∨ x = a + 3) → (y = x + 1 ∨ y = x + 4) →
          y ≠ a + 1 → y ≠ a + 4 → (y = a + 2 ∨ y = a + 3) := by decide
      exact hfin5 i₀ p.1 (ρ p).1 hp hy hnot1 hnot4
    · -- B-step keeps the first coordinate unchanged!
      have h1 := hB1 p hB'
      rw [h1]; exact hp
  -- S is ρ-invariant, contains (i₀ + 2, false), does NOT contain (i₀, false) => contradicts numOrbits ρ = 1!
  have hS_nat : ∀ n : ℕ, (ρ ^ n) (i₀ + 2, false) ∈ S := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hS_inv _ ih
  rcases exists_nat_pow_of_sameCycle (sameCycle_of_numOrbits_eq_one hρ (i₀ + 2, false) (i₀, false)) with ⟨n, hn⟩
  have hmem := hS_nat n
  rw [hn] at hmem
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact (by decide : ∀ a : Fin 5, ¬ (a = a + 2 ∨ a = a + 3)) i₀ hmem

/-- **Lemma 1(2c)**: `3 * A_f + 4 * B_f ≤ 32` for every single-cycle local 10-rotation on `C_5 □ K_2`. -/
theorem prism_threeA_add_fourB_le_32 {ρ : Perm (Fin 5 × Bool)} (hρ : numOrbits ρ = 1) :
    3 * countA ρ + 4 * countB ρ ≤ 32 := by
  have hsum := countA_add_countB_add_countC hρ
  have hA := prism_countA_le_eight hρ
  have hB := prism_countB_le_five hρ
  by_contra hgt
  have hC0 : countC ρ = 0 := by omega
  have hev_cross := (prism_cross_even_and_ge_two hρ).2.2.1
  rw [crossCount_eq_countB_of_countC_zero hρ hC0, Nat.even_iff] at hev_cross
  -- Only remaining case with countC = 0, Even countB, countA ≤ 8, countB ≤ 5, 3A + 4B > 32 is (6, 4, 0)!
  have h640 : countA ρ = 6 ∧ countB ρ = 4 ∧ countC ρ = 0 := by omega
  exact prism_triple_6_4_0_impossible hρ h640

/-- Finite 5-cycle Hamiltonian path lemma: in `C_5`, NO Hamiltonian path `(v₀, v₁, v₂, v₃, v₄)`
    between adjacent endpoints `v₀` and `v₄` has exactly 3 `C_5`-edges and 1 non-edge, and every
    4-edge Hamiltonian path in `C_5` has adjacent endpoints! -/
private theorem c5_ham_path_facts :
    (∀ v₀ v₁ v₂ v₃ v₄ : Fin 5,
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₀ ≠ v₄ →
      v₁ ≠ v₂ → v₁ ≠ v₃ → v₁ ≠ v₄ → v₂ ≠ v₃ → v₂ ≠ v₄ → v₃ ≠ v₄ →
      (v₁ = v₀ + 1 ∨ v₀ = v₁ + 1) →
      (v₂ = v₁ + 1 ∨ v₁ = v₂ + 1) →
      (v₃ = v₂ + 1 ∨ v₂ = v₃ + 1) →
      (v₄ = v₃ + 1 ∨ v₃ = v₄ + 1) →
      (v₄ = v₀ + 1 ∨ v₀ = v₄ + 1)) ∧
    (∀ v₀ v₁ v₂ v₃ v₄ : Fin 5,
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₀ ≠ v₄ →
      v₁ ≠ v₂ → v₁ ≠ v₃ → v₁ ≠ v₄ → v₂ ≠ v₃ → v₂ ≠ v₄ → v₃ ≠ v₄ →
      (v₄ = v₀ + 1 ∨ v₀ = v₄ + 1) →
      (if v₁ = v₀ + 1 ∨ v₀ = v₁ + 1 then (1 : ℕ) else 0) +
      (if v₂ = v₁ + 1 ∨ v₁ = v₂ + 1 then (1 : ℕ) else 0) +
      (if v₃ = v₂ + 1 ∨ v₂ = v₃ + 1 then (1 : ℕ) else 0) +
      (if v₄ = v₃ + 1 ∨ v₃ = v₄ + 1 then (1 : ℕ) else 0) ≠ 3) := by
  constructor
  · intro v₀ v₁ v₂ v₃ v₄ h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 ha1 ha2 ha3 ha4
    -- Shift by -v₀ so only 4 variables (Fin 5)^4 = 625 cases!
    have hshift : ∀ a b c d : Fin 5,
        (0 : Fin 5) ≠ a → (0 : Fin 5) ≠ b → (0 : Fin 5) ≠ c → (0 : Fin 5) ≠ d →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (a = 1 ∨ (0 : Fin 5) = a + 1) →
        (b = a + 1 ∨ a = b + 1) →
        (c = b + 1 ∨ b = c + 1) →
        (d = c + 1 ∨ c = d + 1) →
        (d = 1 ∨ (0 : Fin 5) = d + 1) := by decide
    have hadj_sub : ∀ w x y : Fin 5, (y = x + 1 ∨ x = y + 1) →
        (y - w = (x - w) + 1 ∨ (x - w) = (y - w) + 1) := by decide
    have hres := hshift (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) (v₄ - v₀)
      (fun h => h01 (sub_eq_zero.mp h.symm).symm)
      (fun h => h02 (sub_eq_zero.mp h.symm).symm)
      (fun h => h03 (sub_eq_zero.mp h.symm).symm)
      (fun h => h04 (sub_eq_zero.mp h.symm).symm)
      (fun h => h12 (by have := congrArg (· + v₀) h; simpa using this))
      (fun h => h13 (by have := congrArg (· + v₀) h; simpa using this))
      (fun h => h14 (by have := congrArg (· + v₀) h; simpa using this))
      (fun h => h23 (by have := congrArg (· + v₀) h; simpa using this))
      (fun h => h24 (by have := congrArg (· + v₀) h; simpa using this))
      (fun h => h34 (by have := congrArg (· + v₀) h; simpa using this))
      (by simpa using hadj_sub v₀ v₀ v₁ ha1)
      (hadj_sub v₀ v₁ v₂ ha2)
      (hadj_sub v₀ v₂ v₃ ha3)
      (hadj_sub v₀ v₃ v₄ ha4)
    have hback : ∀ a b : Fin 5, (b - a = 1 ∨ (0 : Fin 5) = (b - a) + 1) →
        (b = a + 1 ∨ a = b + 1) := by decide
    exact hback v₀ v₄ hres
  · intro v₀ v₁ v₂ v₃ v₄ h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 h04a
    let adj5 (x y : Fin 5) : Bool := (y == x + 1) || (x == y + 1)
    have hshift : ∀ a b c d : Fin 5,
        (0 : Fin 5) ≠ a → (0 : Fin 5) ≠ b → (0 : Fin 5) ≠ c → (0 : Fin 5) ≠ d →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        adj5 0 d = true →
        cond (adj5 0 a) (1 : ℕ) 0 + cond (adj5 a b) (1 : ℕ) 0 +
        cond (adj5 b c) (1 : ℕ) 0 + cond (adj5 c d) (1 : ℕ) 0 ≠ 3 := by decide
    have hadj_iff : ∀ x y : Fin 5, adj5 x y = true ↔ (y = x + 1 ∨ x = y + 1) := by decide
    have hcond_eq : ∀ x y : Fin 5, cond (adj5 x y) (1 : ℕ) 0 =
        if (y = x + 1 ∨ x = y + 1) then (1 : ℕ) else 0 := by
      intro x y
      by_cases h : y = x + 1 ∨ x = y + 1
      · simp [h, (hadj_iff x y).mpr h]
      · have hf : adj5 x y = false := by cases ha : adj5 x y <;> simp_all [hadj_iff]
        simp [h, hf]
    have hiff : ∀ w x y : Fin 5, (y - w = (x - w) + 1 ∨ (x - w) = (y - w) + 1) ↔
        (y = x + 1 ∨ x = y + 1) := by decide
    have hiff0 : (v₁ - v₀ = 1 ∨ (0 : Fin 5) = (v₁ - v₀) + 1) ↔ (v₁ = v₀ + 1 ∨ v₀ = v₁ + 1) := by
      simpa using hiff v₀ v₀ v₁
    have hres := hshift (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) (v₄ - v₀)
      (fun h => h01 (sub_eq_zero.mp h.symm).symm)
      (fun h => h02 (sub_eq_zero.mp h.symm).symm)
      (fun h => h03 (sub_eq_zero.mp h.symm).symm)
      (fun h => h04 (sub_eq_zero.mp h.symm).symm)
      (fun h => h12 (by have := congrArg (· + v₀) h; simpa using this))
      (fun h => h13 (by have := congrArg (· + v₀) h; simpa using this))
      (fun h => h14 (by have := congrArg (· + v₀) h; simpa using this))
      (fun h => h23 (by have := congrArg (· + v₀) h; simpa using this))
      (fun h => h24 (by have := congrArg (· + v₀) h; simpa using this))
      (fun h => h34 (by have := congrArg (· + v₀) h; simpa using this))
      ((hadj_iff 0 (v₄ - v₀)).mpr (by simpa using (hiff v₀ v₀ v₄).mpr h04a))
    simp only [hcond_eq] at hres
    simpa [hiff0, hiff v₀] using hres

/-- **Lemma 1(3)**: `(A_f, B_f, C_f) = (7, 2, 1)` is strictly impossible for ANY single-cycle
    local 10-rotation on `C_5 □ K_2`, even though `3(7) + 4(2) = 29 ≤ 32`. -/
theorem prism_triple_7_2_1_impossible {ρ : Perm (Fin 5 × Bool)} (hρ : numOrbits ρ = 1) :
    ¬ (countA ρ = 7 ∧ countB ρ = 2 ∧ countC ρ = 1) := by
  rintro ⟨hA, hB, hC⟩
  -- Step 1: Extract the unique C-step p₀ → ρ p₀; parity forces p₀.2 = (ρ p₀).2!
  rcases Finset.card_eq_one.mp hC with ⟨p₀, hp₀_set⟩
  have hp₀C : isCEdge p₀ (ρ p₀) = true := by
    have hmem : p₀ ∈ Finset.univ.filter (fun p : Fin 5 × Bool => isCEdge p (ρ p) = true) := by
      rw [hp₀_set]; exact Finset.mem_singleton_self p₀
    exact (Finset.mem_filter.mp hmem).2
  have hother_noC : ∀ p : Fin 5 × Bool, p ≠ p₀ → isCEdge p (ρ p) = false := by
    intro p hne
    by_contra h
    have ht : isCEdge p (ρ p) = true := by cases hc : isCEdge p (ρ p) <;> simp_all
    have hmem : p ∈ Finset.univ.filter (fun q : Fin 5 × Bool => isCEdge q (ρ q) = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    rw [hp₀_set, Finset.mem_singleton] at hmem
    exact hne hmem
  have hcross_eq : crossCount ρ = countB ρ + (if p₀.2 ≠ (ρ p₀).2 then 1 else 0) := by
    have hB_cross : ∀ p : Fin 5 × Bool, isBEdge p (ρ p) = true → p.2 ≠ (ρ p).2 := by
      intro p h; simp only [isBEdge, Bool.and_eq_true, bne_iff_ne] at h; exact h.2
    have hA_same : ∀ p : Fin 5 × Bool, isAEdge p (ρ p) = true → p.2 = (ρ p).2 := by
      intro p h; simp only [isAEdge, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
    have hpart : ∀ p q : Fin 5 × Bool, p ≠ q → isCEdge p q = false →
        (p.2 ≠ q.2 ↔ isBEdge p q = true) := by decide
    have hp₀_notB : isBEdge p₀ (ρ p₀) = false := by
      have : ∀ a b : Fin 5 × Bool, isCEdge a b = true → isBEdge a b = false := by decide
      exact this p₀ (ρ p₀) hp₀C
    unfold crossCount countB
    simp only [Finset.card_filter]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
    have hrest : ∑ p ∈ Finset.univ.erase p₀, (if p.2 ≠ (ρ p).2 then 1 else 0) =
        ∑ p ∈ Finset.univ.erase p₀, (if isBEdge p (ρ p) = true then 1 else 0) := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hne := (Finset.mem_erase.mp hp).1
      simp only [hpart p (ρ p) (single_cycle_ne_self hρ p).symm (hother_noC p hne)]
    rw [hrest, hp₀_notB]
    simp; omega
  have hcross_info := prism_cross_even_and_ge_two hρ
  have hp₀_same : p₀.2 = (ρ p₀).2 := by
    by_contra hne
    have h3 : crossCount ρ = 3 := by simp [hcross_eq, hB, hne]
    have hev := hcross_info.2.2.1
    rw [h3, Nat.even_iff] at hev
    omega
  have hcross2 : crossCount ρ = 2 := by simp [hcross_eq, hB, hp₀_same]
  -- Step 2: Therefore f2t = t2f = 1; EVERY crossing step is a B-rung, one exiting b₀ and one entering b₀!
  set b₀ : Bool := p₀.2
  have hcross_is_B : ∀ p : Fin 5 × Bool, p.2 ≠ (ρ p).2 → isBEdge p (ρ p) = true := by
    intro p hne
    have hnp0 : p ≠ p₀ := fun h => hne (h ▸ hp₀_same)
    have hpart : ∀ a b : Fin 5 × Bool, a ≠ b → isCEdge a b = false → a.2 ≠ b.2 →
        isBEdge a b = true := by decide
    exact hpart p (ρ p) (single_cycle_ne_self hρ p).symm (hother_noC p hnp0) hne
  have hB1 : ∀ p : Fin 5 × Bool, isBEdge p (ρ p) = true → ρ p = (p.1, !p.2) := by
    intro p hb
    simp only [isBEdge, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb
    exact Prod.ext hb.1.symm (by cases h1 : p.2 <;> cases h2 : (ρ p).2 <;> simp_all)
  -- There is a unique exit from b₀ (say u₂ = (i₂, b₀) ↦ (i₂, !b₀)) and unique exit from !b₀ (say u₁ = (i₁, !b₀) ↦ (i₁, b₀))
  have hf2t_one : (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = false ∧ (ρ p).2 = true)).card = 1 := by
    have := hcross_info.2.1; omega
  have ht2f_one : (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = true ∧ (ρ p).2 = false)).card = 1 := by
    have := hcross_info.1; omega
  have hexit_b0 : (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = b₀ ∧ (ρ p).2 = !b₀)).card = 1 := by
    cases hb : b₀ <;> simpa [hb] using (by first | exact hf2t_one | exact ht2f_one)
  have hexit_nb0 : (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = !b₀ ∧ (ρ p).2 = b₀)).card = 1 := by
    cases hb : b₀ <;> simpa [hb] using (by first | exact ht2f_one | exact hf2t_one)
  rcases Finset.card_eq_one.mp hexit_b0 with ⟨u₂, hu₂_set⟩
  rcases Finset.card_eq_one.mp hexit_nb0 with ⟨u₁, hu₁_set⟩
  have hu₂_mem := Finset.mem_filter.mp (hu₂_set ▸ Finset.mem_singleton_self u₂)
  have hu₁_mem := Finset.mem_filter.mp (hu₁_set ▸ Finset.mem_singleton_self u₁)
  have hu₂_cross : u₂.2 ≠ (ρ u₂).2 := by rw [hu₂_mem.2.1, hu₂_mem.2.2]; cases b₀ <;> decide
  have hu₁_cross : u₁.2 ≠ (ρ u₁).2 := by rw [hu₁_mem.2.1, hu₁_mem.2.2]; cases b₀ <;> decide
  have hρu₂ : ρ u₂ = (u₂.1, !b₀) := by
    have := hB1 u₂ (hcross_is_B u₂ hu₂_cross); rwa [hu₂_mem.2.1] at this
  have hρu₁ : ρ u₁ = (u₁.1, b₀) := by
    have := hB1 u₁ (hcross_is_B u₁ hu₁_cross)
    rw [hu₁_mem.2.1] at this
    simpa using this
  -- Step 3: Since ρ is a single 10-cycle with only 2 crossings, the iterates starting at ρ u₁ = (u₁.1, b₀)
  -- must stay in b₀ for 4 steps until u₂, then cross to ρ u₂ = (u₂.1, !b₀), then stay in !b₀ for 4 steps until u₁!
  -- First prove every orbit of a single 10-cycle has all 10 iterates `(ρ ^ k) x` (`0 ≤ k < 10`) distinct!
  have hall_10 : ∀ (x : Fin 5 × Bool) (a b : Fin 10), a ≠ b → (ρ ^ a.val) x ≠ (ρ ^ b.val) x := by
    intro x a b hab heq
    have hlt : a.val < b.val ∨ b.val < a.val := Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h))
    have hper : ∃ d : ℕ, 0 < d ∧ d < 10 ∧ (ρ ^ d) x = x := by
      rcases hlt with h | h
      · refine ⟨b.val - a.val, by omega, by omega, ?_⟩
        apply (ρ ^ a.val).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
        exact heq.symm
      · refine ⟨a.val - b.val, by omega, by omega, ?_⟩
        apply (ρ ^ b.val).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
        exact heq
    rcases hper with ⟨d, hd0, hd10, hpd⟩
    have h1 : ∀ y : Fin 5 × Bool, ∃ r < d, (ρ ^ r) x = y := by
      intro y
      rcases exists_nat_pow_of_sameCycle (sameCycle_of_numOrbits_eq_one hρ x y) with ⟨n, hn⟩
      refine ⟨n % d, Nat.mod_lt n hd0, ?_⟩
      rw [← hn]
      have hmod : ∀ q : ℕ, (ρ ^ (d * q + n % d)) x = (ρ ^ (n % d)) x := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, add_right_comm, pow_add, Perm.mul_apply, hpd, ih]
      conv_rhs => rw [← Nat.div_add_mod n d]
      exact (hmod (n / d)).symm
    let g : Fin d → Fin 5 × Bool := fun r => (ρ ^ r.val) x
    have hsurj : Function.Surjective g := fun y => by
      rcases h1 y with ⟨r, hr, hry⟩; exact ⟨⟨r, hr⟩, hry⟩
    have hle := Fintype.card_le_of_surjective g hsurj
    have h10 : Fintype.card (Fin 5 × Bool) = 10 := by decide
    rw [h10, Fintype.card_fin] at hle
    omega
  -- Locate the unique index m : Fin 10 where (ρ ^ m) (ρ u₁) = u₂
  have hex_m : ∃ m : Fin 10, (ρ ^ m.val) (ρ u₁) = u₂ := by
    let g : Fin 10 → Fin 5 × Bool := fun k => (ρ ^ k.val) (ρ u₁)
    have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun a b h => by
        by_contra hne; exact hall_10 (ρ u₁) a b hne h, by decide⟩
    exact hbij.2 u₂
  rcases hex_m with ⟨m, hm⟩
  -- For all k < m, (ρ ^ k) (ρ u₁) has second coordinate b₀; for all k with m < k < 10, second coordinate !b₀!
  have hstay_b0 : ∀ k : ℕ, k ≤ m.val → ((ρ ^ k) (ρ u₁)).2 = b₀ := by
    intro k hk
    induction k with
    | zero => simp [hρu₁]
    | succ k ih =>
      have hk_lt : k < m.val := by omega
      have hprev : ((ρ ^ k) (ρ u₁)).2 = b₀ := ih (by omega)
      have hne_u2 : (ρ ^ k) (ρ u₁) ≠ u₂ := fun h =>
        hall_10 (ρ u₁) ⟨k, by omega⟩ m (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega) (h.trans hm.symm)
      rw [pow_succ', Perm.mul_apply]
      by_contra hne_b0
      have hnb0 : (ρ ((ρ ^ k) (ρ u₁))).2 = !b₀ := by
        cases h1 : b₀ <;> cases h2 : (ρ ((ρ ^ k) (ρ u₁))).2 <;> simp_all
      have hmem : (ρ ^ k) (ρ u₁) ∈ Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = b₀ ∧ (ρ p).2 = !b₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev, hnb0⟩
      rw [hu₂_set, Finset.mem_singleton] at hmem
      exact hne_u2 hmem
  have hstay_nb0 : ∀ k : ℕ, m.val < k → k < 10 → ((ρ ^ k) (ρ u₁)).2 = !b₀ := by
    intro k hk1 hk2
    have hdiff : ∀ j : ℕ, m.val + 1 + j < 10 → ((ρ ^ (m.val + 1 + j)) (ρ u₁)).2 = !b₀ := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [add_zero, pow_succ', Perm.mul_apply, hm, hρu₂]
      | succ j ih =>
        intro hlt
        have hprev : ((ρ ^ (m.val + 1 + j)) (ρ u₁)).2 = !b₀ := ih (by omega)
        have hne_u1 : (ρ ^ (m.val + 1 + j)) (ρ u₁) ≠ u₁ := by
          intro h
          have h9 : (ρ ^ (m.val + 1 + j + 1)) (ρ u₁) = ρ u₁ := by
            rw [pow_succ', Perm.mul_apply, h]
          have hne0 : (⟨m.val + 1 + j + 1, hlt⟩ : Fin 10) ≠ 0 := by
            intro heq; have := congrArg Fin.val heq; simp at this
          exact hall_10 (ρ u₁) ⟨m.val + 1 + j + 1, hlt⟩ 0 hne0 (by simpa using h9)
        rw [show m.val + 1 + (j + 1) = (m.val + 1 + j) + 1 by omega, pow_succ', Perm.mul_apply]
        by_contra hne_nb0
        have hb0' : (ρ ((ρ ^ (m.val + 1 + j)) (ρ u₁))).2 = b₀ := by
          cases h1 : b₀ <;> cases h2 : (ρ ((ρ ^ (m.val + 1 + j)) (ρ u₁))).2 <;> simp_all
        have hmem : (ρ ^ (m.val + 1 + j)) (ρ u₁) ∈ Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = !b₀ ∧ (ρ p).2 = b₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev, hb0'⟩
        rw [hu₁_set, Finset.mem_singleton] at hmem
        exact hne_u1 hmem
    have hkeq : k = m.val + 1 + (k - (m.val + 1)) := by omega
    rw [hkeq]
    exact hdiff (k - (m.val + 1)) (by omega)
  -- Since there are exactly 5 vertices with second coordinate b₀, we MUST have m.val = 4!
  have hm4 : m.val = 4 := by
    let g : Fin 10 → Fin 5 × Bool := fun k => (ρ ^ k.val) (ρ u₁)
    have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun a b h => by
        by_contra hne; exact hall_10 (ρ u₁) a b hne h, by decide⟩
    have hcard5 : (Finset.univ.filter (fun k : Fin 10 => (g k).2 = b₀)).card = 5 := by
      have h1 : (Finset.univ.filter (fun k : Fin 10 => (g k).2 = b₀)).card =
          (Finset.univ.filter (fun p : Fin 5 × Bool => p.2 = b₀)).card := by
        refine Finset.card_bij (fun k _ => g k) ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
        · intro k₁ _ k₂ _ h; exact hbij.1 h
        · intro p hp
          rcases hbij.2 p with ⟨k, rfl⟩
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
      rw [h1]; cases b₀ <;> decide
    have hset : Finset.univ.filter (fun k : Fin 10 => (g k).2 = b₀) =
        Finset.univ.filter (fun k : Fin 10 => k.val ≤ m.val) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hb
        by_contra hgt
        have hnb := hstay_nb0 k.val (by omega) k.isLt
        change (g k).2 = !b₀ at hnb
        rw [hb] at hnb
        cases b₀ <;> simp at hnb
      · intro hle
        exact hstay_b0 k.val hle
    rw [hset] at hcard5
    have hle_card : ∀ n : Fin 10, (Finset.univ.filter (fun k : Fin 10 => k.val ≤ n.val)).card = n.val + 1 := by
      decide
    rw [hle_card m] at hcard5
    omega
  -- Now look at the 5 vertices in !b₀: indices 5, 6, 7, 8, 9 (and 9 is u₁!), and the 5 vertices in b₀: indices 0, 1, 2, 3, 4 (and 4 is u₂!)
  have hu1_9 : (ρ ^ 9) (ρ u₁) = u₁ := by
    have h10 : (ρ ^ 10) (ρ u₁) = ρ u₁ := by
      -- Since all 10 iterates are distinct on a 10-element set, ρ^10 = id on ρ u₁!
      let g : Fin 10 → Fin 5 × Bool := fun k => (ρ ^ k.val) (ρ u₁)
      have hbij : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun a b h => by
          by_contra hne; exact hall_10 (ρ u₁) a b hne h, by decide⟩
      rcases hbij.2 ((ρ ^ 10) (ρ u₁)) with ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0; simpa [g] using hk.symm
      · exfalso
        have hkpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
        have hstep : (ρ ^ (10 - k.val)) (ρ u₁) = ρ u₁ := by
          apply (ρ ^ k.val).injective
          rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega)]
          exact hk.symm
        have hne0 : (⟨10 - k.val, by omega⟩ : Fin 10) ≠ 0 := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        exact hall_10 (ρ u₁) ⟨10 - k.val, by omega⟩ 0 hne0 (by simpa using hstep)
    apply ρ.injective
    simpa [pow_succ', Perm.mul_apply] using h10
  -- All 4 steps inside !b₀ (k = 5, 6, 7, 8) are A-edges! (Because p₀.2 = b₀ ≠ !b₀ and no B-step occurs at k = 5..8!)
  have hnb0_A : ∀ k : ℕ, 5 ≤ k → k ≤ 8 → isAEdge ((ρ ^ k) (ρ u₁)) ((ρ ^ (k + 1)) (ρ u₁)) = true := by
    intro k hk1 hk2
    set q := (ρ ^ k) (ρ u₁)
    have hq2 : q.2 = !b₀ := hstay_nb0 k (by omega) (by omega)
    have hρq2 : (ρ q).2 = !b₀ := by
      have := hstay_nb0 (k + 1) (by omega) (by omega)
      simpa [q, pow_succ', Perm.mul_apply] using this
    have hneq_p0 : q ≠ p₀ := fun h => by
      have := congrArg Prod.snd h
      rw [hq2] at this; cases b₀ <;> simp_all
    have hnoC := hother_noC q hneq_p0
    have hnoB : isBEdge q (ρ q) = false := by
      simp only [isBEdge, Bool.and_eq_false_iff, bne_eq_false_iff_eq]; right; exact hq2.trans hρq2.symm
    have hA_of : ∀ a b : Fin 5 × Bool, a ≠ b → isCEdge a b = false → isBEdge a b = false →
        isAEdge a b = true := by decide
    simpa [q, pow_succ', Perm.mul_apply] using hA_of q (ρ q) (single_cycle_ne_self hρ q).symm hnoC hnoB
  -- Define the 5 C_5 indices in !b₀: w_j = ((ρ ^ (5 + j)) (ρ u₁)).1 for j = 0..4
  let w : Fin 5 → Fin 5 := fun j => ((ρ ^ (5 + j.val)) (ρ u₁)).1
  have hw_inj : Function.Injective w := by
    intro a b hab
    have h2a : ((ρ ^ (5 + a.val)) (ρ u₁)).2 = !b₀ := hstay_nb0 (5 + a.val) (by omega) (by omega)
    have h2b : ((ρ ^ (5 + b.val)) (ρ u₁)).2 = !b₀ := hstay_nb0 (5 + b.val) (by omega) (by omega)
    have hpair : (ρ ^ (5 + a.val)) (ρ u₁) = (ρ ^ (5 + b.val)) (ρ u₁) := Prod.ext hab (h2a.trans h2b.symm)
    by_contra hne
    exact hall_10 (ρ u₁) ⟨5 + a.val, by omega⟩ ⟨5 + b.val, by omega⟩
      (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))) hpair
  have hA_c5 : ∀ (p q : Fin 5 × Bool), isAEdge p q = true → (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1) := by decide
  have hw_adj : w 4 = w 0 + 1 ∨ w 0 = w 4 + 1 :=
    c5_ham_path_facts.1 (w 0) (w 1) (w 2) (w 3) (w 4)
      (fun h => absurd (hw_inj h) (by decide))
      (fun h => absurd (hw_inj h) (by decide))
      (fun h => absurd (hw_inj h) (by decide))
      (fun h => absurd (hw_inj h) (by decide))
      (fun h => absurd (hw_inj h) (by decide))
      (fun h => absurd (hw_inj h) (by decide))
      (fun h => absurd (hw_inj h) (by decide))
      (fun h => absurd (hw_inj h) (by decide))
      (fun h => absurd (hw_inj h) (by decide))
      (fun h => absurd (hw_inj h) (by decide))
      (hA_c5 _ _ (hnb0_A 5 (by omega) (by omega)))
      (hA_c5 _ _ (hnb0_A 6 (by omega) (by omega)))
      (hA_c5 _ _ (hnb0_A 7 (by omega) (by omega)))
      (hA_c5 _ _ (hnb0_A 8 (by omega) (by omega)))
  -- Notice w 0 = u₂.1 (since ρ^5 (ρ u₁) = ρ u₂ = (u₂.1, !b₀)) and w 4 = u₁.1 (since ρ^9 (ρ u₁) = u₁)!
  have hw0 : w 0 = u₂.1 := by
    have h5 : (ρ ^ 5) (ρ u₁) = ρ u₂ := by
      have h5m : (ρ ^ 5) (ρ u₁) = (ρ ^ (m.val + 1)) (ρ u₁) := by rw [hm4]
      rw [h5m, pow_succ', Perm.mul_apply, hm]
    simp [w, h5, hρu₂]
  have hw4 : w 4 = u₁.1 := by simp [w, hu1_9]
  -- Now look at the 5 C_5 indices in b₀: v_j = ((ρ ^ j) (ρ u₁)).1 for j = 0..4!
  let v : Fin 5 → Fin 5 := fun j => ((ρ ^ j.val) (ρ u₁)).1
  have hv_inj : Function.Injective v := by
    intro a b hab
    have h2a : ((ρ ^ a.val) (ρ u₁)).2 = b₀ := hstay_b0 a.val (by omega)
    have h2b : ((ρ ^ b.val) (ρ u₁)).2 = b₀ := hstay_b0 b.val (by omega)
    have hpair : (ρ ^ a.val) (ρ u₁) = (ρ ^ b.val) (ρ u₁) := Prod.ext hab (h2a.trans h2b.symm)
    by_contra hne
    exact hall_10 (ρ u₁) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
      (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))) hpair
  have hv0 : v 0 = u₁.1 := by simp [v, hρu₁]
  have hv4 : v 4 = u₂.1 := by
    have : (ρ ^ 4) (ρ u₁) = u₂ := by rw [← hm4]; exact hm
    simp [v, this]
  have hv04_adj : v 4 = v 0 + 1 ∨ v 0 = v 4 + 1 := by
    rw [hv0, hv4]; rw [hw0, hw4] at hw_adj; exact hw_adj.symm
  -- Count A-edges among the 4 steps inside b₀ (k = 0, 1, 2, 3): total countA = 7, and k = 5..8 contribute 4, k = 4 and 9 are B-rungs (0)!
  -- So k = 0, 1, 2, 3 contribute EXACTLY 3 A-edges!
  have hcount_b0_A :
      (if v 1 = v 0 + 1 ∨ v 0 = v 1 + 1 then 1 else 0) +
      (if v 2 = v 1 + 1 ∨ v 1 = v 2 + 1 then 1 else 0) +
      (if v 3 = v 2 + 1 ∨ v 2 = v 3 + 1 then 1 else 0) +
      (if v 4 = v 3 + 1 ∨ v 3 = v 4 + 1 then 1 else 0) = 3 := by
    let g : Fin 10 → Fin 5 × Bool := fun k => (ρ ^ k.val) (ρ u₁)
    have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun a b h => by
        by_contra hne; exact hall_10 (ρ u₁) a b hne h, by decide⟩
    have hA_iff : ∀ k : ℕ, k < 4 →
        (isAEdge ((ρ ^ k) (ρ u₁)) (ρ ((ρ ^ k) (ρ u₁))) = true ↔
         (((ρ ^ (k + 1)) (ρ u₁)).1 = ((ρ ^ k) (ρ u₁)).1 + 1 ∨
          ((ρ ^ k) (ρ u₁)).1 = ((ρ ^ (k + 1)) (ρ u₁)).1 + 1)) := by
      intro k hk
      have h1 : ((ρ ^ k) (ρ u₁)).2 = b₀ := hstay_b0 k (by omega)
      have h2 : (ρ ((ρ ^ k) (ρ u₁))).2 = b₀ := by
        simpa [pow_succ', Perm.mul_apply] using hstay_b0 (k + 1) (by omega)
      have hstep : ρ ((ρ ^ k) (ρ u₁)) = (ρ ^ (k + 1)) (ρ u₁) := by rw [pow_succ', Perm.mul_apply]
      rw [hstep] at h2 ⊢
      simp only [isAEdge, h1, h2, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, beq_iff_eq]
    have hnotA4 : isAEdge (g 4) (ρ (g 4)) = false := by
      have hg4 : g 4 = u₂ := by
        dsimp only [g]
        rw [show (4 : Fin 10).val = m.val by rw [hm4]; rfl]
        exact hm
      rw [hg4, hρu₂]
      simp only [isAEdge, hu₂_mem.2.1, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      left; cases b₀ <;> decide
    have hnotA9 : isAEdge (g 9) (ρ (g 9)) = false := by
      have hg9 : g 9 = u₁ := by simp [g, hu1_9]
      rw [hg9, hρu₁]
      simp only [isAEdge, hu₁_mem.2.1, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      left; cases b₀ <;> decide
    have hA5 : isAEdge (g 5) (ρ (g 5)) = true := by simpa [g, pow_succ', Perm.mul_apply] using hnb0_A 5 (by omega) (by omega)
    have hA6 : isAEdge (g 6) (ρ (g 6)) = true := by simpa [g, pow_succ', Perm.mul_apply] using hnb0_A 6 (by omega) (by omega)
    have hA7 : isAEdge (g 7) (ρ (g 7)) = true := by simpa [g, pow_succ', Perm.mul_apply] using hnb0_A 7 (by omega) (by omega)
    have hA8 : isAEdge (g 8) (ρ (g 8)) = true := by simpa [g, pow_succ', Perm.mul_apply] using hnb0_A 8 (by omega) (by omega)
    have hsum10_expand : ∀ f : Fin 10 → ℕ,
        ∑ k : Fin 10, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
      intro f
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_one]
      change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) = _
      omega
    have hfin10 := hsum10_expand (fun k => if isAEdge (g k) (ρ (g k)) = true then 1 else 0)
    rw [hnotA4, hnotA9, hA5, hA6, hA7, hA8] at hfin10
    have hsum7 : ∑ k : Fin 10, (if isAEdge (g k) (ρ (g k)) = true then 1 else 0) = 7 := by
      rw [← hA, countA, Finset.card_filter]
      exact Fintype.sum_bijective g hbij _ _ (fun _ => rfl)
    rw [hsum7] at hfin10
    simp only [Bool.false_eq_true, ↓reduceIte] at hfin10
    have hval10 : (0 : Fin 10).val = 0 ∧ (1 : Fin 10).val = 1 ∧ (2 : Fin 10).val = 2 ∧
        (3 : Fin 10).val = 3 := by decide
    have hval5 : (0 : Fin 5).val = 0 ∧ (1 : Fin 5).val = 1 ∧ (2 : Fin 5).val = 2 ∧
        (3 : Fin 5).val = 3 ∧ (4 : Fin 5).val = 4 := by decide
    have h0' := hA_iff 0 (by omega)
    have h1' := hA_iff 1 (by omega)
    have h2' := hA_iff 2 (by omega)
    have h3' := hA_iff 3 (by omega)
    simp only [g, hval10.1, hval10.2.1, hval10.2.2.1, hval10.2.2.2, h0', h1', h2', h3', Nat.reduceAdd] at hfin10
    simp only [v, hval5.1, hval5.2.1, hval5.2.2.1, hval5.2.2.2.1, hval5.2.2.2.2]
    omega
  exact c5_ham_path_facts.2 (v 0) (v 1) (v 2) (v 3) (v 4)
    (fun h => absurd (hv_inj h) (by decide))
    (fun h => absurd (hv_inj h) (by decide))
    (fun h => absurd (hv_inj h) (by decide))
    (fun h => absurd (hv_inj h) (by decide))
    (fun h => absurd (hv_inj h) (by decide))
    (fun h => absurd (hv_inj h) (by decide))
    (fun h => absurd (hv_inj h) (by decide))
    (fun h => absurd (hv_inj h) (by decide))
    (fun h => absurd (hv_inj h) (by decide))
    (fun h => absurd (hv_inj h) (by decide))
    hv04_adj hcount_b0_A

/-! ### Link to `RotationSystem C31`: `t_v + C_f(v) ≤ 10` -/

private theorem fst_rho_inv (R : RotationSystem C31) (d : C31.Dart) :
    (R.rho⁻¹ d).fst = d.fst := by
  have h := R.fst_rho (R.rho⁻¹ d)
  rw [Equiv.Perm.inv_def, R.rho.apply_symm_apply] at h
  exact h.symm

/-- Pull back the local vertex rotation `R.rho` at vertex `v : Fin 31` to a single-cycle
    permutation on `Fin 5 × Bool` via the pentagonal-prism isomorphism `c31_neighbor_iso_prism v`. -/
noncomputable def localPrismPerm (R : RotationSystem C31) (v : Fin 31) :
    Perm (Fin 5 × Bool) :=
  let iso := c31_neighbor_iso_prism v
  let toDart : (Fin 5 × Bool) → { d : C31.Dart // d.fst = v } := fun p =>
    let w := iso.symm p
    ⟨⟨(v, w.1), w.2⟩, rfl⟩
  let ofDart : { d : C31.Dart // d.fst = v } → (Fin 5 × Bool) := fun ⟨d, hd⟩ =>
    iso ⟨d.snd, hd ▸ d.adj⟩
  let e : (Fin 5 × Bool) ≃ { d : C31.Dart // d.fst = v } :=
    { toFun := toDart
      invFun := ofDart
      left_inv := fun p => by simp [toDart, ofDart]
      right_inv := fun ⟨d, hd⟩ => by
        apply Subtype.ext; apply SimpleGraph.Dart.ext
        cases d with | mk prod adj =>
          rcases prod with ⟨u, w⟩
          dsimp only at hd
          subst hd
          simp [toDart, ofDart] }
  let rhoV : Perm { d : C31.Dart // d.fst = v } :=
    { toFun := fun ⟨d, hd⟩ => ⟨R.rho d, by rw [R.fst_rho, hd]⟩
      invFun := fun ⟨d, hd⟩ => ⟨R.rho⁻¹ d, (fst_rho_inv R d).trans hd⟩
      left_inv := fun ⟨d, _⟩ => Subtype.ext (R.rho.symm_apply_apply d)
      right_inv := fun ⟨d, _⟩ => Subtype.ext (R.rho.apply_symm_apply d) }
  e.trans (rhoV.trans e.symm)

private theorem localPrismPerm_apply (R : RotationSystem C31) (v : Fin 31)
    (d : C31.Dart) (hd : d.fst = v)
    (hmem : d.snd ∈ C31.neighborSet v) (hmem' : (R.rho d).snd ∈ C31.neighborSet v) :
    localPrismPerm R v (c31_neighbor_iso_prism v ⟨d.snd, hmem⟩) =
    c31_neighbor_iso_prism v ⟨(R.rho d).snd, hmem'⟩ := by
  unfold localPrismPerm
  simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  congr 1
  apply Subtype.ext
  have hdart : (⟨(v, ((c31_neighbor_iso_prism v).symm (c31_neighbor_iso_prism v ⟨d.snd, hmem⟩)).1),
      ((c31_neighbor_iso_prism v).symm (c31_neighbor_iso_prism v ⟨d.snd, hmem⟩)).2⟩ : C31.Dart) = d := by
    apply SimpleGraph.Dart.ext
    rw [(c31_neighbor_iso_prism v).symm_apply_apply]
    exact Prod.ext hd.symm rfl
  exact congrArg (fun x : C31.Dart => (R.rho x).snd) hdart

theorem numOrbits_localPrismPerm (R : RotationSystem C31) (v : Fin 31) :
    numOrbits (localPrismPerm R v) = 1 := by
  classical
  suffices hsub : Subsingleton (Quotient (SameCycle.setoid (localPrismPerm R v))) by
    rw [numOrbits]
    exact Fintype.card_eq_one_iff.mpr ⟨Quotient.mk _ (0, false), fun q => hsub.elim q _⟩
  refine ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ (fun p₁ p₂ => Quotient.sound ?_)⟩
  let iso := c31_neighbor_iso_prism v
  let d₁ : C31.Dart := ⟨(v, (iso.symm p₁).1), (iso.symm p₁).2⟩
  let d₂ : C31.Dart := ⟨(v, (iso.symm p₂).1), (iso.symm p₂).2⟩
  rcases R.vertex_transitive d₁ d₂ rfl with ⟨k, hk⟩
  refine ⟨(k : ℤ), ?_⟩
  rw [zpow_natCast]
  have hfst : ∀ m : ℕ, ∀ d : C31.Dart, ((R.rho ^ m) d).fst = d.fst := by
    intro m; induction m with
    | zero => intro d; rfl
    | succ m ih => intro d; rw [pow_succ', Perm.mul_apply, R.fst_rho, ih]
  have hpow : ∀ (n : ℕ) (p : Fin 5 × Bool),
      ((localPrismPerm R v) ^ n) p =
      iso ⟨((R.rho ^ n) ⟨(v, (iso.symm p).1), (iso.symm p).2⟩).snd, by
        have h := ((R.rho ^ n) ⟨(v, (iso.symm p).1), (iso.symm p).2⟩).adj
        rwa [hfst n] at h⟩ := by
    intro n p
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, ih]
      let d0 : C31.Dart := ⟨(v, (iso.symm p).1), (iso.symm p).2⟩
      have hstep := localPrismPerm_apply R v ((R.rho ^ n) d0) (hfst n d0)
        (by have h := ((R.rho ^ n) d0).adj; rwa [hfst n d0] at h)
        (by have h := (R.rho ((R.rho ^ n) d0)).adj; rwa [R.fst_rho, hfst n d0] at h)
      refine hstep.trans ?_
      congr 1
      apply Subtype.ext
      exact congrArg (fun x : C31.Dart => x.snd) (by rw [pow_succ', Perm.mul_apply])
  rw [hpow k p₁]
  have h2 : ((R.rho ^ k) d₁).snd = d₂.snd := congrArg (fun d : C31.Dart => d.snd) hk
  have hsub : (⟨((R.rho ^ k) d₁).snd, by
      have h := ((R.rho ^ k) d₁).adj; rwa [hfst k] at h⟩ : C31.neighborSet v) = iso.symm p₂ :=
    Subtype.ext h2
  change iso _ = p₂
  rw [hsub, iso.apply_symm_apply]

/-- Number of triangular face corners incident to vertex `v` in a rotation system `R` on `C31`:
    outgoing darts `d` from `v` belonging to a facial 3-cycle of `R.facePerm`. -/
noncomputable def localTriangleCorners (R : RotationSystem C31) (v : Fin 31) : ℕ :=
  @Fintype.card { d : C31.Dart // d.fst = v ∧ R.facePerm (R.facePerm (R.facePerm d)) = d }
    (by classical exact inferInstance)

/-- **Lemma 1 (Complete Statement on `C31`)**:
    At EVERY vertex `v : Fin 31` of ANY orientable rotation system `R` on `C31`, the local
    10-cycle `ρ_v = localPrismPerm R v` on `C_5 □ K_2` satisfies:
    - `A_f + B_f + C_f = 10`
    - `A_f ≤ 8`, `B_f ≤ 5`, `3 * A_f + 4 * B_f ≤ 32`
    - `¬ (A_f = 7 ∧ B_f = 2 ∧ C_f = 1)`
    - `localTriangleCorners R v + countC ρ_v ≤ 10` (`t_v + C_f ≤ 10`). -/
theorem c31_local_pentagonal_prism_law (R : RotationSystem C31) (v : Fin 31) :
    let ρ := localPrismPerm R v
    countA ρ + countB ρ + countC ρ = 10 ∧
    countA ρ ≤ 8 ∧
    countB ρ ≤ 5 ∧
    3 * countA ρ + 4 * countB ρ ≤ 32 ∧
    ¬ (countA ρ = 7 ∧ countB ρ = 2 ∧ countC ρ = 1) ∧
    localTriangleCorners R v + countC ρ ≤ 10 := by
  classical
  set ρ := localPrismPerm R v
  have hρ1 : numOrbits ρ = 1 := numOrbits_localPrismPerm R v
  refine ⟨countA_add_countB_add_countC hρ1, prism_countA_le_eight hρ1, prism_countB_le_five hρ1,
          prism_threeA_add_fourB_le_32 hρ1, prism_triple_7_2_1_impossible hρ1, ?_⟩
  let iso := c31_neighbor_iso_prism v
  have htri_adj : ∀ d : C31.Dart, (hdv : d.fst = v) →
      R.facePerm (R.facePerm (R.facePerm d)) = d →
      let p : Fin 5 × Bool := iso ⟨(R.rho⁻¹ d).snd, by
        have hfst : (R.rho⁻¹ d).fst = v := (fst_rho_inv R d).trans hdv
        have h := (R.rho⁻¹ d).adj; rwa [hfst] at h⟩
      isCEdge p (ρ p) = false := by
    intro d hdv h3 p
    set d₁ := R.facePerm d
    set d₂ := R.facePerm d₁
    have hd₂_symm : d₂.symm = R.rho⁻¹ d := by
      apply R.rho.injective
      rw [Equiv.Perm.inv_def, R.rho.apply_symm_apply]
      exact h3
    have hd₁_fst : d₁.fst = d.snd := by
      rw [show d₁ = R.rho d.symm from rfl, R.fst_rho]; rfl
    have hd₂_fst : d₂.fst = d₁.snd := by
      rw [show d₂ = R.rho d₁.symm from rfl, R.fst_rho]; rfl
    have hd₁_snd : d₁.snd = (R.rho⁻¹ d).snd := by
      rw [← hd₂_symm]; exact hd₂_fst.symm
    have hadj_uw : C31.Adj (R.rho⁻¹ d).snd d.snd := by
      have h1 : C31.Adj d₁.fst d₁.snd := d₁.adj
      rw [hd₁_fst, hd₁_snd] at h1
      exact C31.symm.symm _ _ h1
    have hρp : ρ p = iso ⟨d.snd, hdv ▸ d.adj⟩ := by
      have hcancel : R.rho (R.rho⁻¹ d) = d := by
        rw [Equiv.Perm.inv_def, R.rho.apply_symm_apply]
      have hstep := localPrismPerm_apply R v (R.rho⁻¹ d) ((fst_rho_inv R d).trans hdv)
        (by have h := (R.rho⁻¹ d).adj; rwa [(fst_rho_inv R d).trans hdv] at h)
        (by rw [hcancel]; exact hdv ▸ d.adj)
      refine hstep.trans ?_
      exact congrArg (c31_neighbor_iso_prism v)
        (Subtype.ext (congrArg (fun x : C31.Dart => x.snd) hcancel))
    have hprism_adj : PentagonalPrism.Adj p (ρ p) := by
      rw [hρp]
      exact (iso.map_rel_iff).mpr hadj_uw
    have hnotC : ∀ a b : Fin 5 × Bool, PentagonalPrism.Adj a b → isCEdge a b = false := by decide
    exact hnotC p (ρ p) hprism_adj
  let f : { d : C31.Dart // d.fst = v ∧ R.facePerm (R.facePerm (R.facePerm d)) = d } →
      { p : Fin 5 × Bool // isCEdge p (ρ p) = false } :=
    fun ⟨d, hdv, h3⟩ =>
      ⟨iso ⟨(R.rho⁻¹ d).snd, by
        have hfst : (R.rho⁻¹ d).fst = v := (fst_rho_inv R d).trans hdv
        have h := (R.rho⁻¹ d).adj; rwa [hfst] at h⟩,
       htri_adj d hdv h3⟩
  have hfinj : Function.Injective f := by
    rintro ⟨d₁, h1v, h13⟩ ⟨d₂, h2v, h23⟩ heq
    have hp : (f ⟨d₁, h1v, h13⟩).1 = (f ⟨d₂, h2v, h23⟩).1 := congrArg Subtype.val heq
    have hw : (⟨(R.rho⁻¹ d₁).snd, by
        have hfst : (R.rho⁻¹ d₁).fst = v := (fst_rho_inv R d₁).trans h1v
        have h := (R.rho⁻¹ d₁).adj; rwa [hfst] at h⟩ : C31.neighborSet v) =
      ⟨(R.rho⁻¹ d₂).snd, by
        have hfst : (R.rho⁻¹ d₂).fst = v := (fst_rho_inv R d₂).trans h2v
        have h := (R.rho⁻¹ d₂).adj; rwa [hfst] at h⟩ :=
      iso.injective hp
    have hval : (R.rho⁻¹ d₁).snd = (R.rho⁻¹ d₂).snd := congrArg Subtype.val hw
    have hfst1 : (R.rho⁻¹ d₁).fst = v := (fst_rho_inv R d₁).trans h1v
    have hfst2 : (R.rho⁻¹ d₂).fst = v := (fst_rho_inv R d₂).trans h2v
    have hinv_eq : R.rho⁻¹ d₁ = R.rho⁻¹ d₂ :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (hfst1.trans hfst2.symm) hval)
    exact Subtype.ext (R.rho⁻¹.injective hinv_eq)
  have hle : localTriangleCorners R v ≤ Fintype.card { p : Fin 5 × Bool // isCEdge p (ρ p) = false } :=
    Fintype.card_le_of_injective f hfinj
  have hcompl : Fintype.card { p : Fin 5 × Bool // isCEdge p (ρ p) = false } + countC ρ = 10 := by
    rw [Fintype.card_subtype, countC]
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Fin 5 × Bool => isCEdge p (ρ p) = false))
        (Finset.univ.filter (fun p : Fin 5 × Bool => isCEdge p (ρ p) = true)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      simp_all
    have hunion :
        (Finset.univ.filter (fun p : Fin 5 × Bool => isCEdge p (ρ p) = false)) ∪
        (Finset.univ.filter (fun p : Fin 5 × Bool => isCEdge p (ρ p) = true)) = Finset.univ := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases isCEdge p (ρ p) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    decide
  omega

end Cyclotomic31.PentagonalPrism
