import Cyclotomic31.CombinatorialMap

/-!
# Signed-Rotation Euler Genus Extension (Proposition 2)

Formalizes Proposition 2 of the paper completely without `sorry` or `native_decide`:
Given any finite edge-incidence set `ι` of size `d` at vertex `v`, the `2d` edge-side ports are
modeled by `ι × Bool` with edge-end pairing involution `edgeEnd (u, b) = (u, !b)`.
For ANY fixed-point-free external return involution `πHat : Perm (ι × Bool)`:
1. `even_numOrbits_mul_fpf_involutions`: for any two fixed-point-free involutions `α, β`,
   `numOrbits (α * β)` is even and `β` induces a fixed-point-free involution on the orbits of `α * β`.
2. `quotientCycleCount πHat = numOrbits (πHat * edgeEnd) / 2` satisfies
   `2 * quotientCycleCount πHat = numOrbits (πHat * edgeEnd)` (exact count `c(H_v)` of alternating
   cycles in the quotient 2-regular graph `H_v`).
3. For any single-cycle local rotation `ρ : Perm ι` (`numOrbits ρ = 1`) and any edge-signature
   vector `s : ι → Bool`, `localCorner ρ s` is a fixed-point-free involution with
   `numOrbits (edgeEnd * localCorner ρ s) = 2`, and `nonOrientFaces πHat ρ s` counts the exact
   number of unoriented facial walks touching `v` in the signed-rotation surface model
   (whose Euler genus is `eg = 2 - V + E - F`, spanning both orientable and non-orientable surfaces).
4. **Proposition 2(1) (`nonorient_projection_ceiling`)**:
   `nonOrientFaces πHat ρ s ≤ d + 1 - quotientCycleCount πHat` across ALL `(ρ, s)`.
5. **Proposition 2(2) (`nonorient_projection_attainment`)**:
   Constructive untwist-and-merge realization: there exist a signature `s : ι → Bool` and a
   single-cycle local rotation `ρ : Perm ι` (`numOrbits ρ = 1`) attaining
   `nonOrientFaces πHat ρ s = d + 1 - quotientCycleCount πHat`.
-/

namespace Cyclotomic31.SignedProjection

open Equiv Equiv.Perm
open Cyclotomic31.CombinatorialMap

section FixedPointFreeInvolutions

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- A permutation `σ` is a fixed-point-free involution if `σ² = 1` and `σ x ≠ x` for all `x`. -/
def IsFpfInvolution (σ : Perm β) : Prop :=
  σ * σ = 1 ∧ ∀ x : β, σ x ≠ x

theorem IsFpfInvolution.apply_apply {σ : Perm β} (h : IsFpfInvolution σ) (x : β) :
    σ (σ x) = x := by
  have := congrArg (fun p : Perm β => p x) h.1
  simpa [Perm.mul_apply] using this

theorem IsFpfInvolution.inv_eq {σ : Perm β} (h : IsFpfInvolution σ) : σ⁻¹ = σ := by
  apply inv_eq_of_mul_eq_one_right
  exact h.1

theorem IsFpfInvolution.conj {σ g : Perm β} (h : IsFpfInvolution σ) :
    IsFpfInvolution (g * σ * g⁻¹) := by
  refine ⟨?_, ?_⟩
  · calc (g * σ * g⁻¹) * (g * σ * g⁻¹) = g * (σ * σ) * g⁻¹ := by group
      _ = 1 := by rw [h.1]; group
  · intro x hx
    have h' := congrArg (fun y => g⁻¹ y) hx
    rw [Perm.mul_apply, Perm.mul_apply, Equiv.Perm.inv_def, g.symm_apply_apply] at h'
    exact h.2 (g.symm x) h'

/-- Any fixed-point-free involution `f` on a finite type `Q` admits a 2-coloring
    `c : Q → Bool` flipping under `f`, hence `Fintype.card Q = 2 * |{q | c q = true}|` is even. -/
theorem fpfInvolution_two_coloring {Q : Type*} [Fintype Q] [DecidableEq Q]
    {f : Perm Q} (hf : IsFpfInvolution f) :
    ∃ c : Q → Bool, (∀ q : Q, c (f q) = !(c q)) ∧ Even (Fintype.card Q) := by
  classical
  let c : Q → Bool := fun q =>
    decide (q = Quotient.out (Quotient.mk (SameCycle.setoid f) q))
  have htwo : ∀ x y : Q, f.SameCycle x y → y = x ∨ y = f x := by
    intro x y ⟨k, hk⟩
    subst hk
    have hpow : ∀ n : ℤ, (f ^ n) x = x ∨ (f ^ n) x = f x := by
      intro n
      induction n using Int.induction_on with
      | zero => left; simp
      | succ m ih =>
        rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
        rcases ih with h0 | h1
        · right; rw [h0]
        · left; rw [h1, hf.apply_apply]
      | pred m ih =>
        rw [sub_eq_neg_add, zpow_add, zpow_neg_one, hf.inv_eq, Perm.mul_apply]
        rcases ih with h0 | h1
        · right; rw [h0]
        · left; rw [h1, hf.apply_apply]
    exact hpow k
  have hflip : ∀ q : Q, c (f q) = !(c q) := by
    intro q
    have hq_eq : Quotient.mk (SameCycle.setoid f) (f q) = Quotient.mk (SameCycle.setoid f) q :=
      Quotient.sound ⟨(-1 : ℤ), by rw [zpow_neg_one, hf.inv_eq, hf.apply_apply]⟩
    set r := Quotient.out (Quotient.mk (SameCycle.setoid f) q)
    have hsc : f.SameCycle r q := Quotient.exact (Quotient.out_eq (Quotient.mk (SameCycle.setoid f) q))
    have hr_cases : q = r ∨ q = f r := htwo r q hsc
    dsimp only [c]
    rw [hq_eq]
    change decide (f q = r) = !(decide (q = r))
    rcases hr_cases with hqr | hqr
    · rw [hqr]
      have hne : f r ≠ r := hf.2 r
      simp [hne]
    · rw [hqr, hf.apply_apply]
      have hne : f r ≠ r := hf.2 r
      simp [hne]
  have hev : Even (Fintype.card Q) := by
    let e : Q ≃ { q : Q // c q = true } × Bool :=
      { toFun := fun q =>
          if h : c q = true then (⟨q, h⟩, false)
          else (⟨f q, by rw [hflip q]; cases hq : c q <;> simp_all⟩, true)
        invFun := fun p => if p.2 then f p.1.1 else p.1.1
        left_inv := fun q => by
          by_cases h : c q = true
          · simp [h]
          · simp [h, hf.apply_apply]
        right_inv := fun ⟨⟨q, hq⟩, b⟩ => by
          cases b
          · simp [hq]
          · have hfq : c (f q) = false := by rw [hflip q, hq]; rfl
            simp [hfq, hf.apply_apply] }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool]
    exact ⟨Fintype.card { q : Q // c q = true }, by omega⟩
  exact ⟨c, hflip, hev⟩

/-- For any two fixed-point-free involutions `α, β'`, `β'` induces a fixed-point-free
    involution on the orbit space `Quotient (SameCycle.setoid (α * β'))`, giving a 2-coloring
    of orbits and proving `Even (numOrbits (α * β'))`. -/
theorem fpf_involutions_orbit_pairing {α β' : Perm β}
    (hα : IsFpfInvolution α) (hβ : IsFpfInvolution β') :
    ∃ (f : Perm (Quotient (SameCycle.setoid (α * β'))))
      (c : Quotient (SameCycle.setoid (α * β')) → Bool),
      IsFpfInvolution f ∧
      (∀ x : β, f (Quotient.mk _ x) = Quotient.mk _ (β' x)) ∧
      (∀ q, c (f q) = !(c q)) ∧
      Even (numOrbits (α * β')) := by
  classical
  set φ : Perm β := α * β'
  have hconj : β' * φ * β' = φ⁻¹ := by
    calc β' * (α * β') * β' = β' * α * (β' * β') := by group
      _ = β' * α := by rw [hβ.1, mul_one]
      _ = β'⁻¹ * α⁻¹ := by rw [hα.inv_eq, hβ.inv_eq]
      _ = (α * β')⁻¹ := (mul_inv_rev α β').symm
  have hconj_zpow : ∀ (k : ℤ) (x : β), β' ((φ ^ k) x) = (φ ^ (-k)) (β' x) := by
    intro k x
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
      have hstep : ∀ y : β, β' (φ y) = φ⁻¹ (β' y) := fun y => by
        have := congrArg (fun p : Perm β => p (β' y)) hconj
        simpa [Perm.mul_apply, hβ.apply_apply] using this
      rw [hstep, ih, neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
    | pred n ih =>
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
      have hstep : ∀ y : β, β' (φ⁻¹ y) = φ (β' y) := fun y => by
        have h1 := congrArg (fun p : Perm β => β' (p y)) hconj
        simpa [Perm.mul_apply, hβ.apply_apply] using h1.symm
      rw [hstep, ih]
      have h1 : -(-1 + -(n : ℤ)) = 1 + (n : ℤ) := by omega
      have h2 : -(-(n : ℤ)) = (n : ℤ) := by omega
      rw [h1, h2, zpow_add, zpow_one]
      rfl
  have hwd : ∀ x y : β, φ.SameCycle x y →
      Quotient.mk (SameCycle.setoid φ) (β' x) = Quotient.mk (SameCycle.setoid φ) (β' y) := by
    intro x y ⟨k, hk⟩
    subst hk
    apply Quotient.sound
    exact ⟨-k, (hconj_zpow k x).symm⟩
  let toF : Quotient (SameCycle.setoid φ) → Quotient (SameCycle.setoid φ) :=
    Quotient.lift (fun x => Quotient.mk (SameCycle.setoid φ) (β' x)) hwd
  have hinvF : Function.Involutive toF := fun q =>
    Quotient.inductionOn q (fun x => by change Quotient.mk _ (β' (β' x)) = _; rw [hβ.apply_apply])
  let f : Perm (Quotient (SameCycle.setoid φ)) := hinvF.toPerm toF
  have hf_apply : ∀ x : β, f (Quotient.mk _ x) = Quotient.mk _ (β' x) := fun _ => rfl
  have hf_sq : f * f = 1 := by
    ext q; exact hinvF q
  have hf_fpf : ∀ q, f q ≠ q := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      intro heq
      have hsc : φ.SameCycle (β' x) x := Quotient.exact heq
      rcases hsc.symm with ⟨k, hk⟩
      -- Split k into 2*m or 2*m + 1
      have hmod := Int.emod_add_mul_ediv k 2
      set m : ℤ := k / 2
      have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hrem with hr | hr
      · have hk_eq : k = m + m := by omega
        set y : β := (φ ^ m) x
        have hby : β' y = y := by
          dsimp only [y]
          rw [hconj_zpow m x, ← hk, hk_eq, ← Perm.mul_apply, ← zpow_add]
          congr 1
          have : -m + (m + m) = m := by omega
          rw [this]
        exact hβ.2 y hby
      · have hk_eq : k = m + (m + 1) := by omega
        set y : β := (φ ^ (m + 1)) x
        have hα_eq : α = φ * β' := by
          simp [φ, mul_assoc, hβ.1]
        have hay : α y = y := by
          rw [hα_eq, Perm.mul_apply]
          dsimp only [y]
          rw [hconj_zpow (m + 1) x, ← hk, hk_eq]
          have hstep1 : (φ ^ (-(m + 1))) ((φ ^ (m + (m + 1))) x) =
              (φ ^ (-(m + 1) + (m + (m + 1)))) x := by
            rw [← Perm.mul_apply, ← zpow_add]
          have hstep2 : φ ((φ ^ (-(m + 1) + (m + (m + 1)))) x) =
              (φ ^ (1 + (-(m + 1) + (m + (m + 1))))) x := by
            rw [zpow_one_add]
            rfl
          rw [hstep1, hstep2]
          have h2 : 1 + (-(m + 1) + (m + (m + 1))) = m + 1 := by omega
          rw [h2]
        exact hα.2 y hay
  have hf_is : IsFpfInvolution f := ⟨hf_sq, hf_fpf⟩
  rcases fpfInvolution_two_coloring hf_is with ⟨c, hflip, hev⟩
  exact ⟨f, c, hf_is, hf_apply, hflip, hev⟩

theorem even_numOrbits_mul_fpf_involutions {α β' : Perm β}
    (hα : IsFpfInvolution α) (hβ : IsFpfInvolution β') :
    Even (numOrbits (α * β')) :=
  (fpf_involutions_orbit_pairing hα hβ).choose_spec.choose_spec.2.2.2

end FixedPointFreeInvolutions

section SignedLocalProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Edge-end pairing involution `ε(u, b) = (u, !b)` pairing the two sides of each incident edge. -/
def edgeEnd : Perm (ι × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv := fun ⟨_, b⟩ => by cases b <;> rfl
  right_inv := fun ⟨_, b⟩ => by cases b <;> rfl

@[simp] theorem edgeEnd_apply (u : ι) (b : Bool) : edgeEnd (u, b) = (u, !b) := rfl

theorem isFpfInvolution_edgeEnd : IsFpfInvolution (edgeEnd (ι := ι)) := by
  refine ⟨?_, ?_⟩
  · ext ⟨u, b⟩ <;> cases b <;> rfl
  · rintro ⟨u, b⟩ h
    have := congrArg Prod.snd h
    cases b <;> simp at this

/-- Signature twist involution `(u, b) ↦ (u, xor b (s u))` implementing edge half-twists `s : ι → Bool`. -/
def twist (s : ι → Bool) : Perm (ι × Bool) where
  toFun p := (p.1, xor p.2 (s p.1))
  invFun p := (p.1, xor p.2 (s p.1))
  left_inv := fun ⟨u, b⟩ => by dsimp only; cases b <;> cases s u <;> rfl
  right_inv := fun ⟨u, b⟩ => by dsimp only; cases b <;> cases s u <;> rfl

@[simp] theorem twist_apply (s : ι → Bool) (u : ι) (b : Bool) :
    twist s (u, b) = (u, xor b (s u)) := rfl

theorem twist_mul_twist (s : ι → Bool) : twist s * twist s = 1 := by
  ext ⟨u, b⟩
  · rfl
  · change xor (xor b (s u)) (s u) = b
    cases b <;> cases s u <;> rfl

theorem twist_inv (s : ι → Bool) : (twist s)⁻¹ = twist s :=
  inv_eq_of_mul_eq_one_right (twist_mul_twist s)

theorem edgeEnd_comm_twist (s : ι → Bool) : edgeEnd * twist s = twist s * edgeEnd := by
  ext ⟨u, b⟩
  · rfl
  · change (!(xor b (s u))) = xor (!b) (s u)
    cases b <;> cases s u <;> rfl

/-- Untwisted local corner involution around vertex `v` for cyclic order `ρ : Perm ι`:
    `(u, false) ↦ (ρ u, true)` and `(u, true) ↦ (ρ⁻¹ u, false)`. -/
def baseCorner (ρ : Perm ι) : Perm (ι × Bool) where
  toFun p := if p.2 then (ρ⁻¹ p.1, false) else (ρ p.1, true)
  invFun p := if p.2 then (ρ⁻¹ p.1, false) else (ρ p.1, true)
  left_inv := fun ⟨u, b⟩ => by cases b <;> simp
  right_inv := fun ⟨u, b⟩ => by cases b <;> simp

theorem isFpfInvolution_baseCorner (ρ : Perm ι) : IsFpfInvolution (baseCorner ρ) := by
  refine ⟨?_, ?_⟩
  · ext ⟨u, b⟩ <;> cases b <;> simp [baseCorner]
  · rintro ⟨u, b⟩ h
    have := congrArg Prod.snd h
    cases b <;> simp [baseCorner] at this

/-- Signed local corner involution `σ_{ρ, s} = twist s * baseCorner ρ * twist s` induced by
    local cyclic rotation `ρ : Perm ι` and edge-signature vector `s : ι → Bool`. -/
def localCorner (ρ : Perm ι) (s : ι → Bool) : Perm (ι × Bool) :=
  twist s * baseCorner ρ * twist s

theorem isFpfInvolution_localCorner (ρ : Perm ι) (s : ι → Bool) :
    IsFpfInvolution (localCorner ρ s) := by
  rw [localCorner, ← twist_inv s]
  exact (isFpfInvolution_baseCorner ρ).conj

/-- Helper: product permutation on `ι × Bool` acting as `σ₁` on `false` and `σ₂` on `true`
    has orbit count `numOrbits σ₁ + numOrbits σ₂`. -/
theorem numOrbits_prodBool (σ₁ σ₂ : Perm ι) :
    let τ : Perm (ι × Bool) :=
      { toFun := fun p => if p.2 then (σ₂ p.1, true) else (σ₁ p.1, false)
        invFun := fun p => if p.2 then (σ₂⁻¹ p.1, true) else (σ₁⁻¹ p.1, false)
        left_inv := fun ⟨u, b⟩ => by cases b <;> simp
        right_inv := fun ⟨u, b⟩ => by cases b <;> simp }
    numOrbits τ = numOrbits σ₁ + numOrbits σ₂ := by
  classical
  intro τ
  have hpow : ∀ (k : ℤ) (u : ι) (b : Bool),
      (τ ^ k) (u, b) = if b then ((σ₂ ^ k) u, true) else ((σ₁ ^ k) u, false) := by
    intro k u b
    induction k using Int.induction_on with
    | zero => cases b <;> simp
    | succ n ih =>
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ih]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, τ, Equiv.coe_fn_mk, Prod.mk.injEq, and_true]
        rw [zpow_add, zpow_one, Perm.mul_apply]
      · simp only [↓reduceIte, τ, Equiv.coe_fn_mk, Prod.mk.injEq, and_true]
        rw [zpow_add, zpow_one, Perm.mul_apply]
    | pred n ih =>
      have hτinv : ∀ (v : ι) (b' : Bool),
          τ⁻¹ (v, b') = if b' then (σ₂⁻¹ v, true) else (σ₁⁻¹ v, false) := fun v b' => rfl
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, ih, hτinv]
      cases b <;> simp [zpow_add, Perm.mul_apply]
  let fwd : Quotient (SameCycle.setoid τ) →
      Quotient (SameCycle.setoid σ₁) ⊕ Quotient (SameCycle.setoid σ₂) :=
    Quotient.lift (fun p => if p.2 then Sum.inr (Quotient.mk _ p.1) else Sum.inl (Quotient.mk _ p.1))
      (by
        rintro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ ⟨k, hk⟩
        rw [hpow] at hk
        cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
          Bool.true_eq_false, and_false] at hk
        · simp only [Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq]
          exact Quotient.sound ⟨k, hk.1⟩
        · simp only [↓reduceIte, Sum.inr.injEq]
          exact Quotient.sound ⟨k, hk.1⟩)
  let bwd : Quotient (SameCycle.setoid σ₁) ⊕ Quotient (SameCycle.setoid σ₂) →
      Quotient (SameCycle.setoid τ) := fun s =>
    match s with
    | Sum.inl q => Quotient.lift (s := SameCycle.setoid σ₁)
        (fun u => Quotient.mk (SameCycle.setoid τ) (u, false))
        (fun u₁ u₂ h => by rcases h with ⟨k, hk⟩; exact Quotient.sound ⟨k, by rw [hpow]; simp [hk]⟩) q
    | Sum.inr q => Quotient.lift (s := SameCycle.setoid σ₂)
        (fun u => Quotient.mk (SameCycle.setoid τ) (u, true))
        (fun u₁ u₂ h => by rcases h with ⟨k, hk⟩; exact Quotient.sound ⟨k, by rw [hpow]; simp [hk]⟩) q
  have heq : Quotient (SameCycle.setoid τ) ≃
      Quotient (SameCycle.setoid σ₁) ⊕ Quotient (SameCycle.setoid σ₂) :=
    ⟨fwd, bwd,
     fun q => Quotient.inductionOn q (fun ⟨u, b⟩ => by cases b <;> rfl),
     fun s => by
       cases s with
       | inl q => exact Quotient.inductionOn q (fun _ => rfl)
       | inr q => exact Quotient.inductionOn q (fun _ => rfl)⟩
  rw [numOrbits, Fintype.card_congr heq, Fintype.card_sum]
  rfl

/-- For any single-cycle local rotation `ρ` (`numOrbits ρ = 1`) and any signature `s`,
    `edgeEnd * localCorner ρ s` has exactly 2 orbits. -/
theorem numOrbits_edgeEnd_mul_localCorner (ρ : Perm ι) (hρ : numOrbits ρ = 1) (s : ι → Bool) :
    numOrbits (edgeEnd * localCorner ρ s) = 2 := by
  have hconj : edgeEnd * localCorner ρ s = twist s * (edgeEnd * baseCorner ρ) * (twist s)⁻¹ := by
    rw [localCorner, twist_inv]
    calc edgeEnd * (twist s * baseCorner ρ * twist s)
        = (edgeEnd * twist s) * baseCorner ρ * twist s := by group
      _ = (twist s * edgeEnd) * baseCorner ρ * twist s := by rw [edgeEnd_comm_twist]
      _ = twist s * (edgeEnd * baseCorner ρ) * twist s := by group
  rw [hconj, numOrbits_conj]
  have hbase : edgeEnd * baseCorner ρ =
      { toFun := fun p => if p.2 then (ρ⁻¹ p.1, true) else (ρ p.1, false)
        invFun := fun p => if p.2 then (ρ p.1, true) else (ρ⁻¹ p.1, false)
        left_inv := fun ⟨u, b⟩ => by cases b <;> simp
        right_inv := fun ⟨u, b⟩ => by cases b <;> simp } := by
    ext ⟨u, b⟩ <;> cases b <;> simp [edgeEnd, baseCorner]
  rw [hbase]
  have hsum := numOrbits_prodBool ρ ρ⁻¹
  simp only [inv_inv] at hsum
  rw [hsum, numOrbits_inv, hρ]

/-- Quotient cycle count `c(H_v)` of the external port-return involution `πHat`:
    half the number of directed cycles of `πHat * edgeEnd`. -/
noncomputable def quotientCycleCount (πHat : Perm (ι × Bool)) : ℕ :=
  numOrbits (πHat * edgeEnd) / 2

theorem two_mul_quotientCycleCount {πHat : Perm (ι × Bool)} (hπ : IsFpfInvolution πHat) :
    2 * quotientCycleCount πHat = numOrbits (πHat * edgeEnd) := by
  have hev := even_numOrbits_mul_fpf_involutions hπ isFpfInvolution_edgeEnd
  unfold quotientCycleCount
  rw [Nat.even_iff] at hev
  omega

/-- Number of unoriented non-orientable facial boundary walks touching vertex `v` under
    external return involution `πHat`, local cyclic order `ρ`, and edge signature `s`. -/
noncomputable def nonOrientFaces (πHat : Perm (ι × Bool)) (ρ : Perm ι) (s : ι → Bool) : ℕ :=
  numOrbits (πHat * localCorner ρ s) / 2

theorem two_mul_nonOrientFaces {πHat : Perm (ι × Bool)} (hπ : IsFpfInvolution πHat)
    (ρ : Perm ι) (s : ι → Bool) :
    2 * nonOrientFaces πHat ρ s = numOrbits (πHat * localCorner ρ s) := by
  have hev := even_numOrbits_mul_fpf_involutions hπ (isFpfInvolution_localCorner ρ s)
  unfold nonOrientFaces
  rw [Nat.even_iff] at hev
  omega

/-- **Proposition 2(1) (Non-Orientable Signed-Rotation Ceiling)**:
    For ANY fixed-point-free external return involution `πHat`, ANY single-cycle local
    rotation `ρ` (`numOrbits ρ = 1`), and ANY edge-signature vector `s : ι → Bool`,
    `nonOrientFaces πHat ρ s ≤ d + 1 - c(H_v)`. -/
theorem nonorient_projection_ceiling {πHat : Perm (ι × Bool)} (hπ : IsFpfInvolution πHat)
    (ρ : Perm ι) (hρ : numOrbits ρ = 1) (s : ι → Bool) :
    nonOrientFaces πHat ρ s ≤ Fintype.card ι + 1 - quotientCycleCount πHat := by
  have hfac : πHat * localCorner ρ s = (πHat * edgeEnd) * (edgeEnd * localCorner ρ s) := by
    calc πHat * localCorner ρ s = πHat * (edgeEnd * edgeEnd) * localCorner ρ s := by
            rw [isFpfInvolution_edgeEnd.1, mul_one]
      _ = (πHat * edgeEnd) * (edgeEnd * localCorner ρ s) := by group
  have hbound := numOrbits_mul_le_add_reflLen (πHat * edgeEnd) (edgeEnd * localCorner ρ s)
  rw [← hfac, numOrbits_edgeEnd_mul_localCorner ρ hρ s, Fintype.card_prod, Fintype.card_bool,
      ← two_mul_nonOrientFaces hπ ρ s, ← two_mul_quotientCycleCount hπ] at hbound
  have hle : numOrbits (πHat * edgeEnd) ≤ Fintype.card (ι × Bool) := numOrbits_le_card _
  rw [← two_mul_quotientCycleCount hπ, Fintype.card_prod, Fintype.card_bool] at hle
  omega

/-- **Proposition 2(2) (Constructive Untwist-and-Merge Realization)**:
    For ANY nonempty finite edge set `ι` and ANY fixed-point-free external return involution
    `πHat : Perm (ι × Bool)`, there exist a signature `s : ι → Bool` and a single-cycle local
    rotation `ρ : Perm ι` (`numOrbits ρ = 1`) attaining the exact ceiling
    `nonOrientFaces πHat ρ s = d + 1 - c(H_v)`. -/
theorem nonorient_projection_attainment [Nonempty ι] {πHat : Perm (ι × Bool)}
    (hπ : IsFpfInvolution πHat) :
    ∃ (s : ι → Bool) (ρ : Perm ι),
      numOrbits ρ = 1 ∧
      nonOrientFaces πHat ρ s = Fintype.card ι + 1 - quotientCycleCount πHat := by
  classical
  -- Step 1: 2-color the orbits of φ = πHat * edgeEnd so edgeEnd flips colors
  let φ : Perm (ι × Bool) := πHat * edgeEnd
  rcases (fpf_involutions_orbit_pairing hπ isFpfInvolution_edgeEnd :
    ∃ (f : Perm (Quotient (SameCycle.setoid φ)))
      (c : Quotient (SameCycle.setoid φ) → Bool),
      IsFpfInvolution f ∧
      (∀ x : ι × Bool, f (Quotient.mk _ x) = Quotient.mk _ (edgeEnd x)) ∧
      (∀ q, c (f q) = !(c q)) ∧
      Even (numOrbits φ)) with
    ⟨f, col, _, hf_apply, hcol_flip, _⟩
  -- Step 2: Choose untwisting signature s so that col [(u, s u)] = true for every u : ι
  let s : ι → Bool := fun u => !(col (Quotient.mk (SameCycle.setoid φ) (u, false)))
  have hcol_su : ∀ u : ι, col (Quotient.mk (SameCycle.setoid φ) (u, s u)) = true := by
    intro u
    by_cases h : col (Quotient.mk (SameCycle.setoid φ) (u, false)) = true
    · simp [s, h]
    · have hfalse : col (Quotient.mk (SameCycle.setoid φ) (u, false)) = false := by
        cases hq : col (Quotient.mk (SameCycle.setoid φ) (u, false)) <;> simp_all
      have hsu : s u = true := by simp [s, hfalse]
      rw [hsu]
      have hmk : Quotient.mk (SameCycle.setoid φ) (u, true) =
          f (Quotient.mk (SameCycle.setoid φ) (u, false)) := by
        rw [hf_apply]; rfl
      rw [hmk, hcol_flip, hfalse]; rfl
  have hcol_nsu : ∀ u : ι, col (Quotient.mk (SameCycle.setoid φ) (u, !(s u))) = false := by
    intro u
    have hmk : Quotient.mk (SameCycle.setoid φ) (u, !(s u)) =
        f (Quotient.mk (SameCycle.setoid φ) (u, s u)) := by
      rw [hf_apply]; rfl
    rw [hmk, hcol_flip, hcol_su u]; rfl
  -- Step 3: Untwisted involution π' = twist s * πHat * twist s flips the Bool side of every port!
  set π' : Perm (ι × Bool) := twist s * πHat * twist s
  have hπ'_inv : IsFpfInvolution π' := by
    rw [show π' = twist s * πHat * (twist s)⁻¹ by rw [twist_inv]]
    exact hπ.conj
  have hπ'_false_snd : ∀ u : ι, (π' (u, false)).2 = true := by
    intro u
    have h1 : twist s (u, false) = (u, s u) := by simp [twist]
    have hsame : Quotient.mk (SameCycle.setoid φ) (πHat (u, s u)) =
        Quotient.mk (SameCycle.setoid φ) (u, !(s u)) := by
      apply Quotient.sound
      refine ⟨(-1 : ℤ), ?_⟩
      rw [zpow_neg_one]
      apply φ.injective
      rw [Equiv.Perm.inv_def, φ.apply_symm_apply]
      change πHat (u, s u) = φ (u, !(s u))
      simp [φ, Perm.mul_apply, edgeEnd]
    have hcol_img : col (Quotient.mk (SameCycle.setoid φ) (πHat (u, s u))) = false := by
      rw [hsame, hcol_nsu u]
    set v := (πHat (u, s u)).1
    set b := (πHat (u, s u)).2
    have hpair : πHat (u, s u) = (v, b) := rfl
    have hb_eq : b = !(s v) := by
      by_contra hne
      have hb_su : b = s v := by cases h1 : b <;> cases h2 : s v <;> simp_all
      rw [hpair, hb_su, hcol_su v] at hcol_img
      exact Bool.noConfusion hcol_img
    change (twist s (πHat (twist s (u, false)))).2 = true
    rw [h1, hpair, hb_eq, twist_apply]
    cases s v <;> rfl
  have hπ'_true_snd : ∀ v : ι, (π' (v, true)).2 = false := by
    intro v
    have h1 : twist s (v, true) = (v, !(s v)) := by
      rw [twist_apply]; cases s v <;> rfl
    have hsame : Quotient.mk (SameCycle.setoid φ) (πHat (v, !(s v))) =
        Quotient.mk (SameCycle.setoid φ) (v, s v) := by
      apply Quotient.sound
      refine ⟨(-1 : ℤ), ?_⟩
      rw [zpow_neg_one]
      apply φ.injective
      rw [Equiv.Perm.inv_def, φ.apply_symm_apply]
      change πHat (v, !(s v)) = φ (v, s v)
      simp [φ, Perm.mul_apply, edgeEnd]
    have hcol_img : col (Quotient.mk (SameCycle.setoid φ) (πHat (v, !(s v)))) = true := by
      rw [hsame, hcol_su v]
    set w := (πHat (v, !(s v))).1
    set b := (πHat (v, !(s v))).2
    have hpair' : πHat (v, !(s v)) = (w, b) := rfl
    have hb_eq : b = s w := by
      by_contra hne'
      have hb_nsu : b = !(s w) := by cases h1 : b <;> cases h2 : s w <;> simp_all
      rw [hpair', hb_nsu, hcol_nsu w] at hcol_img
      exact Bool.noConfusion hcol_img
    change (twist s (πHat (twist s (v, true)))).2 = false
    rw [h1, hpair', hb_eq, twist_apply]
    cases s w <;> rfl
  -- Step 4: Extract the orientable permutation π : Perm ι such that π' (u, false) = (π u, true)
  let π : Perm ι :=
    { toFun := fun u => (π' (u, false)).1
      invFun := fun v => (π' (v, true)).1
      left_inv := fun u => by
        have h1 : π' (u, false) = ((π' (u, false)).1, true) := Prod.ext rfl (hπ'_false_snd u)
        have h2 := hπ'_inv.apply_apply (u, false)
        rw [h1] at h2
        exact congrArg Prod.fst h2
      right_inv := fun v => by
        have h1 : π' (v, true) = ((π' (v, true)).1, false) := Prod.ext rfl (hπ'_true_snd v)
        have h2 := hπ'_inv.apply_apply (v, true)
        rw [h1] at h2
        exact congrArg Prod.fst h2 }
  have hπ'_eq : ∀ (u : ι) (b : Bool),
      π' (u, b) = if b then (π⁻¹ u, false) else (π u, true) := by
    intro u b
    cases b
    · exact Prod.ext rfl (hπ'_false_snd u)
    · exact Prod.ext rfl (hπ'_true_snd u)
  -- Check numOrbits π = quotientCycleCount πHat
  have hπ_orbits : numOrbits π = quotientCycleCount πHat := by
    have hconj : π' * edgeEnd = twist s * (πHat * edgeEnd) * (twist s)⁻¹ := by
      rw [twist_inv]
      calc (twist s * πHat * twist s) * edgeEnd
          = twist s * πHat * (twist s * edgeEnd) := by group
        _ = twist s * πHat * (edgeEnd * twist s) := by rw [← edgeEnd_comm_twist]
        _ = twist s * (πHat * edgeEnd) * twist s := by group
    have hprod : π' * edgeEnd =
        { toFun := fun p => if p.2 then (π p.1, true) else (π⁻¹ p.1, false)
          invFun := fun p => if p.2 then (π⁻¹ p.1, true) else (π p.1, false)
          left_inv := fun ⟨u, b⟩ => by cases b <;> simp
          right_inv := fun ⟨u, b⟩ => by cases b <;> simp } := by
      ext ⟨u, b⟩ <;> cases b <;> simp [Perm.mul_apply, edgeEnd, hπ'_eq]
    have h2 : 2 * quotientCycleCount πHat = 2 * numOrbits π := by
      rw [two_mul_quotientCycleCount hπ, ← numOrbits_conj (twist s), ← hconj, hprod]
      have hsum := numOrbits_prodBool π⁻¹ π
      simp only [inv_inv] at hsum
      rw [hsum, numOrbits_inv]
      omega
    omega
  -- Step 5: Apply Proposition 1(2) to π⁻¹ to obtain single-cycle ρ attaining d + 1 - c(H_v)
  rcases exists_optimal_single_cycle_projection π⁻¹ with ⟨ρ, hρ1, hρ_opt⟩
  refine ⟨s, ρ, hρ1, ?_⟩
  have hconj_lc : πHat * localCorner ρ s = twist s * (π' * baseCorner ρ) * (twist s)⁻¹ := by
    rw [localCorner, twist_inv]
    calc πHat * (twist s * baseCorner ρ * twist s)
        = (twist s * twist s) * πHat * twist s * baseCorner ρ * twist s := by
            rw [twist_mul_twist, one_mul]; group
      _ = twist s * ((twist s * πHat * twist s) * baseCorner ρ) * twist s := by group
  have hprod_lc : π' * baseCorner ρ =
      { toFun := fun p => if p.2 then ((π * ρ⁻¹) p.1, true) else ((π⁻¹ * ρ) p.1, false)
        invFun := fun p => if p.2 then ((π * ρ⁻¹)⁻¹ p.1, true) else ((π⁻¹ * ρ)⁻¹ p.1, false)
        left_inv := fun ⟨u, b⟩ => by cases b <;> simp
        right_inv := fun ⟨u, b⟩ => by cases b <;> simp } := by
    ext ⟨u, b⟩ <;> cases b <;> simp [Perm.mul_apply, baseCorner, hπ'_eq]
  have h2f : 2 * nonOrientFaces πHat ρ s = 2 * numOrbits (π⁻¹ * ρ) := by
    rw [two_mul_nonOrientFaces hπ ρ s, hconj_lc, numOrbits_conj, hprod_lc, numOrbits_prodBool]
    have heq_orbits : numOrbits (π * ρ⁻¹) = numOrbits (π⁻¹ * ρ) := by
      rw [← numOrbits_inv (π * ρ⁻¹), mul_inv_rev, inv_inv, numOrbits_mul_comm]
    rw [heq_orbits]
    omega
  rw [numOrbits_inv, hπ_orbits] at hρ_opt
  omega

end SignedLocalProjection

end Cyclotomic31.SignedProjection
