import Cyclotomic31.Data

/-!
# Kernel-Checked Combinatorial Map Verification for C₃₁

Pure structural checks (verified via `decide`, without `native_decide`) certifying that the explicit
rotation system on C₃₁ is a valid orientable rotation system with exactly 98 facial walks and
exact face-length histogram {3: 85, 4: 12, 7: 1}.
-/

namespace Cyclotomic31.MapCheck

open Cyclotomic31.Data

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

/-- Structurally recursive divide-and-conquer sum over [lo, lo + 2^d) ∩ [0, hi). -/
def sumPow2 (f : Nat → Nat) (hi : Nat) : Nat → Nat → Nat
  | 0, lo => if lo < hi then f lo else 0
  | d + 1, lo => sumPow2 f hi d lo + sumPow2 f hi d (lo + 2 ^ d)

/-- Structurally recursive divide-and-conquer counter over [lo, lo + 2^d) ∩ [0, hi). -/
def countPow2 (p : Nat → Bool) (hi : Nat) : Nat → Nat → Nat
  | 0, lo => if lo < hi && p lo then 1 else 0
  | d + 1, lo => countPow2 p hi d lo + countPow2 p hi d (lo + 2 ^ d)

def c31StepSet (d : Nat) : Bool :=
  d == 1 || d == 2 || d == 4 || d == 8 || d == 15 ||
  d == 16 || d == 23 || d == 27 || d == 29 || d == 30

def c31Adj (u v : Fin 31) : Bool :=
  c31StepSet ((v.val + 31 - u.val) % 31)

def c31Phi (d : Fin 31 × Fin 10) : Fin 31 × Fin 10 :=
  let u := c31Rot d.1 d.2
  let j := c31RevIdx d.1 d.2
  (u, ⟨(j.val + 1) % 10, Nat.mod_lt _ (by decide)⟩)

theorem c31_rot_adj : ∀ v : Fin 31, ∀ i : Fin 10, c31Adj v (c31Rot v i) = true := by decide
theorem c31_rot_inj : ∀ v : Fin 31, ∀ i j : Fin 10, c31Rot v i = c31Rot v j → i = j := by decide
theorem c31_rev_target : ∀ v : Fin 31, ∀ i : Fin 10, c31Rot (c31Rot v i) (c31RevIdx v i) = v := by decide
theorem c31_rev_invol : ∀ v : Fin 31, ∀ i : Fin 10, c31RevIdx (c31Rot v i) (c31RevIdx v i) = i := by decide
theorem c31_face_inv : ∀ v : Fin 31, ∀ i : Fin 10,
    c31FaceOf (c31Phi (v, i)).1 (c31Phi (v, i)).2 = c31FaceOf v i := by decide
theorem c31_rep_face : ∀ k : Fin 98,
    c31FaceOf (c31Rep k).1 (c31Rep k).2 = k := by decide
theorem c31_reach : ∀ v : Fin 31, ∀ i : Fin 10,
    iter c31Phi (c31PosOf v i) (c31Rep (c31FaceOf v i)) = (v, i) := by decide
theorem c31_pos_lt_len : ∀ v : Fin 31, ∀ i : Fin 10,
    c31PosOf v i < c31FaceLen (c31FaceOf v i) := by decide
theorem c31_rep_period : ∀ k : Fin 98,
    iter c31Phi (c31FaceLen k) (c31Rep k) = c31Rep k := by decide

theorem c31_sum_faceLen : sumPow2 faceLenNat 98 7 0 = 310 := by decide
theorem c31_hist_3 : countPow2 (fun k => faceLenNat k == 3) 98 7 0 = 85 := by decide
theorem c31_hist_4 : countPow2 (fun k => faceLenNat k == 4) 98 7 0 = 12 := by decide
theorem c31_hist_7 : countPow2 (fun k => faceLenNat k == 7) 98 7 0 = 1 := by decide
theorem c31_hist_other : countPow2 (fun k =>
    faceLenNat k != 3 && faceLenNat k != 4 && faceLenNat k != 7) 98 7 0 = 0 := by decide

end Cyclotomic31.MapCheck
