import Cyclic13.Data

/-!
# Kernel-Checked Polynomial Arithmetic Modulo `f₁₃(t)` and Over `𝔽₇[t]`

Pure structural polynomial operations over `ℤ` (with exact monic reduction modulo `f₁₃`)
and over `𝔽₇` (for Rabin's irreducibility test), together with kernel-verified (`decide`)
algebraic identities for the cyclic 13-root, its order-6 Galois orbit, exact Jacobian rank 10 /
corank 2, canonical right and left nullspaces, 3×3 reduced Jacobian rank 2 / corank 1, and
non-vanishing Lyapunov–Schmidt quadratic resultant.
-/

namespace Cyclic13.PolyCheck

open Cyclic13.Data

/-! ### Exact `ℤ[t]` Arithmetic and Monic Reduction Modulo `f₁₃(t)` -/

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyNeg (p : List Int) : List Int :=
  p.map (- ·)

def polySub (p q : List Int) : List Int :=
  polyAdd p (polyNeg q)

def polyScale (c : Int) (p : List Int) : List Int :=
  p.map (c * ·)

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyTrim : List Int → List Int
  | [] => []
  | a :: p =>
    match polyTrim p with
    | [] => if a == 0 then [] else [a]
    | t => a :: t

def polyEq (p q : List Int) : Bool :=
  polyTrim p == polyTrim q

/-- Coefficients of `f₁₃(t) - t¹²` in high-degree-first order (degree 11 down to 0). -/
def fTailRev : List Int :=
  [1, -12, -12, 14, 1, 1, 1, 14, -12, -12, 1, 1]

def subHeadScaled : Int → List Int → List Int → List Int
  | _, [], rest => rest
  | c, a :: as, b :: bs => (b - c * a) :: subHeadScaled c as bs
  | _, _ :: _, [] => []

def polyRedRev : Nat → List Int → List Int
  | 0, r => r
  | _ + 1, [] => []
  | fuel + 1, c :: rest =>
    if rest.length < 12 then c :: rest
    else polyRedRev fuel (subHeadScaled c fTailRev rest)

/-- Exact monic remainder of `p ∈ ℤ[t]` modulo `f₁₃(t)`. -/
def polyRed (p : List Int) : List Int :=
  polyTrim (polyRedRev p.length p.reverse).reverse

def polyMulMod (p q : List Int) : List Int :=
  polyRed (polyMul p q)

def polyModEq (p q : List Int) : Bool :=
  polyEq (polyRed (polySub p q)) []

def polyModZero (p : List Int) : Bool :=
  polyEq (polyRed p) []

def fin13Add (j s : Nat) : Fin 13 :=
  ⟨(j + s) % 13, Nat.mod_lt _ (by decide)⟩

def fin13Sub (j s : Nat) : Fin 13 :=
  ⟨(j + 13 - s % 13) % 13, Nat.mod_lt _ (by decide)⟩

/-! ### Exact `𝔽₇[t]` Arithmetic for Rabin's Irreducibility Test -/

def polyAdd7 : List Nat → List Nat → List Nat
  | [], q => q.map (· % 7)
  | p, [] => p.map (· % 7)
  | a :: p, b :: q => ((a + b) % 7) :: polyAdd7 p q

def polySub7 : List Nat → List Nat → List Nat
  | [], q => q.map (fun b => (7 - b % 7) % 7)
  | p, [] => p.map (· % 7)
  | a :: p, b :: q => ((a % 7 + 7 - b % 7) % 7) :: polySub7 p q

def polyScale7 (c : Nat) (p : List Nat) : List Nat :=
  p.map (fun a => (c * a) % 7)

def polyMul7 : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: p, q => polyAdd7 (polyScale7 a q) (0 :: polyMul7 p q)

def polyTrim7 : List Nat → List Nat
  | [] => []
  | a :: p =>
    match polyTrim7 p with
    | [] => if a % 7 == 0 then [] else [a % 7]
    | t => (a % 7) :: t

/-- Coefficients of `f₁₃(t) - t¹² (mod 7)` in high-degree-first order. -/
def fTailRev7 : List Nat :=
  [1, 2, 2, 0, 1, 1, 1, 0, 2, 2, 1, 1]

def subHeadScaled7 : Nat → List Nat → List Nat → List Nat
  | _, [], rest => rest
  | c, a :: as, b :: bs => ((b % 7 + 7 - (c * a) % 7) % 7) :: subHeadScaled7 c as bs
  | _, _ :: _, [] => []

def polyRedRev7 : Nat → List Nat → List Nat
  | 0, r => r
  | _ + 1, [] => []
  | fuel + 1, c :: rest =>
    if rest.length < 12 then c :: rest
    else polyRedRev7 fuel (subHeadScaled7 (c % 7) fTailRev7 rest)

def polyRed7 (p : List Nat) : List Nat :=
  polyTrim7 (polyRedRev7 p.length p.reverse).reverse

def polyMulMod7 (p q : List Nat) : List Nat :=
  polyRed7 (polyMul7 p q)

def polyPow7Mod7 (p : List Nat) : List Nat :=
  let p2 := polyMulMod7 p p
  let p4 := polyMulMod7 p2 p2
  let p6 := polyMulMod7 p4 p2
  polyMulMod7 p6 p

theorem check_rabin_0 : polyTrim7 (rabinXPow7 0) = [0, 1] := by decide
theorem check_rabin_12 : polyTrim7 (rabinXPow7 12) = [0, 1] := by decide

theorem check_rabin_step_0  : polyPow7Mod7 (rabinXPow7 0)  = polyTrim7 (rabinXPow7 1)  := by decide
theorem check_rabin_step_1  : polyPow7Mod7 (rabinXPow7 1)  = polyTrim7 (rabinXPow7 2)  := by decide
theorem check_rabin_step_2  : polyPow7Mod7 (rabinXPow7 2)  = polyTrim7 (rabinXPow7 3)  := by decide
theorem check_rabin_step_3  : polyPow7Mod7 (rabinXPow7 3)  = polyTrim7 (rabinXPow7 4)  := by decide
theorem check_rabin_step_4  : polyPow7Mod7 (rabinXPow7 4)  = polyTrim7 (rabinXPow7 5)  := by decide
theorem check_rabin_step_5  : polyPow7Mod7 (rabinXPow7 5)  = polyTrim7 (rabinXPow7 6)  := by decide
theorem check_rabin_step_6  : polyPow7Mod7 (rabinXPow7 6)  = polyTrim7 (rabinXPow7 7)  := by decide
theorem check_rabin_step_7  : polyPow7Mod7 (rabinXPow7 7)  = polyTrim7 (rabinXPow7 8)  := by decide
theorem check_rabin_step_8  : polyPow7Mod7 (rabinXPow7 8)  = polyTrim7 (rabinXPow7 9)  := by decide
theorem check_rabin_step_9  : polyPow7Mod7 (rabinXPow7 9)  = polyTrim7 (rabinXPow7 10) := by decide
theorem check_rabin_step_10 : polyPow7Mod7 (rabinXPow7 10) = polyTrim7 (rabinXPow7 11) := by decide
theorem check_rabin_step_11 : polyPow7Mod7 (rabinXPow7 11) = polyTrim7 (rabinXPow7 12) := by decide

theorem check_rabin_step (k : Fin 12) :
    polyPow7Mod7 (rabinXPow7 k.castSucc) = polyTrim7 (rabinXPow7 k.succ) := by
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact check_rabin_step_0
  | 1, _ => exact check_rabin_step_1
  | 2, _ => exact check_rabin_step_2
  | 3, _ => exact check_rabin_step_3
  | 4, _ => exact check_rabin_step_4
  | 5, _ => exact check_rabin_step_5
  | 6, _ => exact check_rabin_step_6
  | 7, _ => exact check_rabin_step_7
  | 8, _ => exact check_rabin_step_8
  | 9, _ => exact check_rabin_step_9
  | 10, _ => exact check_rabin_step_10
  | 11, _ => exact check_rabin_step_11
  | n + 12, hk => omega

theorem check_rabin_bezout6 :
    polyRed7 (polyMul7 rabinBezout6 (polySub7 (rabinXPow7 6) [0, 1])) = [1] := by decide

theorem check_rabin_bezout4 :
    polyRed7 (polyMul7 rabinBezout4 (polySub7 (rabinXPow7 4) [0, 1])) = [1] := by decide

/-! ### Proposition 1 Certificates: Inverses, Order-6 Galois Orbit, and 12 Equations -/

theorem check_inv_all :
    ∀ j : Fin 13,
      polyModEq (polyMul (uPoly j) (vPoly j)) [denom * denom] = true := by decide

theorem check_tInv_exact :
    polyModEq (polyMul [0, 1] tInvPoly) [1] = true := by decide

theorem check_bPow_0 : polyEq (bPowPoly 0) [denom] = true := by decide
theorem check_bPow_1 : polyEq (bPowPoly 1) bPoly = true := by decide

theorem check_bPow_step :
    ∀ k : Fin 12,
      polyModEq (polyScale denom (bPowPoly k.succ)) (polyMul (bPowPoly k.castSucc) bPoly) = true := by
  decide

/-- Linear combination `∑_{k < 13} c_k * bPowPoly k` evaluating a degree-≤12 polynomial at `b(t)`. -/
def evalAtB13 (coeffs : List Int) : List Int :=
  (List.finRange 13).foldl
    (fun acc k => polyAdd acc (polyScale (coeffs.getD k.val 0) (bPowPoly k)))
    []

theorem check_f_of_b : polyModZero (evalAtB13 fPoly) = true := by decide
theorem check_b_of_b : polyModEq (evalAtB13 bPoly) (polyScale denom cPoly) = true := by decide
theorem check_c_of_b : polyModEq (evalAtB13 cPoly) (polyScale (denom * denom) tInvPoly) = true := by decide
theorem check_cPoly_eq_three_mul_cNum : polyEq cPoly (polyScale 3 cNumPoly) = true := by decide

theorem check_tInvPow_0 : polyEq (tInvPowPoly 0) [1] = true := by decide
theorem check_tInvPow_1 : polyEq (tInvPowPoly 1) tInvPoly = true := by decide

theorem check_tInvPow_step :
    ∀ k : Fin 11,
      polyModEq (tInvPowPoly k.succ) (polyMul (tInvPowPoly k.castSucc) tInvPoly) = true := by
  decide

/-- Evaluate a degree-≤11 polynomial at `t⁻¹` modulo `f₁₃(t)` via `tInvPowPoly`. -/
def evalAtTInv12 (coeffs : List Int) : List Int :=
  (List.finRange 12).foldl
    (fun acc k => polyAdd acc (polyScale (coeffs.getD k.val 0) (tInvPowPoly k)))
    []

theorem check_galois_inv_all :
    ∀ j : Fin 13, polyModEq (evalAtTInv12 (uPoly j)) (vPoly j) = true := by decide

def corrSum (s : Fin 12) : List Int :=
  (List.finRange 13).foldl
    (fun acc j => polyAdd acc (polyMul (uPoly (fin13Add j.val (s.val + 1))) (vPoly j)))
    []

theorem check_corr_all :
    ∀ s : Fin 12, polyModZero (corrSum s) = true := by decide

/-! ### Theorem 2 Certificates: Rank 10, Corank 2, Left/Right Nullspaces, 3×3 System, Resultant -/

/-- Direct `(s, k)` entry formula for `D² * J_{s,k}`. -/
def jEntryRaw (s k : Fin 12) : List Int :=
  let kp := k.val + 1
  let sp := s.val + 1
  polySub
    (polyMul (uPoly ⟨kp, by omega⟩) (vPoly (fin13Sub kp sp)))
    (polyMul (uPoly (fin13Add kp sp)) (vPoly ⟨kp, by omega⟩))

def jRowMatch (s : Fin 12) : Bool :=
  (List.finRange 12).all fun k =>
    polyModEq (jEntryRaw s k) (polyScale denom (jPoly s k))

theorem check_jRow_0  : jRowMatch 0  = true := by decide
theorem check_jRow_1  : jRowMatch 1  = true := by decide
theorem check_jRow_2  : jRowMatch 2  = true := by decide
theorem check_jRow_3  : jRowMatch 3  = true := by decide
theorem check_jRow_4  : jRowMatch 4  = true := by decide
theorem check_jRow_5  : jRowMatch 5  = true := by decide
theorem check_jRow_6  : jRowMatch 6  = true := by decide
theorem check_jRow_7  : jRowMatch 7  = true := by decide
theorem check_jRow_8  : jRowMatch 8  = true := by decide
theorem check_jRow_9  : jRowMatch 9  = true := by decide
theorem check_jRow_10 : jRowMatch 10 = true := by decide
theorem check_jRow_11 : jRowMatch 11 = true := by decide

theorem check_jPoly_match (s k : Fin 12) :
    polyModEq (jEntryRaw s k) (polyScale denom (jPoly s k)) = true := by
  have hrow : jRowMatch s = true := by
    rcases s with ⟨s, hs⟩
    match s, hs with
    | 0, _ => exact check_jRow_0
    | 1, _ => exact check_jRow_1
    | 2, _ => exact check_jRow_2
    | 3, _ => exact check_jRow_3
    | 4, _ => exact check_jRow_4
    | 5, _ => exact check_jRow_5
    | 6, _ => exact check_jRow_6
    | 7, _ => exact check_jRow_7
    | 8, _ => exact check_jRow_8
    | 9, _ => exact check_jRow_9
    | 10, _ => exact check_jRow_10
    | 11, _ => exact check_jRow_11
    | n + 12, hs => omega
  exact List.all_eq_true.mp hrow k (List.mem_finRange k)

def mulJVec (vec : Fin 13 → List Int) (s : Fin 12) : List Int :=
  (List.finRange 12).foldl
    (fun acc k => polyAdd acc (polyMul (jPoly s k) (vec k.succ)))
    []

theorem check_e1_ker : ∀ s : Fin 12, polyModZero (mulJVec e1Poly s) = true := by decide
theorem check_e2_ker : ∀ s : Fin 12, polyModZero (mulJVec e2Poly s) = true := by decide
theorem check_e2_3_eq_neg_e1_5 : polyEq (e2Poly 3) (polyNeg (e1Poly 5)) = true := by decide

def mulVecJ (lvec : Fin 12 → List Int) (k : Fin 12) : List Int :=
  (List.finRange 12).foldl
    (fun acc s => polyAdd acc (polyMul (lvec s) (jPoly s k)))
    []

theorem check_l1_ker : ∀ k : Fin 12, polyModZero (mulVecJ l1Poly k) = true := by decide
theorem check_l2_ker : ∀ k : Fin 12, polyModZero (mulVecJ l2Poly k) = true := by decide

/-- `(r, c)` entry of `invSub * J_sub` (scaled by `invSubDenom * jDenom`) without intermediate `polyRed`. -/
def invSubMulJSubEntry (r c : Fin 10) : List Int :=
  (List.finRange 10).foldl
    (fun acc m =>
      polyAdd acc (polyMul (invSubPoly r m) (jPoly ⟨m.val, by omega⟩ ⟨c.val + 2, by omega⟩)))
    []

def invSubRowOk (r : Fin 10) : Bool :=
  (List.finRange 10).all fun c =>
    let target := if r == c then [invSubDenom * jDenom] else []
    polyModEq (invSubMulJSubEntry r c) target

theorem check_invSub_row0 : invSubRowOk 0 = true := by decide
theorem check_invSub_row1 : invSubRowOk 1 = true := by decide
theorem check_invSub_row2 : invSubRowOk 2 = true := by decide
theorem check_invSub_row3 : invSubRowOk 3 = true := by decide
theorem check_invSub_row4 : invSubRowOk 4 = true := by decide
theorem check_invSub_row5 : invSubRowOk 5 = true := by decide
theorem check_invSub_row6 : invSubRowOk 6 = true := by decide
theorem check_invSub_row7 : invSubRowOk 7 = true := by decide
theorem check_invSub_row8 : invSubRowOk 8 = true := by decide
theorem check_invSub_row9 : invSubRowOk 9 = true := by decide

theorem check_invSub_all (r c : Fin 10) :
    polyModEq (invSubMulJSubEntry r c)
      (if r == c then [invSubDenom * jDenom] else []) = true := by
  have hrow : invSubRowOk r = true := by
    rcases r with ⟨r, hr⟩
    match r, hr with
    | 0, _ => exact check_invSub_row0
    | 1, _ => exact check_invSub_row1
    | 2, _ => exact check_invSub_row2
    | 3, _ => exact check_invSub_row3
    | 4, _ => exact check_invSub_row4
    | 5, _ => exact check_invSub_row5
    | 6, _ => exact check_invSub_row6
    | 7, _ => exact check_invSub_row7
    | 8, _ => exact check_invSub_row8
    | 9, _ => exact check_invSub_row9
    | n + 10, hr => omega
  exact List.all_eq_true.mp hrow c (List.mem_finRange c)

/-- Scaled entries of the 3×3 reduced logarithmic Jacobian `D² * J₃`. -/
def j3EntryPoly (r c : Fin 3) : List Int :=
  let diff (a b : Fin 13) : List Int :=
    polyRed (polySub (polyMul (uPoly a) (vPoly b)) (polyMul (uPoly b) (vPoly a)))
  let t_sub_ti := diff 1 0
  let b_sub_bi := diff 2 0
  let c_sub_ci := diff 4 0
  let t2_sub_ti2 := diff 1 5
  let b2_sub_bi2 := diff 2 3
  let c2_sub_ci2 := diff 4 6
  let bc_sub := diff 2 6
  let bti_sub := diff 2 1
  let bt_sub := diff 2 5
  let ct_sub := diff 4 5
  let cti_sub := diff 4 1
  let bci_sub := diff 2 4
  match r.val, c.val with
  | 0, 0 => polyAdd (polySub t_sub_ti bti_sub) (polySub ct_sub cti_sub)
  | 0, 1 => polyAdd (polyScale 2 b2_sub_bi2) (polyAdd bc_sub bti_sub)
  | 0, 2 => polyAdd bc_sub (polyAdd ct_sub cti_sub)
  | 1, 0 => polySub bt_sub (polyAdd cti_sub bti_sub)
  | 1, 1 => polyAdd (polyAdd b_sub_bi bt_sub) (polyAdd bci_sub bti_sub)
  | 1, 2 => polySub (polyAdd (polyScale 2 c2_sub_ci2) cti_sub) bci_sub
  | 2, 0 => polyAdd (polyScale 2 t2_sub_ti2) (polyAdd ct_sub bt_sub)
  | 2, 1 => polyAdd bc_sub (polyAdd bt_sub bci_sub)
  | 2, 2 => polySub (polyAdd c_sub_ci (polyAdd bc_sub ct_sub)) bci_sub
  | _, _ => []

theorem check_j3_ker :
    ∀ r : Fin 3,
      polyModZero ((List.finRange 3).foldl
        (fun acc c => polyAdd acc (polyMul (j3EntryPoly r c) (e3Poly c))) []) = true := by
  decide

theorem check_j3_sub_inv :
    ∀ r c : Fin 2,
      polyModEq
        ((List.finRange 2).foldl
          (fun acc m =>
            polyAdd acc (polyMul (j3InvPoly r m) (j3EntryPoly m.castSucc c.castSucc))) [])
        (if r == c then [j3InvDenom * denom * denom] else []) = true := by
  decide

/-- Inner quadratic sum `S_s^{(idx)}` (scaled by `D⁴`) for `idx ∈ {0: aa, 1: ab, 2: bb}` and `s : Fin 12`. -/
def sQuadSumRaw (idx : Fin 3) (s : Fin 12) : List Int :=
  (List.finRange 13).foldl (fun accJ j =>
    let js := fin13Add j.val (s.val + 1)
    let ratio := polyMulMod (uPoly js) (vPoly j)
    let d1 := polySub (e1Poly js) (e1Poly j)
    let d2 := polySub (e2Poly js) (e2Poly j)
    let qterm :=
      match idx.val with
      | 0 => polyMulMod d1 d1
      | 1 => polyScale 2 (polyMulMod d1 d2)
      | _ => polyMulMod d2 d2
    polyAdd accJ (polyMul ratio qterm)) []

def sQuadCheckIdx (idx : Fin 3) (s : Fin 12) : Bool :=
  polyModEq (sQuadSumRaw idx s) (polyScale (denom ^ 3) (sQuadPoly idx s))

theorem check_sQuad_0 : (List.finRange 12).all (sQuadCheckIdx 0) = true := by decide
theorem check_sQuad_1 : (List.finRange 12).all (sQuadCheckIdx 1) = true := by decide
theorem check_sQuad_2 : (List.finRange 12).all (sQuadCheckIdx 2) = true := by decide

theorem check_sQuad_all (idx : Fin 3) (s : Fin 12) :
    polyModEq (sQuadSumRaw idx s) (polyScale (denom ^ 3) (sQuadPoly idx s)) = true := by
  have hall : (List.finRange 12).all (sQuadCheckIdx idx) = true := by
    rcases idx with ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact check_sQuad_0
    | 1, _ => exact check_sQuad_1
    | 2, _ => exact check_sQuad_2
    | n + 3, hi => omega
  exact List.all_eq_true.mp hall s (List.mem_finRange s)

/-- Outer contraction `∑_s L^{(m)}_s * S_s^{(idx)}` (scaled by `denom * sQuadDenom`). -/
def qContractSum (m : Fin 2) (idx : Fin 3) : List Int :=
  let lvec := if m.val == 0 then l1Poly else l2Poly
  (List.finRange 12).foldl
    (fun acc s => polyAdd acc (polyMul (lvec s) (sQuadPoly idx s)))
    []

theorem check_q_all :
    ∀ m : Fin 2, ∀ idx : Fin 3,
      polyModEq (polyScale qDenom (qContractSum m idx))
        (polyScale (denom * sQuadDenom) (qCoeffPoly m idx)) = true := by
  decide

/-- Sylvester resultant of `(qCoeffPoly 0, qCoeffPoly 1)` scaled by `qDenom^4`. -/
def resFromQ : List Int :=
  let a1 := qCoeffPoly 0 0
  let b1 := qCoeffPoly 0 1
  let c1 := qCoeffPoly 0 2
  let a2 := qCoeffPoly 1 0
  let b2 := qCoeffPoly 1 1
  let c2 := qCoeffPoly 1 2
  let t1 := polyRed (polySub (polyMul a1 c2) (polyMul a2 c1))
  let t2 := polyRed (polySub (polyMul a1 b2) (polyMul a2 b1))
  let t3 := polyRed (polySub (polyMul b1 c2) (polyMul b2 c1))
  polySub (polyMul t1 t1) (polyMul t2 t3)

theorem check_res_match :
    polyModEq (polyScale resDenom resFromQ) (polyScale (qDenom ^ 4) resPoly) = true := by decide

theorem check_res_inv :
    polyModEq (polyMul resPoly resInvPoly) [resConst] = true := by decide

end Cyclic13.PolyCheck
