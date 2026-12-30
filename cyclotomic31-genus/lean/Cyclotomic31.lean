import Cyclotomic31.Data
import Cyclotomic31.MapCheck
import Cyclotomic31.CombinatorialMap
import Cyclotomic31.SignedProjection
import Cyclotomic31.PentagonalPrism
import Cyclotomic31.Cyclotomic31Genus

/-!
# The Orientable Genus of the Cyclotomic Graph `C₃₁` is 14 (Lean 4 Formalization Scope)

Umbrella module assembling the Lean 4 + Mathlib formalization of the structural, witness,
and algebraic projection theorems of Paper 3 (note: the optimality lower bound `g(C₃₁) ≥ 14`,
Theorem 4 of the paper, is certified externally by two independent `drat-trim`-verified
SAT refutation archives documented in `certificates/` rather than inside Lean 4):
- **Combinatorial Surface Embeddings & Excess Identities**
  (`Cyclotomic31.CombinatorialMap`, `Cyclotomic31.Genus`):
  Heffter–Edmonds rotation systems, orientable Euler parity, Euler lower bound `g(C₃₁) ≥ 12`,
  exact excess identities `∑ (L - 3) f_L + 3F = |D|` and `∑ (L - 4) f_L + 4F = |D| + f_3`
  (yielding `4F ≤ 310 + f_3`, `F ≥ 102 → f_3 ≥ 98`, and `F = 100 → f_3 ≥ 90` on `C₃₁`),
  symmetry–asymmetry paradox (`c31_z31_invariant_no_triangles`, `g_sym ≥ 25`), and the explicit
  `F = 98, g = 14` witness (`g(C₃₁) ≤ 14`) with exact face-length spectrum `{3:85, 4:12, 7:1}`.
- **Lemma 1 (Local Pentagonal Prism Law)** (`Cyclotomic31.PentagonalPrism`):
  explicit `SimpleGraph.Iso` between `C31.induce (C31.neighborSet v)` and `C_5 □ K_2`,
  exact edge counts (10 `A`-edges, 5 `B`-rungs, 30 `C`-non-edges), `t_v + C_f ≤ 10`,
  `A_f ≤ 8`, `B_f ≤ 5`, `3A_f + 4B_f ≤ 32`, and strict impossibility of `(7, 2, 1)`.
- **Proposition 1 (Orientable Single-Vertex Algebraic Projection)**
  (`Cyclotomic31.CombinatorialMap`):
  reflection-length ceiling `c(π * ρ) ≤ d + 1 - c(π)` (`single_vertex_projection_ceiling`)
  and constructive spanning-tree merge attainment (`exists_optimal_single_cycle_projection`).
- **Proposition 2 (Signed-Rotation Euler Genus Extension)**
  (`Cyclotomic31.SignedProjection`):
  sharp ceiling `F_sig ≤ d + 1 - c(H_v)` across all `(ρ_v, s)` (`nonorient_projection_ceiling`)
  and constructive untwist-and-merge realization (`nonorient_projection_attainment`).
-/
