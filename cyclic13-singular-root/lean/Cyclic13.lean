import Cyclic13.Data
import Cyclic13.PolyCheck
import Cyclic13.Irreducibility
import Cyclic13.Multiplicity
import Cyclic13.SingularRoot
import Cyclic13.LocalElimination
import Cyclic13.Hadamard

/-!
# An Isolated Singular Cyclic 13-Root of Corank 2 and Multiplicity 4

Umbrella module assembling the complete Lean 4 + Mathlib formalization of:
- **Proposition 1** (`Cyclic13.Irreducibility`, `Cyclic13.SingularRoot`):
  palindromicity and `ℚ`-irreducibility of `f₁₃(t)` (via Rabin's mod-7 criterion and Gauss's
  lemma), the order-6 Galois automorphism `φ` on `K₁₃ = ℚ[t]/(f₁₃)` with `x_{±2^k mod 13} = φ^k(t)`,
  the 3-variable symmetry reduction, and all 12 cyclic-13 equations for every complex root `α` of `f₁₃`.
- **Theorem 2** (`Cyclic13.SingularRoot`, `Cyclic13.Multiplicity`,
  `Cyclic13.LocalElimination`):
  exact Mathlib Fréchet derivative `hasFDerivAt_cyclicSystem`, exact Jacobian rank 10 and corank 2
  with canonical even kernel basis `{E⁽¹⁾, E⁽²⁾}`, exact 3×3 reduced Jacobian rank 2 / corank 1,
  non-vanishing Lyapunov–Schmidt resultant `Res(Q₁, Q₂)(α) ≠ 0`, end-to-end 12-variable formal
  Lyapunov–Schmidt elimination `cyclic13_local_algebra_iso` yielding exact 12-variable local
  intersection multiplicity 4 (`cyclic13_local_multiplicity_four`), topological isolation in `ℂ¹²`
  (`cyclic13_root_isolated`), unified end-to-end theorem
  `exists_isolated_singular_cyclic_13_root_mult4`, and disproof of prime-length simplicity for
  cyclic `p`-roots.
- **Proposition 3** (`Cyclic13.Hadamard`):
  exact trace factorization `f₁₃(t) = t⁶ g(t + t⁻¹)`, IVT root classification (6 unit-modulus
  complex roots and 6 non-unit real roots), unit-torus coordinates `|x_j(τ)| = 1`, the 13×13
  circulant complex Hadamard matrix `H(τ) H(τ)ᴴ = 13 I₁₃`, and non-equivalence to any Butson-type
  Hadamard matrix.
-/
