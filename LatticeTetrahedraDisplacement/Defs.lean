/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for `LatticeTetrahedraDisplacement`

Defines cube-grid membership, the two inscribed regular tetrahedra `T₀, T₁`,
taxicab transport cost and displacement `s(P)`, the `4 × 4` volume determinant `D(P)`,
balanced 3-part integer splits, Hadamard reduction `V`, assignment weight `w(V)`,
and rhombic dodecahedron row membership `RD_n`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace LatticeTetrahedraDisplacement

/-- Membership of a 4-point configuration `P : Fin 4 → Fin 3 → ℤ` in the cube grid
`{0, ..., n}^3`. -/
def InCubeGrid (n : ℤ) (P : Fin 4 → Fin 3 → ℤ) : Prop :=
  ∀ i : Fin 4, ∀ k : Fin 3, 0 ≤ P i k ∧ P i k ≤ n

/-- The two regular tetrahedra inscribed in `{0, ..., n}^3`:
- `regularTet n false` is `T₀ = {(0,0,0), (n,n,0), (n,0,n), (0,n,n)}` (even count of `n`'s);
- `regularTet n true` is `T₁ = {(n,n,n), (0,0,n), (0,n,0), (n,0,0)}` (odd count of `n`'s). -/
def regularTet (n : ℤ) (e : Bool) (i : Fin 4) (k : Fin 3) : ℤ :=
  match e, i.1, k.1 with
  | false, 0, _ => 0
  | false, 1, 0 => n
  | false, 1, 1 => n
  | false, 1, _ => 0
  | false, 2, 0 => n
  | false, 2, 1 => 0
  | false, 2, _ => n
  | false, _, 0 => 0
  | false, _, 1 => n
  | false, _, _ => n
  | true, 0, _ => n
  | true, 1, 0 => 0
  | true, 1, 1 => 0
  | true, 1, _ => n
  | true, 2, 0 => 0
  | true, 2, 1 => n
  | true, 2, _ => 0
  | true, _, 0 => n
  | true, _, 1 => 0
  | true, _, _ => 0

/-- Total `ℓ₁` (taxicab) transport distance moving `P_i` to `T_e(f(i))` for a fixed choice
`e : Bool` of inscribed regular tetrahedron and bijection `f : Equiv.Perm (Fin 4)`. -/
def transportCost (n : ℤ) (P : Fin 4 → Fin 3 → ℤ) (e : Bool) (f : Equiv.Perm (Fin 4)) : ℤ :=
  ∑ i : Fin 4, ∑ k : Fin 3, |P i k - regularTet n e (f i) k|

/-- Minimum total taxicab displacement `s(P)` over both inscribed regular tetrahedra `T₀, T₁`
and all 24 bijections `f : Equiv.Perm (Fin 4)`. -/
def displacement (n : ℤ) (P : Fin 4 → Fin 3 → ℤ) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : Bool × Equiv.Perm (Fin 4) => transportCost n P p.1 p.2)

/-- The `4 × 4` homogeneous coordinate matrix `[1 | P]` with rows `(1, P i 0, P i 1, P i 2)`. -/
def augMatrix (P : Fin 4 → Fin 3 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j =>
    match j.1 with
    | 0 => 1
    | 1 => P i 0
    | 2 => P i 1
    | _ => P i 2

/-- Six times the Euclidean volume of the lattice tetrahedron `P`, equal to `|det [1 | P]|`. -/
def sixVolume (P : Fin 4 → Fin 3 → ℤ) : ℤ :=
  |(augMatrix P).det|

/-- `(a, b, c)` is the balanced (most even) 3-part integer split of `m ≥ 0`:
`0 ≤ a`, `a + b + c = m`, and `a ≤ b ≤ c ≤ a + 1`. -/
def IsBalancedSplit (m a b c : ℤ) : Prop :=
  0 ≤ a ∧ a + b + c = m ∧ a ≤ b ∧ b ≤ c ∧ c ≤ a + 1

/-- The three non-constant Walsh-Hadamard sign vectors on `Fin 4`:
`h₀ = (1, 1, -1, -1)`, `h₁ = (1, -1, 1, -1)`, `h₂ = (1, -1, -1, 1)`. -/
def hadamardSign (p : Fin 3) (i : Fin 4) : ℤ :=
  match p.1, i.1 with
  | 0, 0 => 1
  | 0, 1 => 1
  | 0, _ => -1
  | 1, 0 => 1
  | 1, 2 => 1
  | 1, _ => -1
  | _, 0 => 1
  | _, 3 => 1
  | _, _ => -1

/-- The `3 × 3` Hadamard-reduced integer matrix `V[k][p] = ∑ i, P i k * hadamardSign p i`. -/
def hadamardMatrix (P : Fin 4 → Fin 3 → ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun k p => ∑ i : Fin 4, P i k * hadamardSign p i

/-- Sum of absolute entries along permutation `σ : Equiv.Perm (Fin 3)`. -/
def permWeight (V : Matrix (Fin 3) (Fin 3) ℤ) (σ : Equiv.Perm (Fin 3)) : ℤ :=
  ∑ k : Fin 3, |V k (σ k)|

/-- Maximum assignment weight `w(V) = max_{σ ∈ S₃} ∑ k, |V k (σ k)|`. -/
def assignWeight (V : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty (permWeight V)

/-- Row membership of `V` in the scaled rhombic dodecahedron
`RD_n = { v ∈ ℝ³ : |v_p| + |v_q| ≤ 2n for all p ≠ q }`. -/
def InRhombicDodecahedronRows (n : ℤ) (V : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  ∀ k p q : Fin 3, p ≠ q → |V k p| + |V k q| ≤ 2 * n

end LatticeTetrahedraDisplacement
