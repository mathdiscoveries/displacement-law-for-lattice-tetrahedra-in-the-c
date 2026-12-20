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
# Palomar Challenge: Displacement Law for Lattice Tetrahedra in the Cube (`displacement-law-for-lattice-tetrahedra-in-the-c`)

Self-contained tactic-free definitions and all 13 compared declarations of
`LatticeTetrahedraDisplacement` (6 core theorem parts and 7 structural lemmas;
generated and checked by AI systems).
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

/-! ## Compared Structural Lemmas -/

/-- Every integer `m ≥ 0` admits a unique balanced 3-part integer split `(a, b, c)`. -/
theorem balancedSplit_exists_unique (m : ℤ) (hm : 0 ≤ m) :
    ∃ a b c : ℤ, IsBalancedSplit m a b c ∧
      ∀ a' b' c' : ℤ, IsBalancedSplit m a' b' c' → a' = a ∧ b' = b ∧ c' = c := by
  sorry

/-- **Lemma 1 (Hadamard reduction)**: for every `P ∈ {0, ..., n}³` (`n ≥ 1`), the `3 × 3`
matrix `V = hadamardMatrix P` satisfies `4 * D(P) = |det V|`, `s(P) = 6n - w(V)`, and
every row of `V` lies in the rhombic dodecahedron `RD_n`. -/
theorem hadamard_reduction {n : ℤ} (hn : 1 ≤ n)
    (P : Fin 4 → Fin 3 → ℤ) (hP : InCubeGrid n P) :
    4 * sixVolume P = |(hadamardMatrix P).det| ∧
      displacement n P = 6 * n - assignWeight (hadamardMatrix P) ∧
      InRhombicDodecahedronRows n (hadamardMatrix P) := by
  sorry

/-- **Lemma 2 (Balanced-product smoothing)**: among nonnegative integer triples `(f₀, f₁, f₂)`
summing to `w`, the product `f₀ * f₁ * f₂` is maximized by the balanced split `(p, q, r)` of `w`. -/
theorem smoothing_product_bound {f₀ f₁ f₂ w p q r : ℤ}
    (hf₀ : 0 ≤ f₀) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂)
    (hsum : f₀ + f₁ + f₂ = w) (hsplit : IsBalancedSplit w p q r) :
    f₀ * f₁ * f₂ ≤ p * q * r := by
  sorry

/-- **Lemma 3 (Dominant-diagonal determinant bound)**: if `|V[k][k]| = 2n - e_k` and
`|V[k][p]| ≤ e_k` for `p ≠ k` with `0 ≤ e_k ≤ n`, then
`|det V| ≤ 4 n³ + 4 (n - e₀)(n - e₁)(n - e₂)`. -/
theorem dominant_diagonal_det_bound {n : ℤ} (V : Matrix (Fin 3) (Fin 3) ℤ) (e : Fin 3 → ℤ)
    (he_lo : ∀ k : Fin 3, 0 ≤ e k) (he_hi : ∀ k : Fin 3, e k ≤ n)
    (hdiag : ∀ k : Fin 3, |V k k| = 2 * n - e k)
    (hoff : ∀ k p : Fin 3, k ≠ p → |V k p| ≤ e k) :
    |V.det| ≤ 4 * n ^ 3 + 4 * (n - e 0) * (n - e 1) * (n - e 2) := by
  sorry

/-- **3×3 Egerváry cover theorem**: every nonnegative `3 × 3` integer matrix `A` admits
nonnegative integer row/column potentials `α, β` with `A[k][p] ≤ α k + β p` and
`∑ α + ∑ β = assignWeight A`. -/
theorem egervary_cover_3x3 (A : Matrix (Fin 3) (Fin 3) ℤ) (hA : ∀ k p : Fin 3, 0 ≤ A k p) :
    ∃ α β : Fin 3 → ℤ,
      (∀ k : Fin 3, 0 ≤ α k) ∧
      (∀ p : Fin 3, 0 ≤ β p) ∧
      (∀ k p : Fin 3, A k p ≤ α k + β p) ∧
      (∑ k : Fin 3, α k) + (∑ p : Fin 3, β p) = assignWeight A := by
  sorry

/-- **Lemma 5 (Assignment-weight determinant bound)**: for every integer `3 × 3` matrix `V`,
`|det V| ≤ 4 * p * q * r` where `(p, q, r)` is the balanced split of `assignWeight V`. -/
theorem assignWeight_det_bound (V : Matrix (Fin 3) (Fin 3) ℤ) {p q r : ℤ}
    (hsplit : IsBalancedSplit (assignWeight V) p q r) :
    |V.det| ≤ 4 * (p * q * r) := by
  sorry

/-- **Rhombic dodecahedron unmatched determinant bound (Lemma 4 + Hall case (b))**: if every
row of `V` lies in `RD_n` (`n ≥ 1`) and no permutation selects three entries with `|V[k][σ k]| ≥ n`,
then `|det V| ≤ 4 n³`. -/
theorem rhombic_dodecahedron_no_matching_det_bound {n : ℤ} (hn : 1 ≤ n)
    (V : Matrix (Fin 3) (Fin 3) ℤ) (hRD : InRhombicDodecahedronRows n V)
    (hno : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ k : Fin 3, n ≤ |V k (σ k)|) :
    |V.det| ≤ 4 * n ^ 3 := by
  sorry

/-! ## Compared Main Theorems -/

/-- **Main Theorem, Part 1 (Non-degeneracy ceiling)**: every non-degenerate tetrahedron `P`
in `{0, ..., n}³` (`n ≥ 1`) satisfies `s(P) ≤ 6n - 3`. -/
theorem nondegenerate_displacement_le {n : ℤ} (hn : 1 ≤ n)
    (P : Fin 4 → Fin 3 → ℤ) (hP : InCubeGrid n P) (hpos : 0 < sixVolume P) :
    displacement n P ≤ 6 * n - 3 := by
  sorry

/-- **Main Theorem, Part 2 (Lower displacement regime `s ≤ 3n`)**: if `s(P) ≤ 3n` and
`(a, b, c)` is the balanced split of `s(P)`, then `6 Vol(P) ≤ n³ + (n - a)(n - b)(n - c)`. -/
theorem lower_regime_bound {n : ℤ} (hn : 1 ≤ n)
    (P : Fin 4 → Fin 3 → ℤ) (hP : InCubeGrid n P)
    {a b c : ℤ} (hsplit : IsBalancedSplit (displacement n P) a b c)
    (hs : displacement n P ≤ 3 * n) :
    sixVolume P ≤ n ^ 3 + (n - a) * (n - b) * (n - c) := by
  sorry

/-- **Main Theorem, Part 3 (Upper displacement regime `3n ≤ s ≤ 6n - 3`)**: if
`3n ≤ s(P) ≤ 6n - 3` and `(a, b, c)` is the balanced split of `s(P) - 3n`, then
`6 Vol(P) ≤ (n - a)(n - b)(n - c)`. -/
theorem upper_regime_bound {n : ℤ} (hn : 1 ≤ n)
    (P : Fin 4 → Fin 3 → ℤ) (hP : InCubeGrid n P)
    {a b c : ℤ} (hsplit : IsBalancedSplit (displacement n P - 3 * n) a b c)
    (hs_lo : 3 * n ≤ displacement n P) (hs_hi : displacement n P ≤ 6 * n - 3) :
    sixVolume P ≤ (n - a) * (n - b) * (n - c) := by
  sorry

/-- **Main Theorem, Part 4a (Lower-regime sharpness)**: for every `n ≥ 1` and `0 ≤ s ≤ 3n`,
there exist four distinct grid points `P ∈ {0, ..., n}³` with `s(P) = s` and
`6 Vol(P) = n³ + (n - a)(n - b)(n - c)`. -/
theorem lower_regime_attained {n s a b c : ℤ} (hn : 1 ≤ n)
    (hs_lo : 0 ≤ s) (hs_hi : s ≤ 3 * n) (hsplit : IsBalancedSplit s a b c) :
    ∃ P : Fin 4 → Fin 3 → ℤ,
      InCubeGrid n P ∧
      Function.Injective P ∧
      displacement n P = s ∧
      sixVolume P = n ^ 3 + (n - a) * (n - b) * (n - c) := by
  sorry

/-- **Main Theorem, Part 4b (Upper-regime sharpness)**: for every `n ≥ 1` and `3n ≤ s ≤ 6n - 3`,
there exist four distinct grid points `P ∈ {0, ..., n}³` with `s(P) = s` and
`6 Vol(P) = (n - a)(n - b)(n - c)`. -/
theorem upper_regime_attained {n s a b c : ℤ} (hn : 1 ≤ n)
    (hs_lo : 3 * n ≤ s) (hs_hi : s ≤ 6 * n - 3) (hsplit : IsBalancedSplit (s - 3 * n) a b c) :
    ∃ P : Fin 4 → Fin 3 → ℤ,
      InCubeGrid n P ∧
      Function.Injective P ∧
      displacement n P = s ∧
      sixVolume P = (n - a) * (n - b) * (n - c) := by
  sorry

/-- **Main Theorem, Part 4c (Boundary agreement at `s = 3n`)**: at `s = 3n`, both regime
formulas evaluate to `n³`. -/
theorem boundary_formulas_agree {n a₁ b₁ c₁ a₂ b₂ c₂ : ℤ} (hn : 1 ≤ n)
    (h₁ : IsBalancedSplit (3 * n) a₁ b₁ c₁) (h₂ : IsBalancedSplit 0 a₂ b₂ c₂) :
    n ^ 3 + (n - a₁) * (n - b₁) * (n - c₁) = n ^ 3 ∧
      (n - a₂) * (n - b₂) * (n - c₂) = n ^ 3 := by
  sorry

end LatticeTetrahedraDisplacement
