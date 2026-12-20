/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LatticeTetrahedraDisplacement.Defs
public import LatticeTetrahedraDisplacement.Hadamard
public import LatticeTetrahedraDisplacement.Smoothing
public import LatticeTetrahedraDisplacement.HallAndEgervary

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dominant-Diagonal Bound, Rhombic Dodecahedron Vertices, and Lower Regime (`DominantAndRD.lean`)

Proves:
- `dominant_diagonal_det_bound` (Lemma 3): `|det V| ≤ 4 n³ + 4 (n - e₀)(n - e₁)(n - e₂)`;
- `rhombic_dodecahedron_no_matching_det_bound` (Lemma 4 + Hall case (b)): `|det V| ≤ 4 n³`
  whenever `n ≥ 1`, rows lie in `RD_n`, and no permutation `σ` satisfies `|V[k][σ(k)]| ≥ n` for every row `k`;
- `lower_regime_bound` (Main Theorem, Part 2): for `s ≤ 3n`, `D(P) ≤ n³ + (n - a)(n - b)(n - c)`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace LatticeTetrahedraDisplacement

/-! ## Lemma 3: Dominant-Diagonal Determinant Bound -/

private lemma dominant_diagonal_corner {n e0 e1 e2 u01 u02 u10 u12 u20 u21 : ℤ}
    (he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (he0n : e0 ≤ n) (he1n : e1 ≤ n) (he2n : e2 ≤ n)
    (h01 : u01 = 1 ∨ u01 = -1) (h02 : u02 = 1 ∨ u02 = -1)
    (h10 : u10 = 1 ∨ u10 = -1) (h12 : u12 = 1 ∨ u12 = -1)
    (h20 : u20 = 1 ∨ u20 = -1) (h21 : u21 = 1 ∨ u21 = -1) :
    |det9 (2 * n - e0) (u01 * e0) (u02 * e0)
          (u10 * e1) (2 * n - e1) (u12 * e1)
          (u20 * e2) (u21 * e2) (2 * n - e2)| ≤
      4 * n ^ 3 + 4 * (n - e0) * (n - e1) * (n - e2) := by
  let d0 := 2 * n - e0
  let d1 := 2 * n - e1
  let d2 := 2 * n - e2
  let E := e0 * e1 * e2
  let A0 := d0 * e1 * e2
  let A1 := d1 * e0 * e2
  let A2 := d2 * e0 * e1
  let r1 := u01 * u12 * u20
  let r2 := u02 * u10 * u21
  let t0 := -(u12 * u21)
  let t1 := -(u02 * u20)
  let t2 := -(u01 * u10)
  have hexp :
      det9 d0 (u01 * e0) (u02 * e0) (u10 * e1) d1 (u12 * e1) (u20 * e2) (u21 * e2) d2 =
        d0 * d1 * d2 + (r1 + r2) * E + t0 * A0 + t1 * A1 + t2 * A2 := by
    dsimp only [det9, E, A0, A1, A2, r1, r2, t0, t1, t2]
    ring
  have hclosed : d0 * d1 * d2 + A0 + A1 + A2 = 4 * n ^ 3 + 4 * (n - e0) * (n - e1) * (n - e2) := by
    dsimp only [d0, d1, d2, A0, A1, A2]
    ring
  have hd0 : e0 ≤ d0 := by dsimp only [d0]; omega
  have hd1 : e1 ≤ d1 := by dsimp only [d1]; omega
  have hd2 : e2 ≤ d2 := by dsimp only [d2]; omega
  have hEA0 : E ≤ A0 := by
    dsimp only [E, A0]; nlinarith [mul_nonneg he1 he2]
  have hEA1 : E ≤ A1 := by
    dsimp only [E, A1]; nlinarith [mul_nonneg he0 he2]
  have hEA2 : E ≤ A2 := by
    dsimp only [E, A2]; nlinarith [mul_nonneg he0 he1]
  have hEd : E ≤ d0 * d1 * d2 := by
    have h01' : e0 * e1 ≤ d0 * d1 := by nlinarith
    have hd01 : 0 ≤ d0 * d1 := by nlinarith
    dsimp only [E]; nlinarith
  have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
  have hA0_nn : 0 ≤ A0 := le_trans hE_nn hEA0
  have hA1_nn : 0 ≤ A1 := le_trans hE_nn hEA1
  have hA2_nn : 0 ≤ A2 := le_trans hE_nn hEA2
  have hprod_sign : r1 * r2 * t0 * t1 * t2 = -1 := by
    have hsq : ∀ s : ℤ, (s = 1 ∨ s = -1) → s * s = 1 := by rintro s (rfl | rfl) <;> norm_num
    dsimp only [r1, r2, t0, t1, t2]
    have h1 := hsq u01 h01; have h2 := hsq u02 h02; have h3 := hsq u10 h10
    have h4 := hsq u12 h12; have h5 := hsq u20 h20; have h6 := hsq u21 h21
    have hmul : (u01 * u12 * u20) * (u02 * u10 * u21) * -(u12 * u21) * -(u02 * u20) * -(u01 * u10) =
        -((u01 * u01) * (u02 * u02) * (u10 * u10) * (u12 * u12) * (u20 * u20) * (u21 * u21)) := by
      ring
    rw [hmul, h1, h2, h3, h4, h5, h6]
    norm_num
  have hr1 : r1 = 1 ∨ r1 = -1 := by
    rcases h01 with rfl | rfl <;> rcases h12 with rfl | rfl <;> rcases h20 with rfl | rfl <;>
      simp [r1]
  have hr2 : r2 = 1 ∨ r2 = -1 := by
    rcases h02 with rfl | rfl <;> rcases h10 with rfl | rfl <;> rcases h21 with rfl | rfl <;>
      simp [r2]
  have ht0 : t0 = 1 ∨ t0 = -1 := by
    rcases h12 with rfl | rfl <;> rcases h21 with rfl | rfl <;> simp [t0]
  have ht1 : t1 = 1 ∨ t1 = -1 := by
    rcases h02 with rfl | rfl <;> rcases h20 with rfl | rfl <;> simp [t1]
  have ht2 : t2 = 1 ∨ t2 = -1 := by
    rcases h01 with rfl | rfl <;> rcases h10 with rfl | rfl <;> simp [t2]
  rw [← hclosed]
  change |det9 d0 (u01 * e0) (u02 * e0) (u10 * e1) d1 (u12 * e1) (u20 * e2) (u21 * e2) d2| ≤ _
  rw [hexp, abs_le]
  rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2 <;>
  rcases ht0 with h3 | h3 <;> rcases ht1 with h4 | h4 <;> rcases ht2 with h5 | h5 <;>
  simp only [h1, h2, h3, h4, h5] at hprod_sign ⊢ <;>
  omega

/-- **Lemma 3 (Dominant-diagonal determinant bound)**: if `|V[k][k]| = 2n - e_k` and
`|V[k][p]| ≤ e_k` for `p ≠ k` with `0 ≤ e_k ≤ n`, then
`|det V| ≤ 4 n³ + 4 (n - e₀)(n - e₁)(n - e₂)`. -/
theorem dominant_diagonal_det_bound {n : ℤ} (V : Matrix (Fin 3) (Fin 3) ℤ) (e : Fin 3 → ℤ)
    (he_lo : ∀ k : Fin 3, 0 ≤ e k) (he_hi : ∀ k : Fin 3, e k ≤ n)
    (hdiag : ∀ k : Fin 3, |V k k| = 2 * n - e k)
    (hoff : ∀ k p : Fin 3, k ≠ p → |V k p| ≤ e k) :
    |V.det| ≤ 4 * n ^ 3 + 4 * (n - e 0) * (n - e 1) * (n - e 2) := by
  -- Multiply each row k by sign s_k ∈ {-1, 1} so the diagonal becomes 2n - e_k ≥ 0.
  let s : Fin 3 → ℤ := fun k => if V k k < 0 then -1 else 1
  have hs_pm : ∀ k : Fin 3, s k = 1 ∨ s k = -1 := fun k => by
    dsimp only [s]; split_ifs <;> simp
  have hs_diag : ∀ k : Fin 3, s k * V k k = 2 * n - e k := fun k => by
    dsimp only [s]; split_ifs with h
    · have := abs_of_neg h; linarith [hdiag k]
    · have := abs_of_nonneg (show 0 ≤ V k k by omega); linarith [hdiag k]
  let W : Matrix (Fin 3) (Fin 3) ℤ := fun k p => s k * V k p
  have hdetW : |W.det| = |V.det| := by
    have hmul : W.det = (s 0 * s 1 * s 2) * V.det := by
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      dsimp only [W]
      ring
    rw [hmul, abs_mul]
    have habs : |s 0 * s 1 * s 2| = 1 := by
      rcases hs_pm 0 with h0 | h0 <;> rcases hs_pm 1 with h1 | h1 <;>
        rcases hs_pm 2 with h2 | h2 <;> simp [h0, h1, h2]
    rw [habs, one_mul]
  have hW_off : ∀ k p : Fin 3, k ≠ p → |W k p| ≤ e k := fun k p hne => by
    dsimp only [W]; rw [abs_mul]
    have : |s k| = 1 := by rcases hs_pm k with h | h <;> simp [h]
    rw [this, one_mul]; exact hoff k p hne
  rw [← hdetW, det_eq_det9]
  have hd0 : W 0 0 = 2 * n - e 0 := hs_diag 0
  have hd1 : W 1 1 = 2 * n - e 1 := hs_diag 1
  have hd2 : W 2 2 = 2 * n - e 2 := hs_diag 2
  rw [hd0, hd1, hd2]
  -- Peel off the 6 off-diagonal entries by affine box reduction.
  let B := 4 * n ^ 3 + 4 * (n - e 0) * (n - e 1) * (n - e 2)
  have step : ∀ (c0 c1 x m : ℤ), 0 ≤ m → |x| ≤ m →
      (∀ u : ℤ, (u = 1 ∨ u = -1) → |c0 + c1 * (u * m)| ≤ B) →
      |c0 + c1 * x| ≤ B := by
    intro c0 c1 x m hm hx hu
    apply abs_affine_le_of_endpoints hm hx
    · simpa using hu 1 (Or.inl rfl)
    · simpa using hu (-1) (Or.inr rfl)
  let d0 := 2 * n - e 0; let d1 := 2 * n - e 1; let d2 := 2 * n - e 2
  change |det9 d0 (W 0 1) (W 0 2) (W 1 0) d1 (W 1 2) (W 2 0) (W 2 1) d2| ≤ B
  have e01 : det9 d0 (W 0 1) (W 0 2) (W 1 0) d1 (W 1 2) (W 2 0) (W 2 1) d2 =
      (d0 * (d1 * d2 - W 1 2 * W 2 1) + W 0 2 * (W 1 0 * W 2 1 - d1 * W 2 0)) +
      (-(W 1 0 * d2 - W 1 2 * W 2 0)) * W 0 1 := by unfold det9; ring
  rw [e01]; refine step _ _ (W 0 1) (e 0) (he_lo 0) (hW_off 0 1 (by decide)) fun u01 hu01 => ?_
  have e02 : (d0 * (d1 * d2 - W 1 2 * W 2 1) + W 0 2 * (W 1 0 * W 2 1 - d1 * W 2 0)) +
      (-(W 1 0 * d2 - W 1 2 * W 2 0)) * (u01 * e 0) =
      (d0 * (d1 * d2 - W 1 2 * W 2 1) - (u01 * e 0) * (W 1 0 * d2 - W 1 2 * W 2 0)) +
      (W 1 0 * W 2 1 - d1 * W 2 0) * W 0 2 := by ring
  rw [e02]; refine step _ _ (W 0 2) (e 0) (he_lo 0) (hW_off 0 2 (by decide)) fun u02 hu02 => ?_
  have e10 : (d0 * (d1 * d2 - W 1 2 * W 2 1) - (u01 * e 0) * (W 1 0 * d2 - W 1 2 * W 2 0)) +
      (W 1 0 * W 2 1 - d1 * W 2 0) * (u02 * e 0) =
      (d0 * (d1 * d2 - W 1 2 * W 2 1) + (u01 * e 0) * W 1 2 * W 2 0 - (u02 * e 0) * d1 * W 2 0) +
      ((u02 * e 0) * W 2 1 - (u01 * e 0) * d2) * W 1 0 := by ring
  rw [e10]; refine step _ _ (W 1 0) (e 1) (he_lo 1) (hW_off 1 0 (by decide)) fun u10 hu10 => ?_
  have e12 : (d0 * (d1 * d2 - W 1 2 * W 2 1) + (u01 * e 0) * W 1 2 * W 2 0 - (u02 * e 0) * d1 * W 2 0) +
      ((u02 * e 0) * W 2 1 - (u01 * e 0) * d2) * (u10 * e 1) =
      (d0 * d1 * d2 - (u02 * e 0) * d1 * W 2 0 + ((u02 * e 0) * W 2 1 - (u01 * e 0) * d2) * (u10 * e 1)) +
      ((u01 * e 0) * W 2 0 - d0 * W 2 1) * W 1 2 := by ring
  rw [e12]; refine step _ _ (W 1 2) (e 1) (he_lo 1) (hW_off 1 2 (by decide)) fun u12 hu12 => ?_
  have e20 : (d0 * d1 * d2 - (u02 * e 0) * d1 * W 2 0 + ((u02 * e 0) * W 2 1 - (u01 * e 0) * d2) * (u10 * e 1)) +
      ((u01 * e 0) * W 2 0 - d0 * W 2 1) * (u12 * e 1) =
      (d0 * d1 * d2 + ((u02 * e 0) * W 2 1 - (u01 * e 0) * d2) * (u10 * e 1) - d0 * W 2 1 * (u12 * e 1)) +
      ((u01 * e 0) * (u12 * e 1) - (u02 * e 0) * d1) * W 2 0 := by ring
  rw [e20]; refine step _ _ (W 2 0) (e 2) (he_lo 2) (hW_off 2 0 (by decide)) fun u20 hu20 => ?_
  have e21 : (d0 * d1 * d2 + ((u02 * e 0) * W 2 1 - (u01 * e 0) * d2) * (u10 * e 1) - d0 * W 2 1 * (u12 * e 1)) +
      ((u01 * e 0) * (u12 * e 1) - (u02 * e 0) * d1) * (u20 * e 2) =
      (d0 * d1 * d2 - (u01 * e 0) * d2 * (u10 * e 1) + ((u01 * e 0) * (u12 * e 1) - (u02 * e 0) * d1) * (u20 * e 2)) +
      ((u02 * e 0) * (u10 * e 1) - d0 * (u12 * e 1)) * W 2 1 := by ring
  rw [e21]; refine step _ _ (W 2 1) (e 2) (he_lo 2) (hW_off 2 1 (by decide)) fun u21 hu21 => ?_
  have hfin : (d0 * d1 * d2 - (u01 * e 0) * d2 * (u10 * e 1) + ((u01 * e 0) * (u12 * e 1) - (u02 * e 0) * d1) * (u20 * e 2)) +
      ((u02 * e 0) * (u10 * e 1) - d0 * (u12 * e 1)) * (u21 * e 2) =
      det9 d0 (u01 * e 0) (u02 * e 0) (u10 * e 1) d1 (u12 * e 1) (u20 * e 2) (u21 * e 2) d2 := by
    unfold det9; ring
  rw [hfin]
  exact dominant_diagonal_corner (he_lo 0) (he_lo 1) (he_lo 2) (he_hi 0) (he_hi 1) (he_hi 2)
    hu01 hu02 hu10 hu12 hu20 hu21

/-! ## Lemma 4 and Rhombic Dodecahedron Vertex Convexity over `ℚ` -/

/-- Determinant of a `3 × 3` rational row triple `(r0, r1, r2)`. -/
private def detQ (r0 r1 r2 : Fin 3 → ℚ) : ℚ :=
  r0 0 * (r1 1 * r2 2 - r1 2 * r2 1) -
  r0 1 * (r1 0 * r2 2 - r1 2 * r2 0) +
  r0 2 * (r1 0 * r2 1 - r1 1 * r2 0)

/-- The 14 vertices of the unit rhombic dodecahedron `RD₁`:
- `cubeVert`: `(±1, ±1, ±1)` (8 cube vertices)
- `apexVert p s`: `±2 e_p` (6 apexes on axes `p ∈ Fin 3`). -/
private def IsCubeVert (v : Fin 3 → ℚ) : Prop :=
  ∀ p : Fin 3, v p = 1 ∨ v p = -1

private def IsApexOn (p : Fin 3) (v : Fin 3 → ℚ) : Prop :=
  (v p = 2 ∨ v p = -2) ∧ ∀ q : Fin 3, q ≠ p → v q = 0

private def IsRDVert (v : Fin 3 → ℚ) : Prop :=
  IsCubeVert v ∨ ∃ p : Fin 3, IsApexOn p v

private lemma detQ_abs_le_of_convex {r0 r0' r1 r2 : Fin 3 → ℚ} {lam B : ℚ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (ha : |detQ r0 r1 r2| ≤ B) (hb : |detQ r0' r1 r2| ≤ B) :
    |detQ (fun p => lam * r0 p + (1 - lam) * r0' p) r1 r2| ≤ B := by
  have hlin : detQ (fun p => lam * r0 p + (1 - lam) * r0' p) r1 r2 =
      lam * detQ r0 r1 r2 + (1 - lam) * detQ r0' r1 r2 := by
    unfold detQ; ring
  rw [hlin]
  have htri := abs_add_le (lam * detQ r0 r1 r2) ((1 - lam) * detQ r0' r1 r2)
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (show 0 ≤ 1 - lam by linarith)] at htri
  nlinarith

private lemma detQ_cycle (r0 r1 r2 : Fin 3 → ℚ) : detQ r0 r1 r2 = detQ r1 r2 r0 := by
  unfold detQ; ring

private lemma detQ_swap01 (r0 r1 r2 : Fin 3 → ℚ) : detQ r0 r1 r2 = -detQ r1 r0 r2 := by
  unfold detQ; ring

/-- Any row in the unit cube `[-1, 1]³` satisfies `|detQ r r1 r2| ≤ B` if every cube vertex
`(±1, ±1, ±1)` does. -/
private lemma detQ_cube_reduction {r r1 r2 : Fin 3 → ℚ} {B : ℚ}
    (hr : ∀ p : Fin 3, |r p| ≤ 1)
    (hvert : ∀ v : Fin 3 → ℚ, IsCubeVert v → |detQ v r1 r2| ≤ B) :
    |detQ r r1 r2| ≤ B := by
  have hstep : ∀ (x : ℚ) (f : ℚ → ℚ), |x| ≤ 1 →
      (∀ u : ℚ, (u = 1 ∨ u = -1) → |f u| ≤ B) →
      (∃ c0 c1 : ℚ, ∀ t, f t = c0 + c1 * t) →
      |f x| ≤ B := by
    intro x f hx hu ⟨c0, c1, hf⟩
    rw [hf x]
    have h1 := hu 1 (Or.inl rfl); rw [hf 1] at h1
    have h2 := hu (-1) (Or.inr rfl); rw [hf (-1)] at h2
    rw [abs_le] at hx h1 h2 ⊢
    rcases le_total 0 c1 with hc | hc <;> constructor <;> nlinarith
  have h0 : |detQ (fun p => match p.1 with | 0 => r 0 | 1 => r 1 | _ => r 2) r1 r2| ≤ B := by
    refine hstep (r 0) (fun t => detQ (fun p => match p.1 with | 0 => t | 1 => r 1 | _ => r 2) r1 r2)
      (hr 0) (fun u0 hu0 => ?_)
      ⟨-(r 1 * (r1 0 * r2 2 - r1 2 * r2 0)) + r 2 * (r1 0 * r2 1 - r1 1 * r2 0),
        r1 1 * r2 2 - r1 2 * r2 1, fun t => by unfold detQ; simp; ring⟩
    refine hstep (r 1) (fun t => detQ (fun p => match p.1 with | 0 => u0 | 1 => t | _ => r 2) r1 r2)
      (hr 1) (fun u1 hu1 => ?_)
      ⟨u0 * (r1 1 * r2 2 - r1 2 * r2 1) + r 2 * (r1 0 * r2 1 - r1 1 * r2 0),
        -(r1 0 * r2 2 - r1 2 * r2 0), fun t => by unfold detQ; simp; ring⟩
    refine hstep (r 2) (fun t => detQ (fun p => match p.1 with | 0 => u0 | 1 => u1 | _ => t) r1 r2)
      (hr 2) (fun u2 hu2 => ?_)
      ⟨u0 * (r1 1 * r2 2 - r1 2 * r2 1) - u1 * (r1 0 * r2 2 - r1 2 * r2 0),
        r1 0 * r2 1 - r1 1 * r2 0, fun t => by unfold detQ; simp; ring⟩
    apply hvert
    intro p; fin_cases p <;> simp [hu0, hu1, hu2]
  have heq : (fun p : Fin 3 => match p.1 with | 0 => r 0 | 1 => r 1 | _ => r 2) = r := by
    funext p; fin_cases p <;> rfl
  rwa [heq] at h0

/-- Any row `r` in the unit rhombic dodecahedron `RD₁` (with `|r p| + |r q| ≤ 2` for `p ≠ q`)
and allowed apex set `P : Fin 3 → Prop` (meaning `|r p| > 1 → P p`) satisfies `|detQ r r1 r2| ≤ B`
if every cube vertex and every apex on an axis satisfying `P` does. -/
private lemma detQ_rd_reduction {r r1 r2 : Fin 3 → ℚ} {B : ℚ} {P : Fin 3 → Prop}
    (hrd : ∀ p q : Fin 3, p ≠ q → |r p| + |r q| ≤ 2)
    (hallow : ∀ p : Fin 3, 1 < |r p| → P p)
    (hcube : ∀ v : Fin 3 → ℚ, IsCubeVert v → |detQ v r1 r2| ≤ B)
    (hapex : ∀ p : Fin 3, P p → ∀ v : Fin 3 → ℚ, IsApexOn p v → |detQ v r1 r2| ≤ B) :
    |detQ r r1 r2| ≤ B := by
  by_cases hall : ∀ p : Fin 3, |r p| ≤ 1
  · exact detQ_cube_reduction hall hcube
  · push Not at hall
    rcases hall with ⟨p₀, hp₀⟩
    have hP0 : P p₀ := hallow p₀ hp₀
    have hle2 : |r p₀| ≤ 2 := by
      have hq : ∃ q : Fin 3, q ≠ p₀ := by
        fin_cases p₀ <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
      rcases hq with ⟨q, hqne⟩
      have := hrd p₀ q hqne.symm
      have := abs_nonneg (r q)
      linarith
    have hother : ∀ q : Fin 3, q ≠ p₀ → |r q| ≤ 2 - |r p₀| := fun q hq => by
      have := hrd p₀ q hq.symm; linarith
    let sgn : ℚ := if 0 ≤ r p₀ then 1 else -1
    have hsgn_pm : sgn = 1 ∨ sgn = -1 := by dsimp only [sgn]; split_ifs <;> simp
    have hrp_eq : r p₀ = sgn * |r p₀| := by
      dsimp only [sgn]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), neg_neg]
    let apex : Fin 3 → ℚ := fun q => if q = p₀ then 2 * sgn else 0
    have hapex_is : IsApexOn p₀ apex := by
      refine ⟨?_, fun q hq => by simp [apex, hq]⟩
      dsimp only [apex]; simp only [ite_true]
      rcases hsgn_pm with h | h <;> simp [h]
    by_cases h2 : |r p₀| = 2
    · have hreq : r = apex := by
        funext q
        by_cases hq : q = p₀
        · subst hq; dsimp only [apex]; simp only [↓reduceIte]; rw [hrp_eq, h2]; ring
        · have := hother q hq; have := abs_nonneg (r q)
          have hz : r q = 0 := abs_eq_zero.mp (by linarith)
          dsimp only [apex]; simp only [hq, ite_false]; exact hz
      rw [hreq]
      exact hapex p₀ hP0 apex hapex_is
    · -- 1 < |r p₀| < 2: express r = λ * apex + (1 - λ) * u with u ∈ [-1, 1]³
      have hlt2 : |r p₀| < 2 := lt_of_le_of_ne hle2 h2
      let lam : ℚ := |r p₀| - 1
      have hlam0 : 0 ≤ lam := by dsimp only [lam]; linarith
      have hlam1 : lam ≤ 1 := by dsimp only [lam]; linarith
      have h1ml_pos : 0 < 1 - lam := by dsimp only [lam]; linarith
      let u : Fin 3 → ℚ := fun q => if q = p₀ then sgn else r q / (1 - lam)
      have hu_cube : ∀ q : Fin 3, |u q| ≤ 1 := by
        intro q
        dsimp only [u]; split_ifs with hq
        · rcases hsgn_pm with h | h <;> simp [h]
        · rw [abs_div, abs_of_pos h1ml_pos, div_le_one h1ml_pos]
          have := hother q hq
          dsimp only [lam]; linarith
      have hdecomp : r = fun q => lam * apex q + (1 - lam) * u q := by
        funext q
        dsimp only [apex, u]; split_ifs with hq
        · subst hq; rw [hrp_eq]; dsimp only [lam]; ring
        · have hne : (1 - lam) ≠ 0 := ne_of_gt h1ml_pos
          rw [mul_zero, zero_add, mul_div_cancel₀ _ hne]
      rw [hdecomp]
      exact detQ_abs_le_of_convex hlam0 hlam1
        (hapex p₀ hP0 apex hapex_is)
        (detQ_cube_reduction hu_cube hcube)

/-- **Lemma 4 (Vertices of `RD₁`)**: for three `RD₁` vertices `v0, v1, v2`, if they do NOT form
three apexes on three distinct axes, then `|detQ v0 v1 v2| ≤ 4`. -/
private lemma detQ_rd_verts_le_four {v0 v1 v2 : Fin 3 → ℚ}
    (hv0 : IsRDVert v0) (hv1 : IsRDVert v1) (hv2 : IsRDVert v2)
    (hnot3 : ¬ ∃ p0 p1 p2 : Fin 3,
      p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ IsApexOn p0 v0 ∧ IsApexOn p1 v1 ∧ IsApexOn p2 v2) :
    |detQ v0 v1 v2| ≤ 4 := by
  have hcube_cube_cube : ∀ a b c : Fin 3 → ℚ,
      IsCubeVert a → IsCubeVert b → IsCubeVert c → |detQ a b c| ≤ 4 := by
    intro a b c ha hb hc
    have toInt : ∀ v : Fin 3 → ℚ, IsCubeVert v → ∃ w : Fin 3 → ℤ,
        (∀ p, w p = 1 ∨ w p = -1) ∧ ∀ p, v p = (w p : ℚ) := by
      intro v hv
      have h : ∀ p : Fin 3, ∃ z : ℤ, (z = 1 ∨ z = -1) ∧ v p = (z : ℚ) := fun p => by
        rcases hv p with h1 | h1
        · exact ⟨1, Or.inl rfl, by simpa using h1⟩
        · exact ⟨-1, Or.inr rfl, by simpa using h1⟩
      choose w hw1 hw2 using h
      exact ⟨w, hw1, hw2⟩
    rcases toInt a ha with ⟨wa, hwa, hea⟩
    rcases toInt b hb with ⟨wb, hwb, heb⟩
    rcases toInt c hc with ⟨wc, hwc, hec⟩
    have h4 := abs_det9_pm_one_le_four
      (hwa 0) (hwa 1) (hwa 2) (hwb 0) (hwb 1) (hwb 2) (hwc 0) (hwc 1) (hwc 2)
    have hcast : detQ a b c =
        (det9 (wa 0) (wa 1) (wa 2) (wb 0) (wb 1) (wb 2) (wc 0) (wc 1) (wc 2) : ℚ) := by
      simp [detQ, det9, hea, heb, hec]
    rw [hcast]
    have h4q : (|det9 (wa 0) (wa 1) (wa 2) (wb 0) (wb 1) (wb 2) (wc 0) (wc 1) (wc 2)| : ℚ) ≤ 4 := by
      exact_mod_cast h4
    simpa [Int.cast_abs] using h4q
  have hapex_any_bound : ∀ {p : Fin 3} {a b c : Fin 3 → ℚ},
      IsApexOn p a → (∀ q, |b q| ≤ 2) → (∀ q, |c q| ≤ 2) →
      (∀ q, q ≠ p → |b q| ≤ 1) → (∀ q, q ≠ p → |c q| ≤ 1) → |detQ a b c| ≤ 4 := by
    intro p a b c ⟨hap, haz⟩ _ _ hb1 hc1
    have habs2 : |a p| = 2 := by rcases hap with h | h <;> simp [h]
    fin_cases p
    · have habs2' : |a 0| = 2 := habs2
      have h1 : a 1 = 0 := haz 1 (by decide)
      have h2 : a 2 = 0 := haz 2 (by decide)
      have hd : detQ a b c = a 0 * (b 1 * c 2 - b 2 * c 1) := by unfold detQ; simp [h1, h2]
      rw [hd, abs_mul, habs2']
      have hb1' := hb1 1 (by decide); have hb2' := hb1 2 (by decide)
      have hc1' := hc1 1 (by decide); have hc2' := hc1 2 (by decide)
      have h12 : |b 1 * c 2| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (b 1), abs_nonneg (c 2)]
      have h21 : |b 2 * c 1| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (b 2), abs_nonneg (c 1)]
      have htri := abs_sub (b 1 * c 2) (b 2 * c 1)
      linarith
    · have habs2' : |a 1| = 2 := habs2
      have h0 : a 0 = 0 := haz 0 (by decide)
      have h2 : a 2 = 0 := haz 2 (by decide)
      have hd : detQ a b c = -(a 1 * (b 0 * c 2 - b 2 * c 0)) := by unfold detQ; simp [h0, h2]
      rw [hd, abs_neg, abs_mul, habs2']
      have hb0' := hb1 0 (by decide); have hb2' := hb1 2 (by decide)
      have hc0' := hc1 0 (by decide); have hc2' := hc1 2 (by decide)
      have h02 : |b 0 * c 2| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (b 0), abs_nonneg (c 2)]
      have h20 : |b 2 * c 0| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (b 2), abs_nonneg (c 0)]
      have htri := abs_sub (b 0 * c 2) (b 2 * c 0)
      linarith
    · have habs2' : |a 2| = 2 := habs2
      have h0 : a 0 = 0 := haz 0 (by decide)
      have h1 : a 1 = 0 := haz 1 (by decide)
      have hd : detQ a b c = a 2 * (b 0 * c 1 - b 1 * c 0) := by unfold detQ; simp [h0, h1]
      rw [hd, abs_mul, habs2']
      have hb0' := hb1 0 (by decide); have hb1' := hb1 1 (by decide)
      have hc0' := hc1 0 (by decide); have hc1' := hc1 1 (by decide)
      have h01 : |b 0 * c 1| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (b 0), abs_nonneg (c 1)]
      have h10 : |b 1 * c 0| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (b 1), abs_nonneg (c 0)]
      have htri := abs_sub (b 0 * c 1) (b 1 * c 0)
      linarith
  have hapex_two_same : ∀ {p : Fin 3} {a b c : Fin 3 → ℚ},
      IsApexOn p a → IsApexOn p b → |detQ a b c| ≤ 4 := by
    intro p a b c ⟨_, haz⟩ ⟨_, hbz⟩
    have h0 : detQ a b c = 0 := by
      fin_cases p
      · have a1 := haz 1 (by decide); have a2 := haz 2 (by decide)
        have b1 := hbz 1 (by decide); have b2 := hbz 2 (by decide)
        unfold detQ; simp [a1, a2, b1, b2]
      · have a0 := haz 0 (by decide); have a2 := haz 2 (by decide)
        have b0 := hbz 0 (by decide); have b2 := hbz 2 (by decide)
        unfold detQ; simp [a0, a2, b0, b2]
      · have a0 := haz 0 (by decide); have a1 := haz 1 (by decide)
        have b0 := hbz 0 (by decide); have b1 := hbz 1 (by decide)
        unfold detQ; simp [a0, a1, b0, b1]
    rw [h0, abs_zero]; norm_num
  have hapex_two_diff_cube : ∀ {p q : Fin 3} {a b c : Fin 3 → ℚ},
      p ≠ q → IsApexOn p a → IsApexOn q b → IsCubeVert c → |detQ a b c| ≤ 4 := by
    intro p q a b c hpq ⟨hap, haz⟩ ⟨hbq, hbz⟩ hc
    have ha2 : |a p| = 2 := by rcases hap with h | h <;> simp [h]
    have hb2 : |b q| = 2 := by rcases hbq with h | h <;> simp [h]
    have hc1 : ∀ r : Fin 3, |c r| = 1 := fun r => by rcases hc r with h | h <;> simp [h]
    fin_cases p <;> fin_cases q <;> try exact absurd rfl hpq
    · have ha2' : |a 0| = 2 := ha2; have hb2' : |b 1| = 2 := hb2
      have a1 := haz 1 (by decide); have a2 := haz 2 (by decide)
      have b0 := hbz 0 (by decide); have b2 := hbz 2 (by decide)
      unfold detQ; simp [a1, a2, b0, b2, abs_mul, ha2', hb2', hc1 2]; norm_num
    · have ha2' : |a 0| = 2 := ha2; have hb2' : |b 2| = 2 := hb2
      have a1 := haz 1 (by decide); have a2 := haz 2 (by decide)
      have b0 := hbz 0 (by decide); have b1 := hbz 1 (by decide)
      unfold detQ; simp [a1, a2, b0, b1, abs_mul, ha2', hb2', hc1 1]; norm_num
    · have ha2' : |a 1| = 2 := ha2; have hb2' : |b 0| = 2 := hb2
      have a0 := haz 0 (by decide); have a2 := haz 2 (by decide)
      have b1 := hbz 1 (by decide); have b2 := hbz 2 (by decide)
      unfold detQ; simp [a0, a2, b1, b2, abs_mul, ha2', hb2', hc1 2]; norm_num
    · have ha2' : |a 1| = 2 := ha2; have hb2' : |b 2| = 2 := hb2
      have a0 := haz 0 (by decide); have a2 := haz 2 (by decide)
      have b0 := hbz 0 (by decide); have b1 := hbz 1 (by decide)
      unfold detQ; simp [a0, a2, b0, b1, abs_mul, ha2', hb2', hc1 0]; norm_num
    · have ha2' : |a 2| = 2 := ha2; have hb2' : |b 0| = 2 := hb2
      have a0 := haz 0 (by decide); have a1 := haz 1 (by decide)
      have b1 := hbz 1 (by decide); have b2 := hbz 2 (by decide)
      unfold detQ; simp [a0, a1, b1, b2, abs_mul, ha2', hb2', hc1 1]; norm_num
    · have ha2' : |a 2| = 2 := ha2; have hb2' : |b 1| = 2 := hb2
      have a0 := haz 0 (by decide); have a1 := haz 1 (by decide)
      have b0 := hbz 0 (by decide); have b2 := hbz 2 (by decide)
      unfold detQ; simp [a0, a1, b0, b2, abs_mul, ha2', hb2', hc1 0]; norm_num
  have hcube_abs : ∀ v : Fin 3 → ℚ, IsCubeVert v → ∀ q, |v q| ≤ 1 := fun v hv q => by
    rcases hv q with h | h <;> simp [h]
  have hcube_abs2 : ∀ v : Fin 3 → ℚ, IsCubeVert v → ∀ q, |v q| ≤ 2 := fun v hv q =>
    le_trans (hcube_abs v hv q) (by norm_num)
  rcases hv0 with hc0 | ⟨p0, ha0⟩ <;>
  rcases hv1 with hc1 | ⟨p1, ha1⟩ <;>
  rcases hv2 with hc2 | ⟨p2, ha2⟩
  · exact hcube_cube_cube v0 v1 v2 hc0 hc1 hc2
  · rw [detQ_cycle, detQ_cycle]
    exact hapex_any_bound ha2 (hcube_abs2 v0 hc0) (hcube_abs2 v1 hc1)
      (fun q _ => hcube_abs v0 hc0 q) (fun q _ => hcube_abs v1 hc1 q)
  · rw [detQ_cycle]
    exact hapex_any_bound ha1 (hcube_abs2 v2 hc2) (hcube_abs2 v0 hc0)
      (fun q _ => hcube_abs v2 hc2 q) (fun q _ => hcube_abs v0 hc0 q)
  · by_cases h12 : p1 = p2
    · subst h12; rw [detQ_cycle]; exact hapex_two_same ha1 ha2
    · rw [detQ_cycle]; exact hapex_two_diff_cube h12 ha1 ha2 hc0
  · exact hapex_any_bound ha0 (hcube_abs2 v1 hc1) (hcube_abs2 v2 hc2)
      (fun q _ => hcube_abs v1 hc1 q) (fun q _ => hcube_abs v2 hc2 q)
  · by_cases h02 : p0 = p2
    · subst h02; rw [detQ_cycle, detQ_cycle]; exact hapex_two_same ha2 ha0
    · rw [detQ_cycle, detQ_cycle]; exact hapex_two_diff_cube (Ne.symm h02) ha2 ha0 hc1
  · by_cases h01 : p0 = p1
    · subst h01; exact hapex_two_same ha0 ha1
    · exact hapex_two_diff_cube h01 ha0 ha1 hc2
  · by_cases h01 : p0 = p1
    · subst h01; exact hapex_two_same ha0 ha1
    · by_cases h02 : p0 = p2
      · subst h02; rw [detQ_cycle, detQ_cycle]; exact hapex_two_same ha2 ha0
      · by_cases h12 : p1 = p2
        · subst h12; rw [detQ_cycle]; exact hapex_two_same ha1 ha2
        · exact absurd ⟨p0, p1, p2, h01, h02, h12, ha0, ha1, ha2⟩ hnot3

/-- **Rhombic dodecahedron unmatched determinant bound (Lemma 4 + Hall case (b))**: if every
row of `V` lies in `RD_n` (`n ≥ 1`) and no permutation selects three entries with `|V[k][σ k]| ≥ n`,
then `|det V| ≤ 4 n³`. -/
theorem rhombic_dodecahedron_no_matching_det_bound {n : ℤ} (hn : 1 ≤ n)
    (V : Matrix (Fin 3) (Fin 3) ℤ) (hRD : InRhombicDodecahedronRows n V)
    (hno : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ k : Fin 3, n ≤ |V k (σ k)|) :
    |V.det| ≤ 4 * n ^ 3 := by
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  let r : Fin 3 → Fin 3 → ℚ := fun k p => (V k p : ℚ) / (n : ℚ)
  have hrd_q : ∀ k p q : Fin 3, p ≠ q → |r k p| + |r k q| ≤ 2 := by
    intro k p q hpq
    dsimp only [r]
    rw [abs_div, abs_div, abs_of_pos hnq, ← add_div, div_le_iff₀ hnq]
    have h1 := hRD k p q hpq
    have h1q : (|V k p| : ℚ) + (|V k q| : ℚ) ≤ 2 * (n : ℚ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h1q
  have hsmall_q : ∀ k p : Fin 3, ¬ (n ≤ |V k p|) → |r k p| ≤ 1 := by
    intro k p hlt
    dsimp only [r]
    rw [abs_div, abs_of_pos hnq, div_le_one hnq]
    have h1 : |V k p| ≤ n := by omega
    have h1q : (|V k p| : ℚ) ≤ (n : ℚ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h1q
  have hdet_q : |detQ (r 0) (r 1) (r 2)| ≤ 4 := by
    have hreduce_all : ∀ {P0 P1 P2 : Fin 3 → Prop},
        (∀ p, 1 < |r 0 p| → P0 p) →
        (∀ p, 1 < |r 1 p| → P1 p) →
        (∀ p, 1 < |r 2 p| → P2 p) →
        (∀ p0 p1 p2 : Fin 3, p0 ≠ p1 → p0 ≠ p2 → p1 ≠ p2 → P0 p0 → P1 p1 → P2 p2 → False) →
        |detQ (r 0) (r 1) (r 2)| ≤ 4 := by
      intro P0 P1 P2 h0 h1 h2 hforbid
      -- Reduce row 0, then row 1, then row 2 to allowed vertices of RD₁.
      have hstep2 : ∀ v0 v1 : Fin 3 → ℚ,
          (IsCubeVert v0 ∨ ∃ p0, P0 p0 ∧ IsApexOn p0 v0) →
          (IsCubeVert v1 ∨ ∃ p1, P1 p1 ∧ IsApexOn p1 v1) →
          |detQ v0 v1 (r 2)| ≤ 4 := by
        intro v0 v1 hv0 hv1
        rw [detQ_cycle, detQ_cycle]
        refine detQ_rd_reduction (hrd_q 2) h2 (fun v2 hc2 => ?_) (fun p2 hp2 v2 ha2 => ?_)
        · rw [detQ_cycle]
          have hv0' : IsRDVert v0 := hv0.imp id fun ⟨p, _, ha⟩ => ⟨p, ha⟩
          have hv1' : IsRDVert v1 := hv1.imp id fun ⟨p, _, ha⟩ => ⟨p, ha⟩
          exact detQ_rd_verts_le_four hv0' hv1' (Or.inl hc2) fun ⟨_, _, p, _, _, _, _, _, ha⟩ => by
            have := hc2 p; rcases this with h | h <;> rcases ha.1 with h' | h' <;> linarith
        · rw [detQ_cycle]
          have hv0' : IsRDVert v0 := hv0.imp id fun ⟨p, _, ha⟩ => ⟨p, ha⟩
          have hv1' : IsRDVert v1 := hv1.imp id fun ⟨p, _, ha⟩ => ⟨p, ha⟩
          refine detQ_rd_verts_le_four hv0' hv1' (Or.inr ⟨p2, ha2⟩) ?_
          rintro ⟨q0, q1, q2, hq01, hq02, hq12, hqa0, hqa1, hqa2⟩
          have hq2_eq : q2 = p2 := by
            by_contra hne
            have := ha2.2 q2 hne
            rcases hqa2.1 with h | h <;> linarith
          rcases hv0 with hc0 | ⟨p0, hp0, ha0⟩
          · rcases hc0 q0 with h | h <;> rcases hqa0.1 with h' | h' <;> linarith
          · have hq0_eq : q0 = p0 := by
              by_contra hne; have := ha0.2 q0 hne; rcases hqa0.1 with h | h <;> linarith
            rcases hv1 with hc1 | ⟨p1, hp1, ha1⟩
            · rcases hc1 q1 with h | h <;> rcases hqa1.1 with h' | h' <;> linarith
            · have hq1_eq : q1 = p1 := by
                by_contra hne; have := ha1.2 q1 hne; rcases hqa1.1 with h | h <;> linarith
              exact hforbid q0 q1 q2 hq01 hq02 hq12 (hq0_eq ▸ hp0) (hq1_eq ▸ hp1) (hq2_eq ▸ hp2)
      have hstep1 : ∀ v0 : Fin 3 → ℚ,
          (IsCubeVert v0 ∨ ∃ p0, P0 p0 ∧ IsApexOn p0 v0) →
          |detQ v0 (r 1) (r 2)| ≤ 4 := by
        intro v0 hv0
        rw [detQ_cycle]
        refine detQ_rd_reduction (hrd_q 1) h1 (fun v1 hc1 => ?_) (fun p1 hp1 v1 ha1 => ?_)
        · rw [detQ_cycle, detQ_cycle]; exact hstep2 v0 v1 hv0 (Or.inl hc1)
        · rw [detQ_cycle, detQ_cycle]; exact hstep2 v0 v1 hv0 (Or.inr ⟨p1, hp1, ha1⟩)
      exact detQ_rd_reduction (hrd_q 0) h0
        (fun v0 hc0 => hstep1 v0 (Or.inl hc0))
        (fun p0 hp0 v0 ha0 => hstep1 v0 (Or.inr ⟨p0, hp0, ha0⟩))
    rcases hall_3x3 (fun k p => n ≤ |V k p|) hno with
      ⟨k₀, hk₀⟩ | ⟨k₁, k₂, p₀, hk₁₂, hpair⟩ | ⟨p₀, hp₀⟩
    · -- Case (i): row k₀ has no big entry
      fin_cases k₀
      · refine hreduce_all (P0 := fun _ => False) (P1 := fun _ => True) (P2 := fun _ => True)
          (fun p hp => absurd (hsmall_q 0 p (hk₀ p)) (not_le_of_gt hp))
          (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ _ h _ _ => h)
      · refine hreduce_all (P0 := fun _ => True) (P1 := fun _ => False) (P2 := fun _ => True)
          (fun _ _ => trivial)
          (fun p hp => absurd (hsmall_q 1 p (hk₀ p)) (not_le_of_gt hp))
          (fun _ _ => trivial) (fun _ _ _ _ _ _ _ h _ => h)
      · refine hreduce_all (P0 := fun _ => True) (P1 := fun _ => True) (P2 := fun _ => False)
          (fun _ _ => trivial) (fun _ _ => trivial)
          (fun p hp => absurd (hsmall_q 2 p (hk₀ p)) (not_le_of_gt hp))
          (fun _ _ _ _ _ _ _ _ h => h)
    · -- Case (ii): two distinct rows k₁, k₂ have big entries only in column p₀
      have hsub : ∀ k : Fin 3, (k = k₁ ∨ k = k₂) → ∀ p : Fin 3, 1 < |r k p| → p = p₀ := by
        intro k hk p hp
        by_contra hne
        have hlt : ¬ (n ≤ |V k p|) := by
          rcases hk with rfl | rfl
          · exact (hpair p hne).1
          · exact (hpair p hne).2
        exact absurd (hsmall_q k p hlt) (not_le_of_gt hp)
      fin_cases k₁ <;> fin_cases k₂ <;> try exact absurd rfl hk₁₂
      · exact hreduce_all (P0 := fun p => p = p₀) (P1 := fun p => p = p₀) (P2 := fun _ => True)
          (hsub 0 (Or.inl rfl)) (hsub 1 (Or.inr rfl)) (fun _ _ => trivial)
          (fun p0 p1 _ h01 _ _ hp0 hp1 _ => h01 (hp0.trans hp1.symm))
      · exact hreduce_all (P0 := fun p => p = p₀) (P1 := fun _ => True) (P2 := fun p => p = p₀)
          (hsub 0 (Or.inl rfl)) (fun _ _ => trivial) (hsub 2 (Or.inr rfl))
          (fun p0 _ p2 _ h02 _ hp0 _ hp2 => h02 (hp0.trans hp2.symm))
      · exact hreduce_all (P0 := fun p => p = p₀) (P1 := fun p => p = p₀) (P2 := fun _ => True)
          (hsub 0 (Or.inr rfl)) (hsub 1 (Or.inl rfl)) (fun _ _ => trivial)
          (fun p0 p1 _ h01 _ _ hp0 hp1 _ => h01 (hp0.trans hp1.symm))
      · exact hreduce_all (P0 := fun _ => True) (P1 := fun p => p = p₀) (P2 := fun p => p = p₀)
          (fun _ _ => trivial) (hsub 1 (Or.inl rfl)) (hsub 2 (Or.inr rfl))
          (fun _ p1 p2 _ _ h12 _ hp1 hp2 => h12 (hp1.trans hp2.symm))
      · exact hreduce_all (P0 := fun p => p = p₀) (P1 := fun _ => True) (P2 := fun p => p = p₀)
          (hsub 0 (Or.inr rfl)) (fun _ _ => trivial) (hsub 2 (Or.inl rfl))
          (fun p0 _ p2 _ h02 _ hp0 _ hp2 => h02 (hp0.trans hp2.symm))
      · exact hreduce_all (P0 := fun _ => True) (P1 := fun p => p = p₀) (P2 := fun p => p = p₀)
          (fun _ _ => trivial) (hsub 1 (Or.inr rfl)) (hsub 2 (Or.inl rfl))
          (fun _ p1 p2 _ _ h12 _ hp1 hp2 => h12 (hp1.trans hp2.symm))
    · -- Case (iii): column p₀ has no big entry
      have hsub : ∀ k p : Fin 3, 1 < |r k p| → p ≠ p₀ := by
        intro k p hp heq
        subst heq
        exact absurd (hsmall_q k p (hp₀ k)) (not_le_of_gt hp)
      refine hreduce_all (P0 := fun p => p ≠ p₀) (P1 := fun p => p ≠ p₀) (P2 := fun p => p ≠ p₀)
        (hsub 0) (hsub 1) (hsub 2) ?_
      intro p0 p1 p2 h01 h02 h12 hp0 hp1 hp2
      have hfin3 : ∀ a b c d : Fin 3,
          b ≠ c → b ≠ d → c ≠ d → b ≠ a → c ≠ a → d ≠ a → False := by decide
      exact hfin3 p₀ p0 p1 p2 h01 h02 h12 hp0 hp1 hp2
  -- Scale back from ℚ to ℤ: det(V) = n^3 * detQ (r 0) (r 1) (r 2).
  have hscale : (V.det : ℚ) = (n : ℚ) ^ 3 * detQ (r 0) (r 1) (r 2) := by
    have hne : (n : ℚ) ≠ 0 := ne_of_gt hnq
    simp only [Matrix.det_fin_three, detQ, r]
    push_cast
    field_simp [hne]
    ring
  have habs_q : (|V.det| : ℚ) ≤ (4 * n ^ 3 : ℚ) := by
    have h1 : |(V.det : ℚ)| = (n : ℚ) ^ 3 * |detQ (r 0) (r 1) (r 2)| := by
      rw [hscale, abs_mul, abs_of_pos (pow_pos hnq 3)]
    have h2 : (n : ℚ) ^ 3 * |detQ (r 0) (r 1) (r 2)| ≤ 4 * (n : ℚ) ^ 3 := by
      nlinarith [pow_pos hnq 3]
    have h3 : (|V.det| : ℚ) = |(V.det : ℚ)| := by simp
    linarith
  exact_mod_cast habs_q

/-! ## Main Theorem, Part 2: Lower Displacement Regime (`s ≤ 3n`) -/

/-- **Main Theorem, Part 2 (Lower displacement regime `s ≤ 3n`)**: if `s(P) ≤ 3n` and
`(a, b, c)` is the balanced split of `s(P)`, then `6 Vol(P) ≤ n³ + (n - a)(n - b)(n - c)`. -/
theorem lower_regime_bound {n : ℤ} (hn : 1 ≤ n)
    (P : Fin 4 → Fin 3 → ℤ) (hP : InCubeGrid n P)
    {a b c : ℤ} (hsplit : IsBalancedSplit (displacement n P) a b c)
    (hs : displacement n P ≤ 3 * n) :
    sixVolume P ≤ n ^ 3 + (n - a) * (n - b) * (n - c) := by
  rcases hadamard_reduction hn P hP with ⟨hdet, hs_eq, hRD⟩
  let V := hadamardMatrix P
  by_cases hmatch : ∃ σ : Equiv.Perm (Fin 3), ∀ k : Fin 3, n ≤ |V k (σ k)|
  · -- Case (a): three big entries in different rows and columns -> permute to diagonal
    rcases hmatch with ⟨σ, hσ⟩
    let W : Matrix (Fin 3) (Fin 3) ℤ := fun k p => V k (σ p)
    have hdetW : |W.det| = |V.det| := by
      have hsub : W = V.submatrix id σ := rfl
      rw [hsub, Matrix.det_permute', abs_mul]
      have hsgn : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      simp [hsgn]
    let e : Fin 3 → ℤ := fun k => 2 * n - |W k k|
    have hW_rd : InRhombicDodecahedronRows n W := fun k p q hpq =>
      hRD k (σ p) (σ q) (fun h => hpq (σ.injective h))
    have he_hi : ∀ k : Fin 3, e k ≤ n := fun k => by
      dsimp only [e, W]; have := hσ k; omega
    have hoff : ∀ k p : Fin 3, k ≠ p → |W k p| ≤ e k := fun k p hkp => by
      dsimp only [e]; have := hW_rd k k p hkp; omega
    have he_lo : ∀ k : Fin 3, 0 ≤ e k := fun k => by
      have hne : ∃ p : Fin 3, k ≠ p := by
        fin_cases k <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
      rcases hne with ⟨p, hkp⟩
      exact le_trans (abs_nonneg (W k p)) (hoff k p hkp)
    have hdiag : ∀ k : Fin 3, |W k k| = 2 * n - e k := fun k => by dsimp only [e]; omega
    have hdom := dominant_diagonal_det_bound W e he_lo he_hi hdiag hoff
    -- Because |V k (σ k)| ≥ n ≥ e k ≥ |V k p| for p ≠ σ k, σ achieves assignWeight V.
    have hrow_max : ∀ k p : Fin 3, |V k p| ≤ |V k (σ k)| := by
      intro k p
      by_cases hp : p = σ k
      · subst hp; exact le_rfl
      · have h1 : |V k p| ≤ e k := by
          have := hoff k (σ.symm p) (fun heq => hp (by simp [heq]))
          simpa [W] using this
        have h2 : e k ≤ n := he_hi k
        have h3 : n ≤ |V k (σ k)| := hσ k
        linarith
    have hw_eq : assignWeight V = ∑ k : Fin 3, |V k (σ k)| := by
      apply le_antisymm
      · unfold assignWeight
        refine Finset.sup'_le Finset.univ_nonempty _ fun τ _ => ?_
        unfold permWeight
        exact Finset.sum_le_sum fun k _ => hrow_max k (τ k)
      · exact Finset.le_sup' (permWeight V) (Finset.mem_univ σ)
    have he_sum : e 0 + e 1 + e 2 = displacement n P := by
      have h1 : e 0 + e 1 + e 2 = 6 * n - (|V 0 (σ 0)| + |V 1 (σ 1)| + |V 2 (σ 2)|) := by
        dsimp only [e, W]; ring
      have h2 : assignWeight V = |V 0 (σ 0)| + |V 1 (σ 1)| + |V 2 (σ 2)| := by
        simpa [Fin.sum_univ_three] using hw_eq
      linarith
    have hsmooth := smoothing_complement_bound (he_hi 0) (he_hi 1) (he_hi 2) he_sum hs hsplit
    linarith
  · -- Case (b): no matching of three big entries -> |det V| ≤ 4 n³
    have hbd := rhombic_dodecahedron_no_matching_det_bound hn V hRD hmatch
    rcases hsplit with ⟨ha0, hsum, hab, hbc, hca⟩
    have hc_le : c ≤ n := by omega
    have hprod_nn : 0 ≤ (n - a) * (n - b) * (n - c) := by
      have h1 : 0 ≤ n - a := by omega
      have h2 : 0 ≤ n - b := by omega
      have h3 : 0 ≤ n - c := by omega
      positivity
    linarith

end LatticeTetrahedraDisplacement
