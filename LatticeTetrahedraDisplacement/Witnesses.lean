/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LatticeTetrahedraDisplacement.Defs
public import LatticeTetrahedraDisplacement.Hadamard

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness Witnesses for Both Regimes (`Witnesses.lean`)

Constructs explicit 4-point grid configurations with distinct vertices attaining exact
displacement `s` and exact maximum `6 * Vol(P)` for every `n ≥ 1` and every `s ∈ [0, 6n - 3]`:
- `lower_regime_attained` (Part 4a): `0 ≤ s ≤ 3n`;
- `upper_regime_attained` (Part 4b): `3n ≤ s ≤ 6n - 3`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace LatticeTetrahedraDisplacement

/-- Explicit lower-regime witness:
`P₀ = (0,0,0), P₁ = (n, n-a, 0), P₂ = (0, n, n-b), P₃ = (n-c, 0, n)`. -/
def lowerWitness (n a b c : ℤ) : Fin 4 → Fin 3 → ℤ :=
  fun i k =>
    match i.1, k.1 with
    | 0, _ => 0
    | 1, 0 => n
    | 1, 1 => n - a
    | 1, _ => 0
    | 2, 0 => 0
    | 2, 1 => n
    | 2, _ => n - b
    | _, 0 => n - c
    | _, 1 => 0
    | _, _ => n

/-- Explicit upper-regime witness:
`P₀ = (0,0,0), P₁ = (n-a, 0, 0), P₂ = (0, n-b, 0), P₃ = (0, 0, n-c)`. -/
def upperWitness (n a b c : ℤ) : Fin 4 → Fin 3 → ℤ :=
  fun i k =>
    match i.1, k.1 with
    | 1, 0 => n - a
    | 2, 1 => n - b
    | 3, 2 => n - c
    | _, _ => 0

private def cyclePerm : Equiv.Perm (Fin 3) where
  toFun k := match k.1 with | 0 => 1 | 1 => 2 | _ => 0
  invFun k := match k.1 with | 0 => 2 | 1 => 0 | _ => 1
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- **Main Theorem, Part 4a (Lower-regime sharpness)**: for every `n ≥ 1` and `0 ≤ s ≤ 3n`,
there exist four distinct grid points `P ∈ {0, ..., n}³` with `s(P) = s` and
`6 Vol(P) = n³ + (n - a)(n - b)(n - c)`. -/
theorem lower_regime_attained {n s a b c : ℤ} (hn : 1 ≤ n)
    (_hs_lo : 0 ≤ s) (hs_hi : s ≤ 3 * n) (hsplit : IsBalancedSplit s a b c) :
    ∃ P : Fin 4 → Fin 3 → ℤ,
      InCubeGrid n P ∧
      Function.Injective P ∧
      displacement n P = s ∧
      sixVolume P = n ^ 3 + (n - a) * (n - b) * (n - c) := by
  rcases hsplit with ⟨ha0, hsum, hab, hbc, hca⟩
  have hb0 : 0 ≤ b := by omega
  have hc0 : 0 ≤ c := by omega
  have hc_le : c ≤ n := by omega
  have hb_le : b ≤ n := by omega
  have ha_le : a ≤ n := by omega
  let P := lowerWitness n a b c
  have hgrid : InCubeGrid n P := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp [P, lowerWitness] <;> omega
  have hinj : Function.Injective P := by
    intro i j hij
    have h0 := congrFun hij 0
    have h1 := congrFun hij 1
    have h2 := congrFun hij 2
    fin_cases i <;> fin_cases j <;> simp [P, lowerWitness] at h0 h1 h2 ⊢ <;> omega
  have hvol : sixVolume P = n ^ 3 + (n - a) * (n - b) * (n - c) := by
    unfold sixVolume
    have hdet : (augMatrix P).det = n ^ 3 + (n - a) * (n - b) * (n - c) := by
      rw [Matrix.det_succ_column_zero]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
      simp [augMatrix, P, lowerWitness, Fin.succAbove]
      ring
    rw [hdet, abs_of_nonneg]
    have h1 : 0 ≤ n := by omega
    have h2 : 0 ≤ n - a := by omega
    have h3 : 0 ≤ n - b := by omega
    have h4 : 0 ≤ n - c := by omega
    positivity
  have hdisp : displacement n P = s := by
    rw [displacement_eq_six_mul_sub_assignWeight P hgrid]
    let V := hadamardMatrix P
    have hV00 : |V 0 0| = c := by
      have : V 0 0 = c := by simp [V, hadamardMatrix, P, lowerWitness, hadamardSign, Fin.sum_univ_four]
      rw [this, abs_of_nonneg hc0]
    have hV01 : |V 0 1| = 2 * n - c := by
      have : V 0 1 = -(2 * n - c) := by simp [V, hadamardMatrix, P, lowerWitness, hadamardSign, Fin.sum_univ_four]; ring
      rw [this, abs_neg, abs_of_nonneg (by omega)]
    have hV02 : |V 0 2| = c := by
      have : V 0 2 = -c := by simp [V, hadamardMatrix, P, lowerWitness, hadamardSign, Fin.sum_univ_four]; ring
      rw [this, abs_neg, abs_of_nonneg hc0]
    have hV10 : |V 1 0| = a := by
      have : V 1 0 = -a := by simp [V, hadamardMatrix, P, lowerWitness, hadamardSign, Fin.sum_univ_four]; ring
      rw [this, abs_neg, abs_of_nonneg ha0]
    have hV11 : |V 1 1| = a := by
      have : V 1 1 = a := by simp [V, hadamardMatrix, P, lowerWitness, hadamardSign, Fin.sum_univ_four]
      rw [this, abs_of_nonneg ha0]
    have hV12 : |V 1 2| = 2 * n - a := by
      have : V 1 2 = -(2 * n - a) := by simp [V, hadamardMatrix, P, lowerWitness, hadamardSign, Fin.sum_univ_four]; ring
      rw [this, abs_neg, abs_of_nonneg (by omega)]
    have hV20 : |V 2 0| = 2 * n - b := by
      have : V 2 0 = -(2 * n - b) := by simp [V, hadamardMatrix, P, lowerWitness, hadamardSign, Fin.sum_univ_four]; ring
      rw [this, abs_neg, abs_of_nonneg (by omega)]
    have hV21 : |V 2 1| = b := by
      have : V 2 1 = -b := by simp [V, hadamardMatrix, P, lowerWitness, hadamardSign, Fin.sum_univ_four]; ring
      rw [this, abs_neg, abs_of_nonneg hb0]
    have hV22 : |V 2 2| = b := by
      have : V 2 2 = b := by simp [V, hadamardMatrix, P, lowerWitness, hadamardSign, Fin.sum_univ_four]
      rw [this, abs_of_nonneg hb0]
    have hrow_max : ∀ k p : Fin 3, |V k p| ≤ |V k (cyclePerm k)| := by
      intro k p
      fin_cases k <;> fin_cases p
      · change |V 0 0| ≤ |V 0 1|; rw [hV00, hV01]; omega
      · change |V 0 1| ≤ |V 0 1|; exact le_rfl
      · change |V 0 2| ≤ |V 0 1|; rw [hV02, hV01]; omega
      · change |V 1 0| ≤ |V 1 2|; rw [hV10, hV12]; omega
      · change |V 1 1| ≤ |V 1 2|; rw [hV11, hV12]; omega
      · change |V 1 2| ≤ |V 1 2|; exact le_rfl
      · change |V 2 0| ≤ |V 2 0|; exact le_rfl
      · change |V 2 1| ≤ |V 2 0|; rw [hV21, hV20]; omega
      · change |V 2 2| ≤ |V 2 0|; rw [hV22, hV20]; omega
    have hcyc_eq : permWeight V cyclePerm = 6 * n - s := by
      unfold permWeight
      simp only [Fin.sum_univ_three]
      change |V 0 1| + |V 1 2| + |V 2 0| = 6 * n - s
      rw [hV01, hV12, hV20]
      omega
    have hw_eq : assignWeight V = 6 * n - s := by
      apply le_antisymm
      · unfold assignWeight
        refine Finset.sup'_le Finset.univ_nonempty _ fun τ _ => ?_
        have hle : permWeight V τ ≤ permWeight V cyclePerm :=
          Finset.sum_le_sum fun k _ => hrow_max k (τ k)
        linarith
      · have hsup : permWeight V cyclePerm ≤ assignWeight V :=
          Finset.le_sup' (permWeight V) (Finset.mem_univ cyclePerm)
        linarith
    change 6 * n - assignWeight V = s
    omega
  exact ⟨P, hgrid, hinj, hdisp, hvol⟩

/-- **Main Theorem, Part 4b (Upper-regime sharpness)**: for every `n ≥ 1` and `3n ≤ s ≤ 6n - 3`,
there exist four distinct grid points `P ∈ {0, ..., n}³` with `s(P) = s` and
`6 Vol(P) = (n - a)(n - b)(n - c)`. -/
theorem upper_regime_attained {n s a b c : ℤ} (hn : 1 ≤ n)
    (_hs_lo : 3 * n ≤ s) (hs_hi : s ≤ 6 * n - 3) (hsplit : IsBalancedSplit (s - 3 * n) a b c) :
    ∃ P : Fin 4 → Fin 3 → ℤ,
      InCubeGrid n P ∧
      Function.Injective P ∧
      displacement n P = s ∧
      sixVolume P = (n - a) * (n - b) * (n - c) := by
  rcases hsplit with ⟨ha0, hsum, hab, hbc, hca⟩
  have hb0 : 0 ≤ b := by omega
  have hc0 : 0 ≤ c := by omega
  have hc_le : c ≤ n - 1 := by omega
  have hb_le : b ≤ n - 1 := by omega
  have ha_le : a ≤ n - 1 := by omega
  let P := upperWitness n a b c
  have hgrid : InCubeGrid n P := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp [P, upperWitness] <;> omega
  have hinj : Function.Injective P := by
    intro i j hij
    have h0 := congrFun hij 0
    have h1 := congrFun hij 1
    have h2 := congrFun hij 2
    fin_cases i <;> fin_cases j <;> simp [P, upperWitness] at h0 h1 h2 ⊢ <;> omega
  have hvol : sixVolume P = (n - a) * (n - b) * (n - c) := by
    unfold sixVolume
    have hdet : (augMatrix P).det = (n - a) * (n - b) * (n - c) := by
      rw [Matrix.det_succ_column_zero]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
      simp [augMatrix, P, upperWitness, Fin.succAbove]
    rw [hdet, abs_of_nonneg]
    have h1 : 0 ≤ n - a := by omega
    have h2 : 0 ≤ n - b := by omega
    have h3 : 0 ≤ n - c := by omega
    positivity
  have hdisp : displacement n P = s := by
    rw [displacement_eq_six_mul_sub_assignWeight P hgrid]
    let V := hadamardMatrix P
    have habs_pm : ∀ x y : ℤ, (x = y ∨ x = -y) → 0 ≤ y → |x| = y := by
      rintro x y (rfl | rfl) hy
      · exact abs_of_nonneg hy
      · rw [abs_neg, abs_of_nonneg hy]
    have hrow0 : ∀ p : Fin 3, |V 0 p| = n - a := by
      intro p
      apply habs_pm _ _ _ (by omega)
      fin_cases p
      · left; simp [V, hadamardMatrix, P, upperWitness, hadamardSign, Fin.sum_univ_four]
      · right; simp [V, hadamardMatrix, P, upperWitness, hadamardSign, Fin.sum_univ_four]
      · right; simp [V, hadamardMatrix, P, upperWitness, hadamardSign, Fin.sum_univ_four]
    have hrow1 : ∀ p : Fin 3, |V 1 p| = n - b := by
      intro p
      apply habs_pm _ _ _ (by omega)
      fin_cases p
      · right; simp [V, hadamardMatrix, P, upperWitness, hadamardSign, Fin.sum_univ_four]
      · left; simp [V, hadamardMatrix, P, upperWitness, hadamardSign, Fin.sum_univ_four]
      · right; simp [V, hadamardMatrix, P, upperWitness, hadamardSign, Fin.sum_univ_four]
    have hrow2 : ∀ p : Fin 3, |V 2 p| = n - c := by
      intro p
      apply habs_pm _ _ _ (by omega)
      fin_cases p
      · right; simp [V, hadamardMatrix, P, upperWitness, hadamardSign, Fin.sum_univ_four]
      · right; simp [V, hadamardMatrix, P, upperWitness, hadamardSign, Fin.sum_univ_four]
      · left; simp [V, hadamardMatrix, P, upperWitness, hadamardSign, Fin.sum_univ_four]
    have hpw : ∀ σ : Equiv.Perm (Fin 3), permWeight V σ = 6 * n - s := by
      intro σ
      unfold permWeight
      simp only [Fin.sum_univ_three, hrow0, hrow1, hrow2]
      omega
    have hw_eq : assignWeight V = 6 * n - s := by
      apply le_antisymm
      · exact Finset.sup'_le Finset.univ_nonempty _ fun σ _ => le_of_eq (hpw σ)
      · have hsup : permWeight V 1 ≤ assignWeight V :=
          Finset.le_sup' (permWeight V) (Finset.mem_univ (1 : Equiv.Perm (Fin 3)))
        have h1 := hpw 1
        linarith
    change 6 * n - assignWeight V = s
    omega
  exact ⟨P, hgrid, hinj, hdisp, hvol⟩

end LatticeTetrahedraDisplacement
