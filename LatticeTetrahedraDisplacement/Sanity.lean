/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LatticeTetrahedraDisplacement

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# `LatticeTetrahedraDisplacement.Sanity`

Kernel-checked sanity suite for `Challenge.lean`:
1. Affirmative (`_pos`) and negative (`_neg`) named theorem tests covering all 12 public
   definitions exposed in `Challenge.lean` (24 definition tests).
2. Exact kernel-bound hypothesis-satisfiability witnesses (`nonvac_*`) for all 13 compared
   theorems in `Challenge.lean` (37 theorems total).

Generated and checked by AI systems.
-/

@[expose] public section

namespace LatticeTetrahedraDisplacement.Sanity

/-! ## Part 1: Affirmative and Negative Tests for All 12 Challenge Definitions -/

/-- Unit coordinate simplex `{(0,0,0), (1,0,0), (0,1,0), (0,0,1)}` used in sanity tests. -/
def unitSimplex : Fin 4 → Fin 3 → ℤ :=
  upperWitness 1 0 0 0

/-- Configuration with a coordinate outside `{0, 1}³` used in negative grid tests. -/
def outOfGrid : Fin 4 → Fin 3 → ℤ :=
  fun i k => if i = 0 ∧ k = 0 then 2 else 0

theorem inCubeGrid_pos : InCubeGrid 1 unitSimplex := by
  intro i k; fin_cases i <;> fin_cases k <;> simp [unitSimplex, upperWitness]

theorem inCubeGrid_neg : ¬ InCubeGrid 1 outOfGrid := by
  intro h
  have := (h 0 0).2
  simp [outOfGrid] at this

theorem regularTet_pos : regularTet 2 false 1 0 = 2 ∧ regularTet 2 true 0 2 = 2 := by
  decide

theorem regularTet_neg : regularTet 2 false 0 0 ≠ 2 := by
  decide

theorem transportCost_pos : transportCost 1 (regularTet 1 false) false 1 = 0 := by
  unfold transportCost
  simp [regularTet]

theorem transportCost_neg : transportCost 1 (regularTet 1 false) true 1 ≠ 0 := by
  unfold transportCost
  simp [Fin.sum_univ_four, Fin.sum_univ_three, regularTet]

theorem displacement_pos : displacement 1 (regularTet 1 false) = 0 := by
  apply le_antisymm
  · have hle : displacement 1 (regularTet 1 false) ≤ transportCost 1 (regularTet 1 false) false 1 :=
      Finset.inf'_le _ (Finset.mem_univ (false, (1 : Equiv.Perm (Fin 4))))
    linarith [transportCost_pos]
  · unfold displacement
    refine Finset.le_inf' Finset.univ_nonempty _ fun ⟨e, f⟩ _ => ?_
    unfold transportCost
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _

theorem displacement_neg : displacement 1 unitSimplex ≠ 0 := by
  have hgrid : InCubeGrid 1 unitSimplex := inCubeGrid_pos
  have hdisp : displacement 1 unitSimplex = 3 := by
    rw [displacement_eq_six_mul_sub_assignWeight unitSimplex hgrid]
    have hpw : ∀ σ : Equiv.Perm (Fin 3), permWeight (hadamardMatrix unitSimplex) σ = 3 := by
      intro σ; unfold permWeight; simp only [Fin.sum_univ_three]
      have r0 : ∀ p : Fin 3, |hadamardMatrix unitSimplex 0 p| = 1 := by
        intro p; fin_cases p <;>
          simp [hadamardMatrix, unitSimplex, upperWitness, hadamardSign, Fin.sum_univ_four]
      have r1 : ∀ p : Fin 3, |hadamardMatrix unitSimplex 1 p| = 1 := by
        intro p; fin_cases p <;>
          simp [hadamardMatrix, unitSimplex, upperWitness, hadamardSign, Fin.sum_univ_four]
      have r2 : ∀ p : Fin 3, |hadamardMatrix unitSimplex 2 p| = 1 := by
        intro p; fin_cases p <;>
          simp [hadamardMatrix, unitSimplex, upperWitness, hadamardSign, Fin.sum_univ_four]
      rw [r0, r1, r2]; norm_num
    have hw : assignWeight (hadamardMatrix unitSimplex) = 3 := by
      apply le_antisymm
      · exact Finset.sup'_le Finset.univ_nonempty _ fun σ _ => le_of_eq (hpw σ)
      · have hsup : permWeight (hadamardMatrix unitSimplex) 1 ≤ assignWeight (hadamardMatrix unitSimplex) :=
          Finset.le_sup' (permWeight (hadamardMatrix unitSimplex)) (Finset.mem_univ (1 : Equiv.Perm (Fin 3)))
        have h1 := hpw 1
        linarith
    omega
  omega

theorem augMatrix_pos : augMatrix unitSimplex 0 0 = 1 ∧ augMatrix unitSimplex 1 1 = 1 := by
  decide

theorem augMatrix_neg : augMatrix unitSimplex 0 1 ≠ 1 := by
  decide

theorem sixVolume_pos : sixVolume unitSimplex = 1 := by
  unfold sixVolume
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [augMatrix, unitSimplex, upperWitness, Fin.succAbove]

theorem sixVolume_neg : sixVolume (fun _ _ => 0) ≠ 1 := by
  unfold sixVolume
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [augMatrix]

theorem isBalancedSplit_pos : IsBalancedSplit 5 1 2 2 := by
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem isBalancedSplit_neg : ¬ IsBalancedSplit 5 1 1 3 := by
  intro h; rcases h with ⟨_, _, _, _, hca⟩; omega

theorem hadamardSign_pos : hadamardSign 0 0 = 1 ∧ hadamardSign 0 2 = -1 := by
  decide

theorem hadamardSign_neg : hadamardSign 1 1 ≠ 1 := by
  decide

theorem hadamardMatrix_pos : hadamardMatrix unitSimplex 0 0 = 1 := by
  simp [hadamardMatrix, unitSimplex, upperWitness, hadamardSign, Fin.sum_univ_four]

theorem hadamardMatrix_neg : hadamardMatrix unitSimplex 0 1 ≠ 1 := by
  simp [hadamardMatrix, unitSimplex, upperWitness, hadamardSign, Fin.sum_univ_four]

theorem permWeight_pos : permWeight (1 : Matrix (Fin 3) (Fin 3) ℤ) 1 = 3 := by
  unfold permWeight
  simp [Matrix.one_apply]

theorem permWeight_neg : permWeight (0 : Matrix (Fin 3) (Fin 3) ℤ) 1 ≠ 3 := by
  unfold permWeight
  simp

theorem assignWeight_pos : assignWeight (1 : Matrix (Fin 3) (Fin 3) ℤ) = 3 := by
  apply le_antisymm
  · unfold assignWeight
    refine Finset.sup'_le Finset.univ_nonempty _ fun σ _ => ?_
    unfold permWeight
    have hentry : ∀ k p : Fin 3, |(1 : Matrix (Fin 3) (Fin 3) ℤ) k p| ≤ 1 := by
      intro k p; fin_cases k <;> fin_cases p <;> simp
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun k _ => hentry k (σ k)
    simpa [Fin.sum_univ_three] using hsum
  · have hle : permWeight (1 : Matrix (Fin 3) (Fin 3) ℤ) 1 ≤ assignWeight 1 :=
      Finset.le_sup' (permWeight (1 : Matrix (Fin 3) (Fin 3) ℤ)) (Finset.mem_univ (1 : Equiv.Perm (Fin 3)))
    linarith [permWeight_pos]

theorem assignWeight_neg : assignWeight (0 : Matrix (Fin 3) (Fin 3) ℤ) ≠ 3 := by
  have h0 : assignWeight (0 : Matrix (Fin 3) (Fin 3) ℤ) = 0 := by
    apply le_antisymm
    · exact Finset.sup'_le Finset.univ_nonempty _ fun σ _ => by simp [permWeight]
    · have hle : permWeight (0 : Matrix (Fin 3) (Fin 3) ℤ) 1 ≤ assignWeight 0 :=
        Finset.le_sup' (permWeight (0 : Matrix (Fin 3) (Fin 3) ℤ)) (Finset.mem_univ (1 : Equiv.Perm (Fin 3)))
      have h0' : permWeight (0 : Matrix (Fin 3) (Fin 3) ℤ) 1 = 0 := by simp [permWeight]
      linarith
  omega

theorem inRhombicDodecahedronRows_pos :
    InRhombicDodecahedronRows 1 (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  intro k p q hpq
  fin_cases k <;> fin_cases p <;> fin_cases q <;> simp_all

theorem inRhombicDodecahedronRows_neg :
    ¬ InRhombicDodecahedronRows 1 (Matrix.of ![![2, 2, 0], ![0, 0, 0], ![0, 0, 0]]) := by
  intro h
  have := h 0 0 1 (by decide)
  norm_num at this

/-! ## Part 2: Hypothesis-Satisfiability Witnesses for All 13 Compared Theorems -/

theorem nonvac_balancedSplit_exists_unique :
    ∃ (m : ℤ) (_ : 0 ≤ m), True :=
  ⟨5, by omega, trivial⟩

theorem nonvac_hadamard_reduction :
    ∃ (n : ℤ) (_ : 1 ≤ n) (P : Fin 4 → Fin 3 → ℤ) (_ : InCubeGrid n P), True :=
  ⟨1, le_rfl, unitSimplex, inCubeGrid_pos, trivial⟩

theorem nonvac_smoothing_product_bound :
    ∃ (f₀ f₁ f₂ w p q r : ℤ)
      (_ : 0 ≤ f₀) (_ : 0 ≤ f₁) (_ : 0 ≤ f₂)
      (_ : f₀ + f₁ + f₂ = w) (_ : IsBalancedSplit w p q r), True :=
  ⟨1, 1, 3, 5, 1, 2, 2, by omega, by omega, by omega, by omega, isBalancedSplit_pos, trivial⟩

theorem nonvac_dominant_diagonal_det_bound :
    ∃ (n : ℤ) (V : Matrix (Fin 3) (Fin 3) ℤ) (e : Fin 3 → ℤ)
      (_ : ∀ k : Fin 3, 0 ≤ e k)
      (_ : ∀ k : Fin 3, e k ≤ n)
      (_ : ∀ k : Fin 3, |V k k| = 2 * n - e k)
      (_ : ∀ k p : Fin 3, k ≠ p → |V k p| ≤ e k), True := by
  refine ⟨1, Matrix.of ![![2, 0, 0], ![0, 2, 0], ![0, 0, 2]], fun _ => 0,
    fun _ => le_rfl, fun _ => by norm_num, ?_, ?_, trivial⟩
  · intro k; fin_cases k <;> norm_num
  · intro k p hkp; fin_cases k <;> fin_cases p <;> simp_all

theorem nonvac_egervary_cover_3x3 :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℤ) (_ : ∀ k p : Fin 3, 0 ≤ A k p), True :=
  ⟨0, fun _ _ => le_rfl, trivial⟩

theorem nonvac_assignWeight_det_bound :
    ∃ (V : Matrix (Fin 3) (Fin 3) ℤ) (p q r : ℤ)
      (_ : IsBalancedSplit (assignWeight V) p q r), True :=
  ⟨1, 1, 1, 1, by rw [assignWeight_pos]; exact ⟨by omega, by omega, le_rfl, le_rfl, by omega⟩,
    trivial⟩

theorem nonvac_rhombic_dodecahedron_no_matching_det_bound :
    ∃ (n : ℤ) (_ : 1 ≤ n) (V : Matrix (Fin 3) (Fin 3) ℤ)
      (_ : InRhombicDodecahedronRows n V)
      (_ : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ k : Fin 3, n ≤ |V k (σ k)|), True := by
  refine ⟨1, le_rfl, 0, fun _ _ _ _ => by norm_num, ?_, trivial⟩
  rintro ⟨σ, hσ⟩
  have := hσ 0
  norm_num at this

theorem nonvac_nondegenerate_displacement_le :
    ∃ (n : ℤ) (_ : 1 ≤ n) (P : Fin 4 → Fin 3 → ℤ)
      (_ : InCubeGrid n P) (_ : 0 < sixVolume P), True :=
  ⟨1, le_rfl, unitSimplex, inCubeGrid_pos, by rw [sixVolume_pos]; omega, trivial⟩

theorem nonvac_lower_regime_bound :
    ∃ (n : ℤ) (_ : 1 ≤ n) (P : Fin 4 → Fin 3 → ℤ) (_ : InCubeGrid n P)
      (a b c : ℤ) (_ : IsBalancedSplit (displacement n P) a b c)
      (_ : displacement n P ≤ 3 * n), True := by
  refine ⟨1, le_rfl, regularTet 1 false, ?_, 0, 0, 0, ?_, ?_, trivial⟩
  · intro i k; fin_cases i <;> fin_cases k <;> simp [regularTet]
  · rw [displacement_pos]; exact ⟨le_rfl, by omega, le_rfl, le_rfl, by omega⟩
  · rw [displacement_pos]; omega

theorem nonvac_upper_regime_bound :
    ∃ (n : ℤ) (_ : 1 ≤ n) (P : Fin 4 → Fin 3 → ℤ) (_ : InCubeGrid n P)
      (a b c : ℤ) (_ : IsBalancedSplit (displacement n P - 3 * n) a b c)
      (_ : 3 * n ≤ displacement n P) (_ : displacement n P ≤ 6 * n - 3), True := by
  rcases upper_regime_attained (n := 1) (s := 3) (a := 0) (b := 0) (c := 0)
    (by omega) (by omega) (by omega) ⟨le_rfl, by omega, le_rfl, le_rfl, by omega⟩ with
    ⟨P, hgrid, _, hdisp, _⟩
  exact ⟨1, le_rfl, P, hgrid, 0, 0, 0,
    by rw [hdisp]; exact ⟨le_rfl, by omega, le_rfl, le_rfl, by omega⟩,
    by omega, by omega, trivial⟩

theorem nonvac_lower_regime_attained :
    ∃ (n s a b c : ℤ) (_ : 1 ≤ n) (_ : 0 ≤ s) (_ : s ≤ 3 * n)
      (_ : IsBalancedSplit s a b c), True :=
  ⟨1, 2, 0, 1, 1, le_rfl, by omega, by omega,
    ⟨le_rfl, by omega, by omega, le_rfl, by omega⟩, trivial⟩

theorem nonvac_upper_regime_attained :
    ∃ (n s a b c : ℤ) (_ : 1 ≤ n) (_ : 3 * n ≤ s) (_ : s ≤ 6 * n - 3)
      (_ : IsBalancedSplit (s - 3 * n) a b c), True :=
  ⟨1, 3, 0, 0, 0, le_rfl, by omega, by omega,
    ⟨le_rfl, by omega, le_rfl, le_rfl, by omega⟩, trivial⟩

theorem nonvac_boundary_formulas_agree :
    ∃ (n a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) (_ : 1 ≤ n)
      (_ : IsBalancedSplit (3 * n) a₁ b₁ c₁)
      (_ : IsBalancedSplit 0 a₂ b₂ c₂), True :=
  ⟨1, 1, 1, 1, 0, 0, 0, le_rfl,
    ⟨by omega, by omega, le_rfl, le_rfl, by omega⟩,
    ⟨le_rfl, by omega, le_rfl, le_rfl, by omega⟩, trivial⟩

end LatticeTetrahedraDisplacement.Sanity
