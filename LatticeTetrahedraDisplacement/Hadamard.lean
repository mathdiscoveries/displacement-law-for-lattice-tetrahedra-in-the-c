/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LatticeTetrahedraDisplacement.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hadamard Reduction and Non-Degeneracy Ceiling (`Hadamard.lean`)

Proves Lemma 1 (`hadamard_reduction`: `4 * D(P) = |det V|`, `s(P) = 6n - w(V)`,
and row membership of `V` in `RD_n`) and Main Theorem Part 1
(`nondegenerate_displacement_le`: `D(P) > 0 → s(P) ≤ 6n - 3`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace LatticeTetrahedraDisplacement

/-! ## Lemma 1(a): Determinant Identity -/

/-- Exact signed determinant identity `det(hadamardMatrix P) = -4 * det(augMatrix P)`. -/
theorem hadamardMatrix_det_eq (P : Fin 4 → Fin 3 → ℤ) :
    (hadamardMatrix P).det = -4 * (augMatrix P).det := by
  rw [Matrix.det_fin_three, Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [hadamardMatrix, augMatrix, hadamardSign, Fin.sum_univ_four, Fin.succAbove]
  ring

/-- **Lemma 1(a)**: `4 * sixVolume P = |(hadamardMatrix P).det|`. -/
theorem four_mul_sixVolume_eq (P : Fin 4 → Fin 3 → ℤ) :
    4 * sixVolume P = |(hadamardMatrix P).det| := by
  unfold sixVolume
  rw [hadamardMatrix_det_eq, abs_mul]
  norm_num

/-! ## Lemma 1(b): Exact Taxicab Displacement Identity -/

/-- Boolean indicator of whether vertex `i` of `T_e` has coordinate `k` equal to `n`. -/
private def regularTetBit (e : Bool) (i : Fin 4) (k : Fin 3) : Bool :=
  match e, i.1, k.1 with
  | false, 0, _ => false
  | false, 1, 0 => true
  | false, 1, 1 => true
  | false, 1, _ => false
  | false, 2, 0 => true
  | false, 2, 1 => false
  | false, 2, _ => true
  | false, _, 0 => false
  | false, _, 1 => true
  | false, _, _ => true
  | true, 0, _ => true
  | true, 1, 0 => false
  | true, 1, 1 => false
  | true, 1, _ => true
  | true, 2, 0 => false
  | true, 2, 1 => true
  | true, 2, _ => false
  | true, _, 0 => true
  | true, _, 1 => false
  | true, _, _ => false

/-- Boolean indicator of `hadamardSign p i = 1`. -/
private def hadamardBit (p : Fin 3) (i : Fin 4) : Bool :=
  match p.1, i.1 with
  | 0, 0 => true
  | 0, 1 => true
  | 0, _ => false
  | 1, 0 => true
  | 1, 2 => true
  | 1, _ => false
  | _, 0 => true
  | _, 3 => true
  | _, _ => false

private lemma regularTet_eq_ite (n : ℤ) (e : Bool) (i : Fin 4) (k : Fin 3) :
    regularTet n e i k = if regularTetBit e i k then n else 0 := by
  cases e <;> fin_cases i <;> fin_cases k <;> rfl

private lemma hadamardSign_eq_ite (p : Fin 3) (i : Fin 4) :
    hadamardSign p i = if hadamardBit p i then 1 else -1 := by
  fin_cases p <;> fin_cases i <;> rfl

private def tetIndexOfBits (b0 b1 b2 : Bool) : Fin 4 :=
  match b0, b1, b2 with
  | false, false, false => 0
  | true, true, true => 0
  | true, true, false => 1
  | false, false, true => 1
  | true, false, true => 2
  | false, true, false => 2
  | false, true, true => 3
  | true, false, false => 3

private lemma regularTetBit_tetIndexOfBits (b0 b1 b2 : Bool) :
    let e := xor b0 (xor b1 b2)
    regularTetBit e (tetIndexOfBits b0 b1 b2) 0 = b0 ∧
    regularTetBit e (tetIndexOfBits b0 b1 b2) 1 = b1 ∧
    regularTetBit e (tetIndexOfBits b0 b1 b2) 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma hadamardBit_parity (σ : Equiv.Perm (Fin 3)) (i : Fin 4) :
    xor (hadamardBit (σ 0) i) (xor (hadamardBit (σ 1) i) (hadamardBit (σ 2) i)) = true := by
  have h01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; omega
  have h02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; omega
  have h12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; omega
  have : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      xor (hadamardBit a i) (xor (hadamardBit b i) (hadamardBit c i)) = true := by
    intro a b c hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> simp_all [hadamardBit]
  exact this (σ 0) (σ 1) (σ 2) h01 h02 h12

private lemma hadamardBit_sep (σ : Equiv.Perm (Fin 3)) {i j : Fin 4}
    (h : ∀ k : Fin 3, hadamardBit (σ k) i = hadamardBit (σ k) j) : i = j := by
  have hall : ∀ p : Fin 3, hadamardBit p i = hadamardBit p j := by
    intro p
    simpa using h (σ.symm p)
  have h0 := hall 0
  have h1 := hall 1
  have h2 := hall 2
  fin_cases i <;> fin_cases j <;> simp_all [hadamardBit]

/-- Forward bijection: every `(σ, u)` in `S₃ × Bool³` arises from a unique `(e, f)` in
`Bool × S₄`. -/
private lemma exists_tet_of_perm_sign (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → Bool) :
    ∃ (e : Bool) (f : Equiv.Perm (Fin 4)),
      ∀ (i : Fin 4) (k : Fin 3),
        regularTetBit e (f i) k = xor (u k) (hadamardBit (σ k) i) := by
  let e : Bool := !(xor (u 0) (xor (u 1) (u 2)))
  let g : Fin 4 → Fin 4 := fun i =>
    tetIndexOfBits
      (xor (u 0) (hadamardBit (σ 0) i))
      (xor (u 1) (hadamardBit (σ 1) i))
      (xor (u 2) (hadamardBit (σ 2) i))
  have hpar : ∀ i : Fin 4,
      xor (xor (u 0) (hadamardBit (σ 0) i))
        (xor (xor (u 1) (hadamardBit (σ 1) i)) (xor (u 2) (hadamardBit (σ 2) i))) = e := by
    intro i
    have hp := hadamardBit_parity σ i
    change xor (xor (u 0) (hadamardBit (σ 0) i))
      (xor (xor (u 1) (hadamardBit (σ 1) i)) (xor (u 2) (hadamardBit (σ 2) i))) =
      !(xor (u 0) (xor (u 1) (u 2)))
    cases u 0 <;> cases u 1 <;> cases u 2 <;>
      cases h0 : hadamardBit (σ 0) i <;> cases h1 : hadamardBit (σ 1) i <;>
      cases h2 : hadamardBit (σ 2) i <;> simp_all
  have hg_eval : ∀ (i : Fin 4) (k : Fin 3),
      regularTetBit e (g i) k = xor (u k) (hadamardBit (σ k) i) := by
    intro i k
    have htri := regularTetBit_tetIndexOfBits
      (xor (u 0) (hadamardBit (σ 0) i))
      (xor (u 1) (hadamardBit (σ 1) i))
      (xor (u 2) (hadamardBit (σ 2) i))
    rw [hpar i] at htri
    fin_cases k
    · exact htri.1
    · exact htri.2.1
    · exact htri.2.2
  have hg_inj : Function.Injective g := by
    intro i j hij
    apply hadamardBit_sep σ
    intro k
    have h1 := hg_eval i k
    have h2 := hg_eval j k
    rw [hij] at h1
    have hxor : xor (u k) (hadamardBit (σ k) i) = xor (u k) (hadamardBit (σ k) j) :=
      h1.symm.trans h2
    have hcancel : ∀ a b c : Bool, xor a b = xor a c → b = c := by decide
    exact hcancel _ _ _ hxor
  let f : Equiv.Perm (Fin 4) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  exact ⟨e, f, hg_eval⟩

private lemma regularTetBit_parity (e : Bool) (i : Fin 4) :
    xor (regularTetBit e i 0) (xor (regularTetBit e i 1) (regularTetBit e i 2)) = e := by
  cases e <;> fin_cases i <;> rfl

private lemma regularTetBit_inj (e : Bool) {i j : Fin 4}
    (h : ∀ k : Fin 3, regularTetBit e i k = regularTetBit e j k) : i = j := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  cases e <;> fin_cases i <;> fin_cases j <;> simp_all [regularTetBit]

private lemma regularTetBit_col_card (e : Bool) (k : Fin 3) (b : Bool) :
    ∃ i j : Fin 4, i ≠ j ∧ regularTetBit e i k = b ∧ regularTetBit e j k = b ∧
      ∀ m : Fin 4, regularTetBit e m k = b → m = i ∨ m = j := by
  cases e <;> fin_cases k <;> cases b <;> decide

private lemma hadamardBit_partner (q : Fin 4) (hq : q ≠ 0) :
    ∃ p : Fin 3, ∀ i : Fin 4, hadamardBit p i = true ↔ (i = 0 ∨ i = q) := by
  fin_cases q
  · exact absurd rfl hq
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩

private lemma hadamardBit_exists_nonzero (p : Fin 3) :
    ∃ j : Fin 4, j ≠ 0 ∧ hadamardBit p j = true := by
  fin_cases p
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩

/-- Reverse bijection: every `(e, f)` in `Bool × S₄` induces a `(σ, u)` in `S₃ × Bool³`. -/
private lemma exists_perm_sign_of_tet (e : Bool) (f : Equiv.Perm (Fin 4)) :
    ∃ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → Bool),
      ∀ (i : Fin 4) (k : Fin 3),
        regularTetBit e (f i) k = xor (u k) (hadamardBit (σ k) i) := by
  let u : Fin 3 → Bool := fun k => !(regularTetBit e (f 0) k)
  -- For each coordinate k, there is a unique nonzero index j ∈ {1, 2, 3} matching f 0 in coord k.
  have hpartner : ∀ k : Fin 3, ∃ p : Fin 3,
      ∀ i : Fin 4, regularTetBit e (f i) k = xor (u k) (hadamardBit p i) := by
    intro k
    rcases regularTetBit_col_card e k (regularTetBit e (f 0) k) with ⟨a, b, hab, ha, hb, hall⟩
    have hf0 : f 0 = a ∨ f 0 = b := hall (f 0) rfl
    let q : Fin 4 := if f 0 = a then f.symm b else f.symm a
    have hq_ne0 : q ≠ 0 := by
      dsimp only [q]
      split_ifs with h0a
      · intro hq0
        have : f 0 = b := by rw [← hq0]; exact f.apply_symm_apply b
        exact hab (h0a.symm.trans this)
      · intro hq0
        have h0b : f 0 = b := hf0.resolve_left h0a
        have : f 0 = a := by rw [← hq0]; exact f.apply_symm_apply a
        exact hab (this.symm.trans h0b)
    have hfq : regularTetBit e (f q) k = regularTetBit e (f 0) k := by
      dsimp only [q]
      split_ifs with h0a
      · simpa using hb
      · simpa using ha
    have hq_only : ∀ i : Fin 4, regularTetBit e (f i) k = regularTetBit e (f 0) k ↔
        i = 0 ∨ i = q := by
      intro i
      constructor
      · intro hi
        rcases hall (f i) hi with hia | hib
        · dsimp only [q]
          split_ifs with h0a
          · left; exact f.injective (hia.trans h0a.symm)
          · right; exact f.injective (by simpa using hia)
        · dsimp only [q]
          split_ifs with h0a
          · right; exact f.injective (by simpa using hib)
          · left; exact f.injective (hib.trans (hf0.resolve_left h0a).symm)
      · rintro (rfl | rfl)
        · rfl
        · exact hfq
    rcases hadamardBit_partner q hq_ne0 with ⟨p, hp⟩
    refine ⟨p, fun i => ?_⟩
    have hiff : regularTetBit e (f i) k = regularTetBit e (f 0) k ↔ hadamardBit p i = true :=
      (hq_only i).trans (hp i).symm
    dsimp only [u]
    cases hb1 : regularTetBit e (f i) k <;> cases hb0 : regularTetBit e (f 0) k <;>
      cases hbp : hadamardBit p i <;> simp_all
  choose σfn hσfn using hpartner
  have hσ_inj : Function.Injective σfn := by
    intro k₁ k₂ hk
    by_contra hne
    rcases hadamardBit_exists_nonzero (σfn k₁) with ⟨j, hj0, hbj⟩
    have hagree : ∀ m : Fin 3, m = k₁ ∨ m = k₂ →
        regularTetBit e (f j) m = regularTetBit e (f 0) m := by
      intro m hm
      have hb0 : hadamardBit (σfn m) 0 = true := by
        have : ∀ p : Fin 3, hadamardBit p 0 = true := by decide
        exact this (σfn m)
      have hbj' : hadamardBit (σfn m) j = true := by
        rcases hm with rfl | rfl
        · exact hbj
        · rwa [← hk]
      rw [hσfn m j, hσfn m 0, hbj', hb0]
    -- Parity forces agreement on the remaining third coordinate as well.
    have hxor3 : ∀ a0 a1 a2 b0 b1 b2 : Bool,
        xor a0 (xor a1 a2) = xor b0 (xor b1 b2) →
        (a0 = b0 → a1 = b1 → a2 = b2) ∧
        (a0 = b0 → a2 = b2 → a1 = b1) ∧
        (a1 = b1 → a2 = b2 → a0 = b0) := by decide
    have hall : ∀ m : Fin 3, regularTetBit e (f j) m = regularTetBit e (f 0) m := by
      intro m
      by_cases hm1 : m = k₁
      · exact hagree m (Or.inl hm1)
      · by_cases hm2 : m = k₂
        · exact hagree m (Or.inr hm2)
        · have hpeq : xor (regularTetBit e (f j) 0)
              (xor (regularTetBit e (f j) 1) (regularTetBit e (f j) 2)) =
              xor (regularTetBit e (f 0) 0)
              (xor (regularTetBit e (f 0) 1) (regularTetBit e (f 0) 2)) :=
            (regularTetBit_parity e (f j)).trans (regularTetBit_parity e (f 0)).symm
          have htri := hxor3 _ _ _ _ _ _ hpeq
          have ha1 := hagree k₁ (Or.inl rfl)
          have ha2 := hagree k₂ (Or.inr rfl)
          fin_cases k₁ <;> fin_cases k₂ <;> fin_cases m <;>
            first
            | exact absurd rfl hne
            | exact absurd rfl hm1
            | exact absurd rfl hm2
            | exact htri.1 ha1 ha2
            | exact htri.2.1 ha1 ha2
            | exact htri.1 ha2 ha1
            | exact htri.2.2 ha1 ha2
            | exact htri.2.1 ha2 ha1
            | exact htri.2.2 ha2 ha1
    have hfj0 : f j = f 0 := regularTetBit_inj e hall
    exact hj0 (f.injective hfj0)
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective σfn (Finite.injective_iff_bijective.mp hσ_inj)
  exact ⟨σ, u, fun i k => hσfn k i⟩

private lemma abs_sub_of_le {x n : ℤ} (h : x ≤ n) : |x - n| = n - x := by
  rw [abs_of_nonpos (by omega)]; ring

private lemma coord_cost_eq {n : ℤ} {P : Fin 4 → Fin 3 → ℤ} (hP : InCubeGrid n P)
    (k : Fin 3) (p : Fin 3) (u : Bool) :
    (∑ i : Fin 4, |P i k - if xor u (hadamardBit p i) then n else 0|) =
      2 * n - (if u then -1 else 1) * hadamardMatrix P k p := by
  have h0 := hP 0 k
  have h1 := hP 1 k
  have h2 := hP 2 k
  have h3 := hP 3 k
  simp only [Fin.sum_univ_four, hadamardMatrix, hadamardSign_eq_ite]
  cases u <;> fin_cases p <;>
    simp [hadamardBit, abs_sub_of_le h0.2, abs_sub_of_le h1.2, abs_sub_of_le h2.2,
      abs_sub_of_le h3.2, abs_of_nonneg h0.1, abs_of_nonneg h1.1, abs_of_nonneg h2.1,
      abs_of_nonneg h3.1] <;>
    ring

/-- **Lemma 1(b)**: exact taxicab displacement equals `6n - assignWeight (hadamardMatrix P)`. -/
theorem displacement_eq_six_mul_sub_assignWeight {n : ℤ}
    (P : Fin 4 → Fin 3 → ℤ) (hP : InCubeGrid n P) :
    displacement n P = 6 * n - assignWeight (hadamardMatrix P) := by
  apply le_antisymm
  · -- Show displacement ≤ 6n - assignWeight by choosing maximizing σ and optimal signs u
    rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty (permWeight (hadamardMatrix P)) with
      ⟨σ, _, hσ⟩
    let u : Fin 3 → Bool := fun k => decide (hadamardMatrix P k (σ k) < 0)
    rcases exists_tet_of_perm_sign σ u with ⟨e, f, hef⟩
    have hle : displacement n P ≤ transportCost n P e f :=
      Finset.inf'_le _ (Finset.mem_univ (e, f))
    have hcost : transportCost n P e f = 6 * n - permWeight (hadamardMatrix P) σ := by
      unfold transportCost permWeight
      rw [Finset.sum_comm]
      have hterm : ∀ k : Fin 3,
          (∑ i : Fin 4, |P i k - regularTet n e (f i) k|) =
            2 * n - |hadamardMatrix P k (σ k)| := by
        intro k
        have heq : (∑ i : Fin 4, |P i k - regularTet n e (f i) k|) =
            ∑ i : Fin 4, |P i k - if xor (u k) (hadamardBit (σ k) i) then n else 0| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [regularTet_eq_ite, hef i k]
        rw [heq, coord_cost_eq hP k (σ k) (u k)]
        dsimp only [u]
        by_cases hneg : hadamardMatrix P k (σ k) < 0
        · simp [hneg, abs_of_neg hneg]
        · have hnn : 0 ≤ hadamardMatrix P k (σ k) := by omega
          simp [hneg, abs_of_nonneg hnn]
      simp_rw [hterm]
      simp [Fin.sum_univ_three]
      ring
    have hσ' : assignWeight (hadamardMatrix P) = permWeight (hadamardMatrix P) σ := hσ
    linarith
  · -- Show 6n - assignWeight ≤ displacement by bounding every (e, f)
    unfold displacement
    refine Finset.le_inf' Finset.univ_nonempty _ ?_
    intro ⟨e, f⟩ _
    rcases exists_perm_sign_of_tet e f with ⟨σ, u, hef⟩
    have hcost : transportCost n P e f =
        ∑ k : Fin 3, (2 * n - (if u k then -1 else 1) * hadamardMatrix P k (σ k)) := by
      unfold transportCost
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have heq : (∑ i : Fin 4, |P i k - regularTet n e (f i) k|) =
          ∑ i : Fin 4, |P i k - if xor (u k) (hadamardBit (σ k) i) then n else 0| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [regularTet_eq_ite, hef i k]
      rw [heq, coord_cost_eq hP k (σ k) (u k)]
    have hterm_ge : ∀ k : Fin 3,
        2 * n - |hadamardMatrix P k (σ k)| ≤
          2 * n - (if u k then -1 else 1) * hadamardMatrix P k (σ k) := by
      intro k
      cases u k
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        linarith [le_abs_self (hadamardMatrix P k (σ k))]
      · simp only [↓reduceIte, neg_one_mul, sub_neg_eq_add]
        linarith [neg_le_abs (hadamardMatrix P k (σ k))]
    have hsum_ge : 6 * n - permWeight (hadamardMatrix P) σ ≤ transportCost n P e f := by
      rw [hcost]
      have h1 : (∑ k : Fin 3, (2 * n - |hadamardMatrix P k (σ k)|)) ≤
          ∑ k : Fin 3, (2 * n - (if u k then -1 else 1) * hadamardMatrix P k (σ k)) :=
        Finset.sum_le_sum fun k _ => hterm_ge k
      have h2 : (∑ k : Fin 3, (2 * n - |hadamardMatrix P k (σ k)|)) =
          6 * n - permWeight (hadamardMatrix P) σ := by
        unfold permWeight
        simp [Fin.sum_univ_three]
        ring
      linarith
    have hsup : permWeight (hadamardMatrix P) σ ≤ assignWeight (hadamardMatrix P) :=
      Finset.le_sup' (permWeight (hadamardMatrix P)) (Finset.mem_univ σ)
    linarith

/-! ## Lemma 1(c): Rhombic Dodecahedron Row Membership -/

/-- **Lemma 1(c)**: every row of `hadamardMatrix P` lies in `RD_n`. -/
theorem hadamardMatrix_inRhombicDodecahedronRows {n : ℤ}
    (P : Fin 4 → Fin 3 → ℤ) (hP : InCubeGrid n P) :
    InRhombicDodecahedronRows n (hadamardMatrix P) := by
  have habs_add : ∀ a b B : ℤ, -B ≤ a + b → a + b ≤ B → -B ≤ a - b → a - b ≤ B → |a| + |b| ≤ B := by
    intro a b B h1 h2 h3 h4
    rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;> omega
  intro k p q hpq
  have h0 := hP 0 k
  have h1 := hP 1 k
  have h2 := hP 2 k
  have h3 := hP 3 k
  apply habs_add
  all_goals
    simp only [hadamardMatrix, Fin.sum_univ_four]
    fin_cases p <;> fin_cases q <;> simp_all [hadamardSign] <;> omega

/-- **Lemma 1 (Hadamard reduction)**: combined reduction for `4 * D(P) = |det V|`,
`s(P) = 6n - w(V)`, and row membership of `V` in `RD_n`. -/
theorem hadamard_reduction {n : ℤ} (_hn : 1 ≤ n)
    (P : Fin 4 → Fin 3 → ℤ) (hP : InCubeGrid n P) :
    4 * sixVolume P = |(hadamardMatrix P).det| ∧
      displacement n P = 6 * n - assignWeight (hadamardMatrix P) ∧
      InRhombicDodecahedronRows n (hadamardMatrix P) :=
  ⟨four_mul_sixVolume_eq P,
   displacement_eq_six_mul_sub_assignWeight P hP,
   hadamardMatrix_inRhombicDodecahedronRows P hP⟩

/-! ## Main Theorem, Part 1: Non-Degeneracy Ceiling -/

/-- Any nonsingular `3 × 3` integer matrix has assignment weight at least `3`. -/
theorem assignWeight_ge_three_of_det_ne_zero (V : Matrix (Fin 3) (Fin 3) ℤ) (hdet : V.det ≠ 0) :
    3 ≤ assignWeight V := by
  rw [Matrix.det_apply'] at hdet
  obtain ⟨σ, _, hterm⟩ : ∃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))),
      (Equiv.Perm.sign σ : ℤ) * ∏ k : Fin 3, V (σ k) k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hdet (Finset.sum_eq_zero hall)
  have hprod : ∏ k : Fin 3, V (σ k) k ≠ 0 := fun h => hterm (by simp [h])
  have hentry : ∀ k : Fin 3, V k (σ.symm k) ≠ 0 := by
    intro k hk
    apply hprod
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm k)) ?_
    simpa using hk
  have hpw : 3 ≤ permWeight V σ.symm := by
    unfold permWeight
    have hge1 : ∀ k : Fin 3, 1 ≤ |V k (σ.symm k)| := fun k => by
      have := hentry k
      rcases abs_cases (V k (σ.symm k)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun k _ => hge1 k
    simpa [Fin.sum_univ_three] using this
  have hle : permWeight V σ.symm ≤ assignWeight V :=
    Finset.le_sup' (permWeight V) (Finset.mem_univ σ.symm)
  linarith

/-- **Main Theorem, Part 1 (Non-degeneracy ceiling)**: every non-degenerate tetrahedron `P`
in `{0, ..., n}³` (`n ≥ 1`) satisfies `s(P) ≤ 6n - 3`. -/
theorem nondegenerate_displacement_le {n : ℤ} (hn : 1 ≤ n)
    (P : Fin 4 → Fin 3 → ℤ) (hP : InCubeGrid n P) (hpos : 0 < sixVolume P) :
    displacement n P ≤ 6 * n - 3 := by
  rcases hadamard_reduction hn P hP with ⟨hdet, hs, _⟩
  have hdet_ne : (hadamardMatrix P).det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet
    omega
  have hw := assignWeight_ge_three_of_det_ne_zero (hadamardMatrix P) hdet_ne
  omega

end LatticeTetrahedraDisplacement
