/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LatticeTetrahedraDisplacement.Defs
public import LatticeTetrahedraDisplacement.Hadamard
public import LatticeTetrahedraDisplacement.Smoothing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3×3 Hall's Theorem, Egerváry Cover, Lemma 5, and Upper Regime (`HallAndEgervary.lean`)

Proves:
- `hall_3x3`: finite 3×3 Hall's marriage dichotomy (reused in both Egerváry and Part 2 Case (b));
- `egervary_cover_3x3`: 3×3 Egerváry weighted König cover theorem from scratch;
- `assignWeight_det_bound` (Lemma 5): `|det V| ≤ 4 * P₃(w(V))` for every integer `3 × 3` matrix `V`;
- `upper_regime_bound` (Main Theorem, Part 3): for `3n ≤ s ≤ 6n - 3`, `D(P) ≤ (n-a)(n-b)(n-c)`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace LatticeTetrahedraDisplacement

/-! ## 3×3 Hall's Theorem -/

/-- The six explicit computable permutations of `Fin 3`. -/
private def perm012 : Equiv.Perm (Fin 3) := 1

private def perm021 : Equiv.Perm (Fin 3) where
  toFun k := match k.1 with | 0 => 0 | 1 => 2 | _ => 1
  invFun k := match k.1 with | 0 => 0 | 1 => 2 | _ => 1
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

private def perm102 : Equiv.Perm (Fin 3) where
  toFun k := match k.1 with | 0 => 1 | 1 => 0 | _ => 2
  invFun k := match k.1 with | 0 => 1 | 1 => 0 | _ => 2
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

private def perm120 : Equiv.Perm (Fin 3) where
  toFun k := match k.1 with | 0 => 1 | 1 => 2 | _ => 0
  invFun k := match k.1 with | 0 => 2 | 1 => 0 | _ => 1
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

private def perm201 : Equiv.Perm (Fin 3) where
  toFun k := match k.1 with | 0 => 2 | 1 => 0 | _ => 1
  invFun k := match k.1 with | 0 => 1 | 1 => 2 | _ => 0
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

private def perm210 : Equiv.Perm (Fin 3) where
  toFun k := match k.1 with | 0 => 2 | 1 => 1 | _ => 0
  invFun k := match k.1 with | 0 => 2 | 1 => 1 | _ => 0
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

private lemma hall_3x3_bool :
    ∀ b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool,
      ((b00 && b11 && b22) || (b00 && b12 && b21) || (b01 && b10 && b22) ||
       (b01 && b12 && b20) || (b02 && b10 && b21) || (b02 && b11 && b20)) = false →
      ((!b00 && !b01 && !b02) || (!b10 && !b11 && !b12) || (!b20 && !b21 && !b22) ||
       (!b00 && !b10 && !b20) || (!b01 && !b11 && !b21) || (!b02 && !b12 && !b22) ||
       (!b01 && !b02 && !b11 && !b12) || (!b00 && !b02 && !b10 && !b12) || (!b00 && !b01 && !b10 && !b11) ||
       (!b01 && !b02 && !b21 && !b22) || (!b00 && !b02 && !b20 && !b22) || (!b00 && !b01 && !b20 && !b21) ||
       (!b11 && !b12 && !b21 && !b22) || (!b10 && !b12 && !b20 && !b22) || (!b10 && !b11 && !b20 && !b21)) = true := by
  decide

/-- **3×3 Hall's theorem**: if a bipartite relation `B : Fin 3 → Fin 3 → Prop` admits no
perfect matching `σ : Equiv.Perm (Fin 3)`, then either some row is empty, some two distinct
rows have all edges inside one column, or some column is empty. -/
theorem hall_3x3 (B : Fin 3 → Fin 3 → Prop)
    (hno : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ k : Fin 3, B k (σ k)) :
    (∃ k : Fin 3, ∀ p : Fin 3, ¬ B k p) ∨
    (∃ k₁ k₂ p₀ : Fin 3, k₁ ≠ k₂ ∧ ∀ p : Fin 3, p ≠ p₀ → ¬ B k₁ p ∧ ¬ B k₂ p) ∨
    (∃ p₀ : Fin 3, ∀ k : Fin 3, ¬ B k p₀) := by
  classical
  let b : Fin 3 → Fin 3 → Bool := fun k p => decide (B k p)
  have hb_iff : ∀ k p, b k p = true ↔ B k p := fun k p => decide_eq_true_iff
  have hb_false : ∀ k p, b k p = false ↔ ¬ B k p := fun k p => decide_eq_false_iff_not
  have hnomatch :
      ((b 0 0 && b 1 1 && b 2 2) || (b 0 0 && b 1 2 && b 2 1) || (b 0 1 && b 1 0 && b 2 2) ||
       (b 0 1 && b 1 2 && b 2 0) || (b 0 2 && b 1 0 && b 2 1) || (b 0 2 && b 1 1 && b 2 0)) = false := by
    by_contra hne
    have htrue : ((b 0 0 && b 1 1 && b 2 2) || (b 0 0 && b 1 2 && b 2 1) || (b 0 1 && b 1 0 && b 2 2) ||
        (b 0 1 && b 1 2 && b 2 0) || (b 0 2 && b 1 0 && b 2 1) || (b 0 2 && b 1 1 && b 2 0)) = true := by
      cases h : ((b 0 0 && b 1 1 && b 2 2) || (b 0 0 && b 1 2 && b 2 1) || (b 0 1 && b 1 0 && b 2 2) ||
        (b 0 1 && b 1 2 && b 2 0) || (b 0 2 && b 1 0 && b 2 1) || (b 0 2 && b 1 1 && b 2 0)) <;> simp_all
    simp only [Bool.or_eq_true, Bool.and_eq_true, hb_iff] at htrue
    apply hno
    rcases htrue with (((((⟨⟨h0, h1⟩, h2⟩ | ⟨⟨h0, h1⟩, h2⟩) | ⟨⟨h0, h1⟩, h2⟩) | ⟨⟨h0, h1⟩, h2⟩) | ⟨⟨h0, h1⟩, h2⟩) | ⟨⟨h0, h1⟩, h2⟩)
    · exact ⟨perm012, fun k => by fin_cases k <;> [exact h0; exact h1; exact h2]⟩
    · exact ⟨perm021, fun k => by fin_cases k <;> [exact h0; exact h1; exact h2]⟩
    · exact ⟨perm102, fun k => by fin_cases k <;> [exact h0; exact h1; exact h2]⟩
    · exact ⟨perm120, fun k => by fin_cases k <;> [exact h0; exact h1; exact h2]⟩
    · exact ⟨perm201, fun k => by fin_cases k <;> [exact h0; exact h1; exact h2]⟩
    · exact ⟨perm210, fun k => by fin_cases k <;> [exact h0; exact h1; exact h2]⟩
  have hobs := hall_3x3_bool (b 0 0) (b 0 1) (b 0 2) (b 1 0) (b 1 1) (b 1 2) (b 2 0) (b 2 1) (b 2 2) hnomatch
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', hb_false] at hobs
  rcases hobs with (((((((((((((⟨⟨h0, h1⟩, h2⟩ | ⟨⟨h0, h1⟩, h2⟩) | ⟨⟨h0, h1⟩, h2⟩) |
    ⟨⟨h0, h1⟩, h2⟩) | ⟨⟨h0, h1⟩, h2⟩) | ⟨⟨h0, h1⟩, h2⟩) |
    ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) |
    ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) |
    ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  · exact Or.inl ⟨0, fun p => by fin_cases p <;> [exact h0; exact h1; exact h2]⟩
  · exact Or.inl ⟨1, fun p => by fin_cases p <;> [exact h0; exact h1; exact h2]⟩
  · exact Or.inl ⟨2, fun p => by fin_cases p <;> [exact h0; exact h1; exact h2]⟩
  · exact Or.inr (Or.inr ⟨0, fun k => by fin_cases k <;> [exact h0; exact h1; exact h2]⟩)
  · exact Or.inr (Or.inr ⟨1, fun k => by fin_cases k <;> [exact h0; exact h1; exact h2]⟩)
  · exact Or.inr (Or.inr ⟨2, fun k => by fin_cases k <;> [exact h0; exact h1; exact h2]⟩)
  · exact Or.inr (Or.inl ⟨0, 1, 0, by decide, fun p hp => by fin_cases p <;> first | exact absurd rfl hp | exact ⟨h0, h2⟩ | exact ⟨h1, h3⟩⟩)
  · exact Or.inr (Or.inl ⟨0, 1, 1, by decide, fun p hp => by fin_cases p <;> first | exact absurd rfl hp | exact ⟨h0, h2⟩ | exact ⟨h1, h3⟩⟩)
  · exact Or.inr (Or.inl ⟨0, 1, 2, by decide, fun p hp => by fin_cases p <;> first | exact absurd rfl hp | exact ⟨h0, h2⟩ | exact ⟨h1, h3⟩⟩)
  · exact Or.inr (Or.inl ⟨0, 2, 0, by decide, fun p hp => by fin_cases p <;> first | exact absurd rfl hp | exact ⟨h0, h2⟩ | exact ⟨h1, h3⟩⟩)
  · exact Or.inr (Or.inl ⟨0, 2, 1, by decide, fun p hp => by fin_cases p <;> first | exact absurd rfl hp | exact ⟨h0, h2⟩ | exact ⟨h1, h3⟩⟩)
  · exact Or.inr (Or.inl ⟨0, 2, 2, by decide, fun p hp => by fin_cases p <;> first | exact absurd rfl hp | exact ⟨h0, h2⟩ | exact ⟨h1, h3⟩⟩)
  · exact Or.inr (Or.inl ⟨1, 2, 0, by decide, fun p hp => by fin_cases p <;> first | exact absurd rfl hp | exact ⟨h0, h2⟩ | exact ⟨h1, h3⟩⟩)
  · exact Or.inr (Or.inl ⟨1, 2, 1, by decide, fun p hp => by fin_cases p <;> first | exact absurd rfl hp | exact ⟨h0, h2⟩ | exact ⟨h1, h3⟩⟩)
  · exact Or.inr (Or.inl ⟨1, 2, 2, by decide, fun p hp => by fin_cases p <;> first | exact absurd rfl hp | exact ⟨h0, h2⟩ | exact ⟨h1, h3⟩⟩)

/-! ## 3×3 Egerváry Cover Theorem -/

private def IsCover (A : Matrix (Fin 3) (Fin 3) ℤ) (α β : Fin 3 → ℤ) : Prop :=
  (∀ k : Fin 3, 0 ≤ α k) ∧ (∀ p : Fin 3, 0 ≤ β p) ∧ (∀ k p : Fin 3, A k p ≤ α k + β p)

private lemma cover_sum_ge_assignWeight {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hA : ∀ k p : Fin 3, 0 ≤ A k p) {α β : Fin 3 → ℤ} (hc : IsCover A α β) :
    assignWeight A ≤ (∑ k : Fin 3, α k) + (∑ p : Fin 3, β p) := by
  unfold assignWeight
  refine Finset.sup'_le Finset.univ_nonempty _ fun σ _ => ?_
  unfold permWeight
  have h1 : (∑ k : Fin 3, |A k (σ k)|) ≤ ∑ k : Fin 3, (α k + β (σ k)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_of_nonneg (hA k (σ k))]
    exact hc.2.2 k (σ k)
  have h2 : (∑ k : Fin 3, (α k + β (σ k))) = (∑ k : Fin 3, α k) + (∑ p : Fin 3, β p) := by
    rw [Finset.sum_add_distrib]
    congr 1
    exact Equiv.sum_comp σ β
  linarith

private lemma exists_initial_cover (A : Matrix (Fin 3) (Fin 3) ℤ) (hA : ∀ k p : Fin 3, 0 ≤ A k p) :
    ∃ α β : Fin 3 → ℤ, IsCover A α β := by
  let α : Fin 3 → ℤ := fun k => Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 3 => A k p)
  let β : Fin 3 → ℤ := fun _ => 0
  refine ⟨α, β, ?_, fun _ => le_rfl, ?_⟩
  · intro k
    exact le_trans (hA k 0) (Finset.le_sup' (fun p : Fin 3 => A k p) (Finset.mem_univ 0))
  · intro k p
    simpa [β] using Finset.le_sup' (fun q : Fin 3 => A k q) (Finset.mem_univ p)

private lemma cover_step_improve {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : ∀ k p : Fin 3, 0 ≤ A k p)
    {α β : Fin 3 → ℤ} (hc : IsCover A α β)
    (hno : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ k : Fin 3, A k (σ k) = α k + β (σ k)) :
    ∃ α' β' : Fin 3 → ℤ, IsCover A α' β' ∧
      (∑ k : Fin 3, α' k) + (∑ p : Fin 3, β' p) < (∑ k : Fin 3, α k) + (∑ p : Fin 3, β p) := by
  rcases hc with ⟨hα, hβ, hle⟩
  have hslack : ∀ k p : Fin 3, A k p ≠ α k + β p → A k p + 1 ≤ α k + β p := fun k p hne => by
    have := hle k p; omega
  rcases hall_3x3 (fun k p => A k p = α k + β p) hno with
    ⟨k₀, hk₀⟩ | ⟨k₁, k₂, p₀, hk₁₂, hpair⟩ | ⟨p₀, hp₀⟩
  · -- Case 1: row k₀ has no tight edge
    by_cases hpos : 1 ≤ α k₀
    · let α' : Fin 3 → ℤ := fun k => if k = k₀ then α k - 1 else α k
      refine ⟨α', β, ⟨?_, hβ, ?_⟩, ?_⟩
      · intro k; dsimp only [α']; split_ifs with h
        · subst h; omega
        · exact hα k
      · intro k p; dsimp only [α']; split_ifs with h
        · subst h; have := hslack k p (hk₀ p); omega
        · exact hle k p
      · dsimp only [α']
        fin_cases k₀ <;> simp [Fin.sum_univ_three]
    · -- α k₀ = 0, so β p ≥ A k₀ p + 1 ≥ 1 for all p; drop all β by 1, raise other α by 1
      have hα0 : α k₀ = 0 := by have := hα k₀; omega
      let α' : Fin 3 → ℤ := fun k => if k = k₀ then 0 else α k + 1
      let β' : Fin 3 → ℤ := fun p => β p - 1
      refine ⟨α', β', ⟨?_, ?_, ?_⟩, ?_⟩
      · intro k; dsimp only [α']; split_ifs
        · omega
        · have := hα k; omega
      · intro p; dsimp only [β']; have := hslack k₀ p (hk₀ p); have := hA k₀ p; omega
      · intro k p; dsimp only [α', β']; split_ifs with h
        · subst h; have := hslack k p (hk₀ p); omega
        · have := hle k p; omega
      · dsimp only [α', β']
        fin_cases k₀ <;> simp [Fin.sum_univ_three] at hα0 ⊢ <;> omega
  · -- Case 2: distinct rows k₁, k₂ have all tight edges inside column p₀
    by_cases hpos : 1 ≤ α k₁ ∧ 1 ≤ α k₂
    · let α' : Fin 3 → ℤ := fun k => if k = k₁ ∨ k = k₂ then α k - 1 else α k
      let β' : Fin 3 → ℤ := fun p => if p = p₀ then β p + 1 else β p
      refine ⟨α', β', ⟨?_, ?_, ?_⟩, ?_⟩
      · intro k; dsimp only [α']; split_ifs with h
        · rcases h with rfl | rfl <;> omega
        · exact hα k
      · intro p; dsimp only [β']; split_ifs
        · have := hβ p; omega
        · exact hβ p
      · intro k p; dsimp only [α', β']; split_ifs with hk hp
        · have := hle k p; omega
        · rcases hk with rfl | rfl
          · have := hslack k p (hpair p hp).1; omega
          · have := hslack k p (hpair p hp).2; omega
        · have := hle k p; omega
        · exact hle k p
      · dsimp only [α', β']
        fin_cases k₁ <;> fin_cases k₂ <;> fin_cases p₀ <;>
          simp_all [Fin.sum_univ_three] <;> omega
    · -- At least one of α k₁, α k₂ is 0; drop β p for p ≠ p₀ by 1, raise third row α k₃ by 1
      have hβ_pos : ∀ p : Fin 3, p ≠ p₀ → 1 ≤ β p := by
        intro p hp
        by_cases h1 : 1 ≤ α k₁
        · have h2 : α k₂ = 0 := by have := hα k₂; omega
          have := hslack k₂ p (hpair p hp).2
          have := hA k₂ p
          omega
        · have h1' : α k₁ = 0 := by have := hα k₁; omega
          have := hslack k₁ p (hpair p hp).1
          have := hA k₁ p
          omega
      let α' : Fin 3 → ℤ := fun k => if k = k₁ ∨ k = k₂ then α k else α k + 1
      let β' : Fin 3 → ℤ := fun p => if p = p₀ then β p else β p - 1
      refine ⟨α', β', ⟨?_, ?_, ?_⟩, ?_⟩
      · intro k; dsimp only [α']; split_ifs
        · exact hα k
        · have := hα k; omega
      · intro p; dsimp only [β']; split_ifs with hp
        · exact hβ p
        · have := hβ_pos p hp; omega
      · intro k p; dsimp only [α', β']; split_ifs with hk hp
        · exact hle k p
        · rcases hk with rfl | rfl
          · have := hslack k p (hpair p hp).1; omega
          · have := hslack k p (hpair p hp).2; omega
        · have := hle k p; omega
        · have := hle k p; omega
      · dsimp only [α', β']
        fin_cases k₁ <;> fin_cases k₂ <;> fin_cases p₀ <;>
          simp_all [Fin.sum_univ_three] <;> omega
  · -- Case 3: column p₀ has no tight edge (symmetric to Case 1)
    by_cases hpos : 1 ≤ β p₀
    · let β' : Fin 3 → ℤ := fun p => if p = p₀ then β p - 1 else β p
      refine ⟨α, β', ⟨hα, ?_, ?_⟩, ?_⟩
      · intro p; dsimp only [β']; split_ifs with h
        · subst h; omega
        · exact hβ p
      · intro k p; dsimp only [β']; split_ifs with h
        · subst h; have := hslack k p (hp₀ k); omega
        · exact hle k p
      · dsimp only [β']
        fin_cases p₀ <;> simp [Fin.sum_univ_three]
    · have hβ0 : β p₀ = 0 := by have := hβ p₀; omega
      let α' : Fin 3 → ℤ := fun k => α k - 1
      let β' : Fin 3 → ℤ := fun p => if p = p₀ then 0 else β p + 1
      refine ⟨α', β', ⟨?_, ?_, ?_⟩, ?_⟩
      · intro k; dsimp only [α']; have := hslack k p₀ (hp₀ k); have := hA k p₀; omega
      · intro p; dsimp only [β']; split_ifs
        · omega
        · have := hβ p; omega
      · intro k p; dsimp only [α', β']; split_ifs with h
        · subst h; have := hslack k p (hp₀ k); omega
        · have := hle k p; omega
      · dsimp only [α', β']
        fin_cases p₀ <;> simp [Fin.sum_univ_three] at hβ0 ⊢ <;> omega

private lemma egervary_descend (A : Matrix (Fin 3) (Fin 3) ℤ) (hA : ∀ k p : Fin 3, 0 ≤ A k p) :
    ∀ s : ℕ, ∀ α β : Fin 3 → ℤ, IsCover A α β →
      ((∑ k : Fin 3, α k) + (∑ p : Fin 3, β p)).toNat ≤ s →
      ∃ α' β' : Fin 3 → ℤ, IsCover A α' β' ∧
        (∑ k : Fin 3, α' k) + (∑ p : Fin 3, β' p) = assignWeight A := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro α β hc hle
    by_cases hmatch : ∃ σ : Equiv.Perm (Fin 3), ∀ k : Fin 3, A k (σ k) = α k + β (σ k)
    · rcases hmatch with ⟨σ, hσ⟩
      refine ⟨α, β, hc, le_antisymm ?_ (cover_sum_ge_assignWeight hA hc)⟩
      have hpw : permWeight A σ = (∑ k : Fin 3, α k) + (∑ p : Fin 3, β p) := by
        unfold permWeight
        have : ∀ k : Fin 3, |A k (σ k)| = α k + β (σ k) := fun k => by
          rw [abs_of_nonneg (hA k (σ k)), hσ k]
        simp_rw [this, Finset.sum_add_distrib]
        congr 1
        exact Equiv.sum_comp σ β
      have hsup : permWeight A σ ≤ assignWeight A :=
        Finset.le_sup' (permWeight A) (Finset.mem_univ σ)
      linarith
    · rcases cover_step_improve hA hc hmatch with ⟨α', β', hc', hlt⟩
      have hnn' : 0 ≤ (∑ k : Fin 3, α' k) + (∑ p : Fin 3, β' p) := by
        have h1 : 0 ≤ ∑ k : Fin 3, α' k := Finset.sum_nonneg fun k _ => hc'.1 k
        have h2 : 0 ≤ ∑ p : Fin 3, β' p := Finset.sum_nonneg fun p _ => hc'.2.1 p
        linarith
      have hlt_nat : ((∑ k : Fin 3, α' k) + (∑ p : Fin 3, β' p)).toNat < s := by omega
      exact ih _ hlt_nat α' β' hc' le_rfl

/-- **3×3 Egerváry cover theorem**: every nonnegative `3 × 3` integer matrix `A` admits
nonnegative integer row/column potentials `α, β` with `A[k][p] ≤ α k + β p` and
`∑ α + ∑ β = assignWeight A`. -/
theorem egervary_cover_3x3 (A : Matrix (Fin 3) (Fin 3) ℤ) (hA : ∀ k p : Fin 3, 0 ≤ A k p) :
    ∃ α β : Fin 3 → ℤ,
      (∀ k : Fin 3, 0 ≤ α k) ∧
      (∀ p : Fin 3, 0 ≤ β p) ∧
      (∀ k p : Fin 3, A k p ≤ α k + β p) ∧
      (∑ k : Fin 3, α k) + (∑ p : Fin 3, β p) = assignWeight A := by
  rcases exists_initial_cover A hA with ⟨α, β, hc⟩
  rcases egervary_descend A hA _ α β hc le_rfl with ⟨α', β', hc', heq⟩
  exact ⟨α', β', hc'.1, hc'.2.1, hc'.2.2, heq⟩

/-! ## Affine Box Corner Reduction and `±1` Determinant Bound -/

/-- Single-variable affine box bound over `ℤ`: for `|x| ≤ m` (`0 ≤ m`),
`|a + b * x|` is bounded by the maximum of the two endpoint values `x = ±m`. -/
theorem abs_affine_le_of_endpoints {a b x m B : ℤ}
    (_hm : 0 ≤ m) (hx : |x| ≤ m)
    (hpos : |a + b * m| ≤ B) (hneg : |a + b * (-m)| ≤ B) :
    |a + b * x| ≤ B := by
  rw [abs_le] at hx hpos hneg ⊢
  rcases le_total 0 b with hb | hb
  · constructor <;> nlinarith
  · constructor <;> nlinarith

/-- Explicit 9-argument `3 × 3` determinant polynomial. -/
def det9 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ) : ℤ :=
  a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) + a02 * (a10 * a21 - a11 * a20)

theorem det_eq_det9 (V : Matrix (Fin 3) (Fin 3) ℤ) :
    V.det = det9 (V 0 0) (V 0 1) (V 0 2) (V 1 0) (V 1 1) (V 1 2) (V 2 0) (V 2 1) (V 2 2) := by
  simp [Matrix.det_fin_three, det9]
  ring

/-- Every `3 × 3` matrix with entries in `{-1, 1}` has `|det9| ≤ 4`. -/
theorem abs_det9_pm_one_le_four {s00 s01 s02 s10 s11 s12 s20 s21 s22 : ℤ}
    (h00 : s00 = 1 ∨ s00 = -1) (h01 : s01 = 1 ∨ s01 = -1) (h02 : s02 = 1 ∨ s02 = -1)
    (h10 : s10 = 1 ∨ s10 = -1) (h11 : s11 = 1 ∨ s11 = -1) (h12 : s12 = 1 ∨ s12 = -1)
    (h20 : s20 = 1 ∨ s20 = -1) (h21 : s21 = 1 ∨ s21 = -1) (h22 : s22 = 1 ∨ s22 = -1) :
    |det9 s00 s01 s02 s10 s11 s12 s20 s21 s22| ≤ 4 := by
  -- Normalize row 0 and col 0 to 1 by multiplying by ±1 factors.
  have hsq : ∀ s : ℤ, (s = 1 ∨ s = -1) → s * s = 1 := by rintro s (rfl | rfl) <;> norm_num
  have habs : ∀ s : ℤ, (s = 1 ∨ s = -1) → |s| = 1 := by rintro s (rfl | rfl) <;> norm_num
  let t11 := s00 * s10 * s01 * s11
  let t12 := s00 * s10 * s02 * s12
  let t21 := s00 * s20 * s01 * s21
  let t22 := s00 * s20 * s02 * s22
  have ht : ∀ u v w z : ℤ, (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) → (w = 1 ∨ w = -1) →
      (z = 1 ∨ z = -1) → (u * v * w * z = 1 ∨ u * v * w * z = -1) := by
    rintro u v w z (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> norm_num
  have hdet_mul :
      (s00 * s10 * s20 * s01 * s02) * det9 s00 s01 s02 s10 s11 s12 s20 s21 s22 =
        (t11 - 1) * (t22 - 1) - (t12 - 1) * (t21 - 1) := by
    rcases h00 with rfl | rfl <;> rcases h01 with rfl | rfl <;> rcases h02 with rfl | rfl <;>
    rcases h10 with rfl | rfl <;> rcases h20 with rfl | rfl <;>
    (dsimp only [det9, t11, t12, t21, t22]; ring)
  have hfactor : |s00 * s10 * s20 * s01 * s02| = 1 := by
    simp only [abs_mul, habs s00 h00, habs s10 h10, habs s20 h20, habs s01 h01, habs s02 h02]
    norm_num
  have hrew : |det9 s00 s01 s02 s10 s11 s12 s20 s21 s22| =
      |(t11 - 1) * (t22 - 1) - (t12 - 1) * (t21 - 1)| := by
    rw [← hdet_mul, abs_mul, hfactor, one_mul]
  rw [hrew]
  rcases ht s00 s10 s01 s11 h00 h10 h01 h11 with h1 | h1 <;>
  rcases ht s00 s10 s02 s12 h00 h10 h02 h12 with h2 | h2 <;>
  rcases ht s00 s20 s01 s21 h00 h20 h01 h21 with h3 | h3 <;>
  rcases ht s00 s20 s02 s22 h00 h20 h02 h22 with h4 | h4 <;>
  simp [t11, t12, t21, t22, h1, h2, h3, h4]

private lemma det9_box_le_corners
    {a00 a01 a02 a10 a11 a12 a20 a21 a22 m00 m01 m02 m10 m11 m12 m20 m21 m22 B : ℤ}
    (hm00 : 0 ≤ m00) (hm01 : 0 ≤ m01) (hm02 : 0 ≤ m02)
    (hm10 : 0 ≤ m10) (hm11 : 0 ≤ m11) (hm12 : 0 ≤ m12)
    (hm20 : 0 ≤ m20) (hm21 : 0 ≤ m21) (hm22 : 0 ≤ m22)
    (ha00 : |a00| ≤ m00) (ha01 : |a01| ≤ m01) (ha02 : |a02| ≤ m02)
    (ha10 : |a10| ≤ m10) (ha11 : |a11| ≤ m11) (ha12 : |a12| ≤ m12)
    (ha20 : |a20| ≤ m20) (ha21 : |a21| ≤ m21) (ha22 : |a22| ≤ m22)
    (hcor : ∀ s00 s01 s02 s10 s11 s12 s20 s21 s22 : ℤ,
      (s00 = 1 ∨ s00 = -1) → (s01 = 1 ∨ s01 = -1) → (s02 = 1 ∨ s02 = -1) →
      (s10 = 1 ∨ s10 = -1) → (s11 = 1 ∨ s11 = -1) → (s12 = 1 ∨ s12 = -1) →
      (s20 = 1 ∨ s20 = -1) → (s21 = 1 ∨ s21 = -1) → (s22 = 1 ∨ s22 = -1) →
      |det9 (s00 * m00) (s01 * m01) (s02 * m02)
            (s10 * m10) (s11 * m11) (s12 * m12)
            (s20 * m20) (s21 * m21) (s22 * m22)| ≤ B) :
    |det9 a00 a01 a02 a10 a11 a12 a20 a21 a22| ≤ B := by
  have step : ∀ (c0 c1 x m : ℤ), 0 ≤ m → |x| ≤ m →
      (∀ s : ℤ, (s = 1 ∨ s = -1) → |c0 + c1 * (s * m)| ≤ B) →
      |c0 + c1 * x| ≤ B := by
    intro c0 c1 x m hm hx hs
    apply abs_affine_le_of_endpoints hm hx
    · simpa using hs 1 (Or.inl rfl)
    · simpa using hs (-1) (Or.inr rfl)
  -- Peel off each of the 9 coordinates in turn via linearity of det9.
  have e00 : det9 a00 a01 a02 a10 a11 a12 a20 a21 a22 =
      (-a01 * (a10 * a22 - a12 * a20) + a02 * (a10 * a21 - a11 * a20)) +
      (a11 * a22 - a12 * a21) * a00 := by unfold det9; ring
  rw [e00]; refine step _ _ a00 m00 hm00 ha00 fun s00 hs00 => ?_
  have e01 : (-a01 * (a10 * a22 - a12 * a20) + a02 * (a10 * a21 - a11 * a20)) +
      (a11 * a22 - a12 * a21) * (s00 * m00) =
      ((s00 * m00) * (a11 * a22 - a12 * a21) + a02 * (a10 * a21 - a11 * a20)) +
      (-(a10 * a22 - a12 * a20)) * a01 := by ring
  rw [e01]; refine step _ _ a01 m01 hm01 ha01 fun s01 hs01 => ?_
  have e02 : ((s00 * m00) * (a11 * a22 - a12 * a21) + a02 * (a10 * a21 - a11 * a20)) +
      (-(a10 * a22 - a12 * a20)) * (s01 * m01) =
      ((s00 * m00) * (a11 * a22 - a12 * a21) - (s01 * m01) * (a10 * a22 - a12 * a20)) +
      (a10 * a21 - a11 * a20) * a02 := by ring
  rw [e02]; refine step _ _ a02 m02 hm02 ha02 fun s02 hs02 => ?_
  have e10 : ((s00 * m00) * (a11 * a22 - a12 * a21) - (s01 * m01) * (a10 * a22 - a12 * a20)) +
      (a10 * a21 - a11 * a20) * (s02 * m02) =
      ((s00 * m00) * (a11 * a22 - a12 * a21) + (s01 * m01) * a12 * a20 - (s02 * m02) * a11 * a20) +
      ((s02 * m02) * a21 - (s01 * m01) * a22) * a10 := by ring
  rw [e10]; refine step _ _ a10 m10 hm10 ha10 fun s10 hs10 => ?_
  have e11 : ((s00 * m00) * (a11 * a22 - a12 * a21) + (s01 * m01) * a12 * a20 - (s02 * m02) * a11 * a20) +
      ((s02 * m02) * a21 - (s01 * m01) * a22) * (s10 * m10) =
      (-(s00 * m00) * a12 * a21 + (s01 * m01) * a12 * a20 + ((s02 * m02) * a21 - (s01 * m01) * a22) * (s10 * m10)) +
      ((s00 * m00) * a22 - (s02 * m02) * a20) * a11 := by ring
  rw [e11]; refine step _ _ a11 m11 hm11 ha11 fun s11 hs11 => ?_
  have e12 : (-(s00 * m00) * a12 * a21 + (s01 * m01) * a12 * a20 + ((s02 * m02) * a21 - (s01 * m01) * a22) * (s10 * m10)) +
      ((s00 * m00) * a22 - (s02 * m02) * a20) * (s11 * m11) =
      (((s02 * m02) * a21 - (s01 * m01) * a22) * (s10 * m10) + ((s00 * m00) * a22 - (s02 * m02) * a20) * (s11 * m11)) +
      ((s01 * m01) * a20 - (s00 * m00) * a21) * a12 := by ring
  rw [e12]; refine step _ _ a12 m12 hm12 ha12 fun s12 hs12 => ?_
  have e20 : (((s02 * m02) * a21 - (s01 * m01) * a22) * (s10 * m10) + ((s00 * m00) * a22 - (s02 * m02) * a20) * (s11 * m11)) +
      ((s01 * m01) * a20 - (s00 * m00) * a21) * (s12 * m12) =
      (((s02 * m02) * a21 - (s01 * m01) * a22) * (s10 * m10) + (s00 * m00) * a22 * (s11 * m11) - (s00 * m00) * a21 * (s12 * m12)) +
      ((s01 * m01) * (s12 * m12) - (s02 * m02) * (s11 * m11)) * a20 := by ring
  rw [e20]; refine step _ _ a20 m20 hm20 ha20 fun s20 hs20 => ?_
  have e21 : (((s02 * m02) * a21 - (s01 * m01) * a22) * (s10 * m10) + (s00 * m00) * a22 * (s11 * m11) - (s00 * m00) * a21 * (s12 * m12)) +
      ((s01 * m01) * (s12 * m12) - (s02 * m02) * (s11 * m11)) * (s20 * m20) =
      (-(s01 * m01) * a22 * (s10 * m10) + (s00 * m00) * a22 * (s11 * m11) + ((s01 * m01) * (s12 * m12) - (s02 * m02) * (s11 * m11)) * (s20 * m20)) +
      ((s02 * m02) * (s10 * m10) - (s00 * m00) * (s12 * m12)) * a21 := by ring
  rw [e21]; refine step _ _ a21 m21 hm21 ha21 fun s21 hs21 => ?_
  have e22 : (-(s01 * m01) * a22 * (s10 * m10) + (s00 * m00) * a22 * (s11 * m11) + ((s01 * m01) * (s12 * m12) - (s02 * m02) * (s11 * m11)) * (s20 * m20)) +
      ((s02 * m02) * (s10 * m10) - (s00 * m00) * (s12 * m12)) * (s21 * m21) =
      (((s01 * m01) * (s12 * m12) - (s02 * m02) * (s11 * m11)) * (s20 * m20) + ((s02 * m02) * (s10 * m10) - (s00 * m00) * (s12 * m12)) * (s21 * m21)) +
      ((s00 * m00) * (s11 * m11) - (s01 * m01) * (s10 * m10)) * a22 := by ring
  rw [e22]; refine step _ _ a22 m22 hm22 ha22 fun s22 hs22 => ?_
  have hfin : (((s01 * m01) * (s12 * m12) - (s02 * m02) * (s11 * m11)) * (s20 * m20) +
      ((s02 * m02) * (s10 * m10) - (s00 * m00) * (s12 * m12)) * (s21 * m21)) +
      ((s00 * m00) * (s11 * m11) - (s01 * m01) * (s10 * m10)) * (s22 * m22) =
      det9 (s00 * m00) (s01 * m01) (s02 * m02)
           (s10 * m10) (s11 * m11) (s12 * m12)
           (s20 * m20) (s21 * m21) (s22 * m22) := by unfold det9; ring
  rw [hfin]
  exact hcor s00 s01 s02 s10 s11 s12 s20 s21 s22 hs00 hs01 hs02 hs10 hs11 hs12 hs20 hs21 hs22

/-! ## Lemma 5: Assignment-Weight Determinant Bound -/

private lemma exists_sort_perm (f : Fin 3 → ℤ) :
    ∃ π : Equiv.Perm (Fin 3), f (π 0) ≤ f (π 1) ∧ f (π 1) ≤ f (π 2) := by
  by_cases a01 : f 0 ≤ f 1
  · by_cases a12 : f 1 ≤ f 2
    · exact ⟨perm012, a01, a12⟩
    · by_cases a02 : f 0 ≤ f 2
      · exact ⟨perm021, a02, by change f 2 ≤ f 1; omega⟩
      · exact ⟨perm201, by change f 2 ≤ f 0; omega, a01⟩
  · by_cases a02 : f 0 ≤ f 2
    · exact ⟨perm102, by change f 1 ≤ f 0; omega, a02⟩
    · by_cases a12 : f 1 ≤ f 2
      · exact ⟨perm120, a12, by change f 2 ≤ f 0; omega⟩
      · exact ⟨perm210, by change f 2 ≤ f 1; omega, by change f 1 ≤ f 0; omega⟩

private lemma signed_sum_six_le {c1 c2 c3 c4 c5 c6 p1 p2 p3 p4 p5 p6 : ℤ}
    (hc1 : c1 = 1 ∨ c1 = -1) (hc2 : c2 = 1 ∨ c2 = -1) (hc3 : c3 = 1 ∨ c3 = -1)
    (hc4 : c4 = 1 ∨ c4 = -1) (hc5 : c5 = 1 ∨ c5 = -1) (hc6 : c6 = 1 ∨ c6 = -1)
    (hsum_le : c1 + c2 + c3 + c4 + c5 + c6 ≤ 4)
    (hsum_ge : -4 ≤ c1 + c2 + c3 + c4 + c5 + c6)
    (hp1 : 0 ≤ p1) (hp2 : p1 ≤ p2) (hp3 : p1 ≤ p3)
    (hp4 : p1 ≤ p4) (hp5 : p1 ≤ p5) (hp6 : p1 ≤ p6) :
    |c1 * p1 + c2 * p2 + c3 * p3 + c4 * p4 + c5 * p5 + c6 * p6| ≤
      p1 + p2 + p3 + p4 + p5 + p6 - 2 * p1 := by
  have hterm_ub : ∀ c P : ℤ, (c = 1 ∨ c = -1) → 0 ≤ P → c * P ≤ P := by
    rintro c P (rfl | rfl) hP <;> linarith
  have hterm_lb : ∀ c P : ℤ, (c = 1 ∨ c = -1) → 0 ≤ P → -P ≤ c * P := by
    rintro c P (rfl | rfl) hP <;> linarith
  have hneg_exists : c1 = -1 ∨ c2 = -1 ∨ c3 = -1 ∨ c4 = -1 ∨ c5 = -1 ∨ c6 = -1 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨h1, h2, h3, h4, h5, h6⟩
    have e1 : c1 = 1 := hc1.resolve_right h1
    have e2 : c2 = 1 := hc2.resolve_right h2
    have e3 : c3 = 1 := hc3.resolve_right h3
    have e4 : c4 = 1 := hc4.resolve_right h4
    have e5 : c5 = 1 := hc5.resolve_right h5
    have e6 : c6 = 1 := hc6.resolve_right h6
    omega
  have hpos_exists : c1 = 1 ∨ c2 = 1 ∨ c3 = 1 ∨ c4 = 1 ∨ c5 = 1 ∨ c6 = 1 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨h1, h2, h3, h4, h5, h6⟩
    have e1 : c1 = -1 := hc1.resolve_left h1
    have e2 : c2 = -1 := hc2.resolve_left h2
    have e3 : c3 = -1 := hc3.resolve_left h3
    have e4 : c4 = -1 := hc4.resolve_left h4
    have e5 : c5 = -1 := hc5.resolve_left h5
    have e6 : c6 = -1 := hc6.resolve_left h6
    omega
  have u1 := hterm_ub c1 p1 hc1 hp1
  have u2 := hterm_ub c2 p2 hc2 (le_trans hp1 hp2)
  have u3 := hterm_ub c3 p3 hc3 (le_trans hp1 hp3)
  have u4 := hterm_ub c4 p4 hc4 (le_trans hp1 hp4)
  have u5 := hterm_ub c5 p5 hc5 (le_trans hp1 hp5)
  have u6 := hterm_ub c6 p6 hc6 (le_trans hp1 hp6)
  have l1 := hterm_lb c1 p1 hc1 hp1
  have l2 := hterm_lb c2 p2 hc2 (le_trans hp1 hp2)
  have l3 := hterm_lb c3 p3 hc3 (le_trans hp1 hp3)
  have l4 := hterm_lb c4 p4 hc4 (le_trans hp1 hp4)
  have l5 := hterm_lb c5 p5 hc5 (le_trans hp1 hp5)
  have l6 := hterm_lb c6 p6 hc6 (le_trans hp1 hp6)
  rw [abs_le]
  constructor
  · rcases hpos_exists with h | h | h | h | h | h <;> rw [h, one_mul] <;> linarith
  · rcases hneg_exists with h | h | h | h | h | h <;> rw [h, neg_one_mul] <;> linarith

private lemma sorted_cover_corner_bound {a0 a1 a2 b0 b1 b2 : ℤ}
    (ha0 : 0 ≤ a0) (ha01 : a0 ≤ a1) (ha12 : a1 ≤ a2)
    (hb0 : 0 ≤ b0) (hb01 : b0 ≤ b1) (hb12 : b1 ≤ b2)
    {s00 s01 s02 s10 s11 s12 s20 s21 s22 : ℤ}
    (h00 : s00 = 1 ∨ s00 = -1) (h01 : s01 = 1 ∨ s01 = -1) (h02 : s02 = 1 ∨ s02 = -1)
    (h10 : s10 = 1 ∨ s10 = -1) (h11 : s11 = 1 ∨ s11 = -1) (h12 : s12 = 1 ∨ s12 = -1)
    (h20 : s20 = 1 ∨ s20 = -1) (h21 : s21 = 1 ∨ s21 = -1) (h22 : s22 = 1 ∨ s22 = -1) :
    |det9 (s00 * (a0 + b0)) (s01 * (a0 + b1)) (s02 * (a0 + b2))
          (s10 * (a1 + b0)) (s11 * (a1 + b1)) (s12 * (a1 + b2))
          (s20 * (a2 + b0)) (s21 * (a2 + b1)) (s22 * (a2 + b2))| ≤
      4 * ((a0 + b2) * (a1 + b1) * (a2 + b0)) := by
  let P012 := (a0 + b0) * (a1 + b1) * (a2 + b2)
  let P021 := (a0 + b0) * (a1 + b2) * (a2 + b1)
  let P102 := (a0 + b1) * (a1 + b0) * (a2 + b2)
  let P120 := (a0 + b1) * (a1 + b2) * (a2 + b0)
  let P201 := (a0 + b2) * (a1 + b0) * (a2 + b1)
  let P210 := (a0 + b2) * (a1 + b1) * (a2 + b0)
  let c012 := s00 * s11 * s22
  let c021 := -(s00 * s12 * s21)
  let c102 := -(s01 * s10 * s22)
  let c120 := s01 * s12 * s20
  let c201 := s02 * s10 * s21
  let c210 := -(s02 * s11 * s20)
  have hexp :
      det9 (s00 * (a0 + b0)) (s01 * (a0 + b1)) (s02 * (a0 + b2))
           (s10 * (a1 + b0)) (s11 * (a1 + b1)) (s12 * (a1 + b2))
           (s20 * (a2 + b0)) (s21 * (a2 + b1)) (s22 * (a2 + b2)) =
        c012 * P012 + c021 * P021 + c102 * P102 + c120 * P120 + c201 * P201 + c210 * P210 := by
    dsimp only [det9, P012, P021, P102, P120, P201, P210, c012, c021, c102, c120, c201, c210]
    ring
  have hcsum : c012 + c021 + c102 + c120 + c201 + c210 =
      det9 s00 s01 s02 s10 s11 s12 s20 s21 s22 := by
    dsimp only [det9, c012, c021, c102, c120, c201, c210]
    ring
  have hdet4 := abs_det9_pm_one_le_four h00 h01 h02 h10 h11 h12 h20 h21 h22
  have hpm : ∀ u v w : ℤ, (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) → (w = 1 ∨ w = -1) →
      (u * v * w = 1 ∨ u * v * w = -1) := by
    rintro u v w (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> norm_num
  have hc012 : c012 = 1 ∨ c012 = -1 := hpm s00 s11 s22 h00 h11 h22
  have hc021 : c021 = 1 ∨ c021 = -1 := by
    rcases hpm s00 s12 s21 h00 h12 h21 with h | h <;> [right; left] <;> simp [c021, h]
  have hc102 : c102 = 1 ∨ c102 = -1 := by
    rcases hpm s01 s10 s22 h01 h10 h22 with h | h <;> [right; left] <;> simp [c102, h]
  have hc120 : c120 = 1 ∨ c120 = -1 := hpm s01 s12 s20 h01 h12 h20
  have hc201 : c201 = 1 ∨ c201 = -1 := hpm s02 s10 s21 h02 h10 h21
  have hc210 : c210 = 1 ∨ c210 = -1 := by
    rcases hpm s02 s11 s20 h02 h11 h20 with h | h <;> [right; left] <;> simp [c210, h]
  -- Nonnegativity and rearrangement P_σ ≥ P_id via pairwise swap inequality.
  have ha1 : 0 ≤ a1 := by omega
  have ha2 : 0 ≤ a2 := by omega
  have hb1 : 0 ≤ b1 := by omega
  have hb2 : 0 ≤ b2 := by omega
  let x1 := a0
  let x2 := a1 - a0
  let x3 := a2 - a1
  let y1 := b0
  let y2 := b1 - b0
  let y3 := b2 - b1
  have hx1 : 0 ≤ x1 := ha0
  have hx2 : 0 ≤ x2 := by omega
  have hx3 : 0 ≤ x3 := by omega
  have hy1 : 0 ≤ y1 := hb0
  have hy2 : 0 ≤ y2 := by omega
  have hy3 : 0 ≤ y3 := by omega
  have hswap : ∀ u u' v v' : ℤ, u ≤ u' → v ≤ v' → (u + v) * (u' + v') ≤ (u + v') * (u' + v) := by
    intro u u' v v' hu hv
    have hnn : 0 ≤ (u' - u) * (v' - v) := mul_nonneg (by omega) (by omega)
    linarith
  have hP021_ge : P012 ≤ P021 := by
    dsimp only [P012, P021]
    have h1 := mul_le_mul_of_nonneg_left (hswap a1 a2 b1 b2 ha12 hb12) (show 0 ≤ a0 + b0 by omega)
    linarith
  have hP102_ge : P012 ≤ P102 := by
    dsimp only [P012, P102]
    exact mul_le_mul_of_nonneg_right (hswap a0 a1 b0 b1 ha01 hb01) (by omega)
  have hP120_ge : P012 ≤ P120 := by
    have h1 : P102 ≤ P120 := by
      dsimp only [P102, P120]
      have hs := mul_le_mul_of_nonneg_left (hswap a1 a2 b0 b2 ha12 (by omega)) (show 0 ≤ a0 + b1 by omega)
      linarith
    exact le_trans hP102_ge h1
  have hP201_ge : P012 ≤ P201 := by
    have h1 : P021 ≤ P201 := by
      dsimp only [P021, P201]
      have hs := mul_le_mul_of_nonneg_right (hswap a0 a1 b0 b2 ha01 (by omega)) (show 0 ≤ a2 + b1 by omega)
      linarith
    exact le_trans hP021_ge h1
  have hP210_ge : P012 ≤ P210 := by
    have h1 : P120 ≤ P210 := by
      dsimp only [P120, P210]
      exact mul_le_mul_of_nonneg_right (hswap a0 a1 b1 b2 ha01 hb12) (by omega)
    exact le_trans hP120_ge h1
  -- Key 8-term nonnegative polynomial certificate (check L4b).
  have hcert :
      4 * P210 + 2 * P012 - (P012 + P021 + P102 + P120 + P201 + P210) =
        2 * (x1 * x2 * y3 + x1 * x3 * y2 + x2 ^ 2 * y3 + x2 * x3 * y3 +
             x2 * y1 * y3 + x3 * y1 * y2 + x3 * y2 ^ 2 + x3 * y2 * y3) := by
    dsimp only [P012, P021, P102, P120, P201, P210, x1, x2, x3, y1, y2, y3]
    ring
  have hkey : P012 + P021 + P102 + P120 + P201 + P210 - 2 * P012 ≤ 4 * P210 := by
    have hnn : 0 ≤ 2 * (x1 * x2 * y3 + x1 * x3 * y2 + x2 ^ 2 * y3 + x2 * x3 * y3 +
        x2 * y1 * y3 + x3 * y1 * y2 + x3 * y2 ^ 2 + x3 * y2 * y3) := by positivity
    linarith only [hcert, hnn]
  -- Bound |det| ≤ (∑ P_σ) - 2 * P_id because c_σ cannot all have the same sign.
  have hP012_nn : 0 ≤ P012 := by dsimp only [P012]; positivity
  have hcomb : |c012 * P012 + c021 * P021 + c102 * P102 + c120 * P120 + c201 * P201 + c210 * P210| ≤
      P012 + P021 + P102 + P120 + P201 + P210 - 2 * P012 :=
    signed_sum_six_le hc012 hc021 hc102 hc120 hc201 hc210
      (by rw [hcsum]; exact (abs_le.mp hdet4).2)
      (by rw [hcsum]; exact (abs_le.mp hdet4).1)
      hP012_nn hP021_ge hP102_ge hP120_ge hP201_ge hP210_ge
  rw [hexp]
  exact le_trans hcomb hkey

/-- **Lemma 5 (Assignment-weight determinant bound)**: for every integer `3 × 3` matrix `V`,
`|det V| ≤ 4 * p * q * r` where `(p, q, r)` is the balanced split of `assignWeight V`. -/
theorem assignWeight_det_bound (V : Matrix (Fin 3) (Fin 3) ℤ) {p q r : ℤ}
    (hsplit : IsBalancedSplit (assignWeight V) p q r) :
    |V.det| ≤ 4 * (p * q * r) := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := fun k j => |V k j|
  have hA_nn : ∀ k j : Fin 3, 0 ≤ A k j := fun k j => abs_nonneg (V k j)
  have hwA : assignWeight A = assignWeight V := by
    unfold assignWeight permWeight A
    congr 1; funext σ; refine Finset.sum_congr rfl fun k _ => abs_abs (V k (σ k))
  rcases egervary_cover_3x3 A hA_nn with ⟨α, β, hα, hβ, hle, hsum⟩
  rw [hwA] at hsum
  rcases exists_sort_perm α with ⟨π₁, hα01, hα12⟩
  rcases exists_sort_perm β with ⟨π₂, hβ01, hβ12⟩
  let V' : Matrix (Fin 3) (Fin 3) ℤ := fun k j => V (π₁ k) (π₂ j)
  have hdet_eq : |V'.det| = |V.det| := by
    have hsub : V' = (V.submatrix π₁ id).submatrix id π₂ := rfl
    rw [hsub, Matrix.det_permute', Matrix.det_permute, abs_mul, abs_mul]
    have hs1 : |(Equiv.Perm.sign π₁ : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π₁) with h | h <;> simp [h]
    have hs2 : |(Equiv.Perm.sign π₂ : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π₂) with h | h <;> simp [h]
    simp [hs1, hs2]
  let a0 := α (π₁ 0); let a1 := α (π₁ 1); let a2 := α (π₁ 2)
  let b0 := β (π₂ 0); let b1 := β (π₂ 1); let b2 := β (π₂ 2)
  have hV'_bound : |V'.det| ≤ 4 * ((a0 + b2) * (a1 + b1) * (a2 + b0)) := by
    rw [det_eq_det9]
    refine det9_box_le_corners
      (add_nonneg (hα (π₁ 0)) (hβ (π₂ 0))) (add_nonneg (hα (π₁ 0)) (hβ (π₂ 1))) (add_nonneg (hα (π₁ 0)) (hβ (π₂ 2)))
      (add_nonneg (hα (π₁ 1)) (hβ (π₂ 0))) (add_nonneg (hα (π₁ 1)) (hβ (π₂ 1))) (add_nonneg (hα (π₁ 1)) (hβ (π₂ 2)))
      (add_nonneg (hα (π₁ 2)) (hβ (π₂ 0))) (add_nonneg (hα (π₁ 2)) (hβ (π₂ 1))) (add_nonneg (hα (π₁ 2)) (hβ (π₂ 2)))
      (hle (π₁ 0) (π₂ 0)) (hle (π₁ 0) (π₂ 1)) (hle (π₁ 0) (π₂ 2))
      (hle (π₁ 1) (π₂ 0)) (hle (π₁ 1) (π₂ 1)) (hle (π₁ 1) (π₂ 2))
      (hle (π₁ 2) (π₂ 0)) (hle (π₁ 2) (π₂ 1)) (hle (π₁ 2) (π₂ 2)) ?_
    intro s00 s01 s02 s10 s11 s12 s20 s21 s22 h00 h01 h02 h10 h11 h12 h20 h21 h22
    exact sorted_cover_corner_bound (hα (π₁ 0)) hα01 hα12 (hβ (π₂ 0)) hβ01 hβ12
      h00 h01 h02 h10 h11 h12 h20 h21 h22
  have hsum_ab : (a0 + b2) + (a1 + b1) + (a2 + b0) = assignWeight V := by
    have h1 : a0 + a1 + a2 = ∑ k : Fin 3, α k := by
      have := Equiv.sum_comp π₁ α
      simpa [Fin.sum_univ_three, a0, a1, a2] using this
    have h2 : b0 + b1 + b2 = ∑ j : Fin 3, β j := by
      have := Equiv.sum_comp π₂ β
      simpa [Fin.sum_univ_three, b0, b1, b2] using this
    linarith
  have hprod_le : (a0 + b2) * (a1 + b1) * (a2 + b0) ≤ p * q * r :=
    smoothing_product_bound
      (add_nonneg (hα (π₁ 0)) (hβ (π₂ 2)))
      (add_nonneg (hα (π₁ 1)) (hβ (π₂ 1)))
      (add_nonneg (hα (π₁ 2)) (hβ (π₂ 0)))
      hsum_ab hsplit
  linarith

/-! ## Main Theorem, Part 3: Upper Displacement Regime (`3n ≤ s ≤ 6n - 3`) -/

/-- **Main Theorem, Part 3 (Upper displacement regime `3n ≤ s ≤ 6n - 3`)**: if
`3n ≤ s(P) ≤ 6n - 3` and `(a, b, c)` is the balanced split of `s(P) - 3n`, then
`6 Vol(P) ≤ (n - a)(n - b)(n - c)`. -/
theorem upper_regime_bound {n : ℤ} (hn : 1 ≤ n)
    (P : Fin 4 → Fin 3 → ℤ) (hP : InCubeGrid n P)
    {a b c : ℤ} (hsplit : IsBalancedSplit (displacement n P - 3 * n) a b c)
    (_hs_lo : 3 * n ≤ displacement n P) (hs_hi : displacement n P ≤ 6 * n - 3) :
    sixVolume P ≤ (n - a) * (n - b) * (n - c) := by
  rcases hadamard_reduction hn P hP with ⟨hdet, hs, _⟩
  have hm_le : displacement n P - 3 * n ≤ 3 * n := by omega
  have hcomp := balancedSplit_complement hm_le hsplit
  have hw_eq : assignWeight (hadamardMatrix P) = 3 * n - (displacement n P - 3 * n) := by omega
  rw [← hw_eq] at hcomp
  have hbd := assignWeight_det_bound (hadamardMatrix P) hcomp
  have heq : (n - c) * (n - b) * (n - a) = (n - a) * (n - b) * (n - c) := by ring
  linarith

end LatticeTetrahedraDisplacement
