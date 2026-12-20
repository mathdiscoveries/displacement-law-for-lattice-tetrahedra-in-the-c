/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LatticeTetrahedraDisplacement.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced 3-Part Integer Splits and Smoothing (`Smoothing.lean`)

Proves existence and uniqueness of the balanced 3-part integer split (`balancedSplit_exists_unique`),
the discrete smoothing product maximum (`smoothing_product_bound`, Lemma 2), its complementary
form `(n - e₀)(n - e₁)(n - e₂) ≤ (n - a)(n - b)(n - c)`, and agreement of the lower and upper
regime bounds at `s = 3n` (`boundary_formulas_agree`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace LatticeTetrahedraDisplacement

/-- Uniqueness of the balanced 3-part integer split of `m`. -/
theorem balancedSplit_unique {m a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (h₁ : IsBalancedSplit m a₁ b₁ c₁) (h₂ : IsBalancedSplit m a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  rcases h₁ with ⟨_, hsum₁, hab₁, hbc₁, hca₁⟩
  rcases h₂ with ⟨_, hsum₂, hab₂, hbc₂, hca₂⟩
  omega

/-- Every integer `m ≥ 0` admits a unique balanced 3-part integer split `(a, b, c)`. -/
theorem balancedSplit_exists_unique (m : ℤ) (hm : 0 ≤ m) :
    ∃ a b c : ℤ, IsBalancedSplit m a b c ∧
      ∀ a' b' c' : ℤ, IsBalancedSplit m a' b' c' → a' = a ∧ b' = b ∧ c' = c := by
  refine ⟨m / 3, (m + 1) / 3, (m + 2) / 3, ?_, ?_⟩
  · refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · intro a' b' c' h'
    exact balancedSplit_unique h' ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma smoothing_sorted_aux :
    ∀ k : ℕ, ∀ x y z w p q r : ℤ,
      0 ≤ x → x ≤ y → y ≤ z →
      x + y + z = w →
      IsBalancedSplit w p q r →
      (x * x + y * y + z * z).toNat ≤ k →
      x * y * z ≤ p * q * r := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x y z w p q r hx hxy hyz hsum hsplit hle
    by_cases hbal : z ≤ x + 1
    · have hxyz : IsBalancedSplit w x y z := ⟨hx, hsum, hxy, hyz, hbal⟩
      rcases balancedSplit_unique hxyz hsplit with ⟨rfl, rfl, rfl⟩
      exact le_rfl
    · have hgap : x + 2 ≤ z := by omega
      have hprod : x * y * z ≤ (x + 1) * y * (z - 1) := by
        have hy0 : 0 ≤ y := by omega
        nlinarith
      have hss : (x + 1) * (x + 1) + y * y + (z - 1) * (z - 1) < x * x + y * y + z * z := by
        nlinarith
      have hss_nonneg : 0 ≤ (x + 1) * (x + 1) + y * y + (z - 1) * (z - 1) := by nlinarith
      have hlt : ((x + 1) * (x + 1) + y * y + (z - 1) * (z - 1)).toNat < k := by omega
      -- Sort the three nonnegative integers (x + 1), y, (z - 1)
      have hx1 : 0 ≤ x + 1 := by omega
      have hy0 : 0 ≤ y := by omega
      have hz1 : 0 ≤ z - 1 := by omega
      have hsum' : (x + 1) + y + (z - 1) = w := by omega
      by_cases h1 : x + 1 ≤ y
      · by_cases h2 : y ≤ z - 1
        · have hrec := ih _ hlt (x + 1) y (z - 1) w p q r hx1 h1 h2 hsum' hsplit le_rfl
          exact le_trans hprod hrec
        · by_cases h3 : x + 1 ≤ z - 1
          · have hss' : ((x + 1) * (x + 1) + (z - 1) * (z - 1) + y * y).toNat < k := by omega
            have hrec := ih _ hss' (x + 1) (z - 1) y w p q r hx1 h3 (by omega) (by omega) hsplit le_rfl
            have heq : (x + 1) * y * (z - 1) = (x + 1) * (z - 1) * y := by ring
            linarith
          · have hss' : ((z - 1) * (z - 1) + (x + 1) * (x + 1) + y * y).toNat < k := by omega
            have hrec := ih _ hss' (z - 1) (x + 1) y w p q r hz1 (by omega) h1 (by omega) hsplit le_rfl
            have heq : (x + 1) * y * (z - 1) = (z - 1) * (x + 1) * y := by ring
            linarith
      · by_cases h2 : x + 1 ≤ z - 1
        · have hss' : (y * y + (x + 1) * (x + 1) + (z - 1) * (z - 1)).toNat < k := by omega
          have hrec := ih _ hss' y (x + 1) (z - 1) w p q r hy0 (by omega) h2 (by omega) hsplit le_rfl
          have heq : (x + 1) * y * (z - 1) = y * (x + 1) * (z - 1) := by ring
          linarith
        · by_cases h3 : y ≤ z - 1
          · have hss' : (y * y + (z - 1) * (z - 1) + (x + 1) * (x + 1)).toNat < k := by omega
            have hrec := ih _ hss' y (z - 1) (x + 1) w p q r hy0 h3 (by omega) (by omega) hsplit le_rfl
            have heq : (x + 1) * y * (z - 1) = y * (z - 1) * (x + 1) := by ring
            linarith
          · have hss' : ((z - 1) * (z - 1) + y * y + (x + 1) * (x + 1)).toNat < k := by omega
            have hrec := ih _ hss' (z - 1) y (x + 1) w p q r hz1 (by omega) (by omega) (by omega) hsplit le_rfl
            have heq : (x + 1) * y * (z - 1) = (z - 1) * y * (x + 1) := by ring
            linarith

/-- **Lemma 2 (Balanced-product smoothing)**: among nonnegative integer triples `(f₀, f₁, f₂)`
summing to `w`, the product `f₀ * f₁ * f₂` is maximized by the balanced split `(p, q, r)` of `w`. -/
theorem smoothing_product_bound {f₀ f₁ f₂ w p q r : ℤ}
    (hf₀ : 0 ≤ f₀) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂)
    (hsum : f₀ + f₁ + f₂ = w) (hsplit : IsBalancedSplit w p q r) :
    f₀ * f₁ * f₂ ≤ p * q * r := by
  by_cases h01 : f₀ ≤ f₁
  · by_cases h12 : f₁ ≤ f₂
    · exact smoothing_sorted_aux _ f₀ f₁ f₂ w p q r hf₀ h01 h12 hsum hsplit le_rfl
    · by_cases h02 : f₀ ≤ f₂
      · have h := smoothing_sorted_aux _ f₀ f₂ f₁ w p q r hf₀ h02 (by omega) (by omega) hsplit le_rfl
        have : f₀ * f₁ * f₂ = f₀ * f₂ * f₁ := by ring
        linarith
      · have h := smoothing_sorted_aux _ f₂ f₀ f₁ w p q r hf₂ (by omega) h01 (by omega) hsplit le_rfl
        have : f₀ * f₁ * f₂ = f₂ * f₀ * f₁ := by ring
        linarith
  · by_cases h02 : f₀ ≤ f₂
    · have h := smoothing_sorted_aux _ f₁ f₀ f₂ w p q r hf₁ (by omega) h02 (by omega) hsplit le_rfl
      have : f₀ * f₁ * f₂ = f₁ * f₀ * f₂ := by ring
      linarith
    · by_cases h12 : f₁ ≤ f₂
      · have h := smoothing_sorted_aux _ f₁ f₂ f₀ w p q r hf₁ h12 (by omega) (by omega) hsplit le_rfl
        have : f₀ * f₁ * f₂ = f₁ * f₂ * f₀ := by ring
        linarith
      · have h := smoothing_sorted_aux _ f₂ f₁ f₀ w p q r hf₂ (by omega) (by omega) (by omega) hsplit le_rfl
        have : f₀ * f₁ * f₂ = f₂ * f₁ * f₀ := by ring
        linarith

/-- Complement of a balanced split: if `(a, b, c)` is the balanced split of `m ≤ 3n`, then
`(n - c, n - b, n - a)` is the balanced split of `3n - m`. -/
theorem balancedSplit_complement {n m a b c : ℤ}
    (hm : m ≤ 3 * n) (hsplit : IsBalancedSplit m a b c) :
    IsBalancedSplit (3 * n - m) (n - c) (n - b) (n - a) := by
  rcases hsplit with ⟨ha0, hsum, hab, hbc, hca⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Complementary smoothing bound: for `0 ≤ e₀, e₁, e₂ ≤ n` with sum `m ≤ 3n` and balanced
split `(a, b, c)` of `m`, `(n - e₀)(n - e₁)(n - e₂) ≤ (n - a)(n - b)(n - c)`. -/
theorem smoothing_complement_bound {n e₀ e₁ e₂ m a b c : ℤ}
    (he₀ : e₀ ≤ n) (he₁ : e₁ ≤ n) (he₂ : e₂ ≤ n)
    (hsum : e₀ + e₁ + e₂ = m) (hm : m ≤ 3 * n) (hsplit : IsBalancedSplit m a b c) :
    (n - e₀) * (n - e₁) * (n - e₂) ≤ (n - a) * (n - b) * (n - c) := by
  have hcomp := balancedSplit_complement hm hsplit
  have h := smoothing_product_bound (f₀ := n - e₀) (f₁ := n - e₁) (f₂ := n - e₂)
    (by omega) (by omega) (by omega) (by omega) hcomp
  have : (n - c) * (n - b) * (n - a) = (n - a) * (n - b) * (n - c) := by ring
  linarith

/-- **Main Theorem, Part 4c (Boundary agreement at `s = 3n`)**: at `s = 3n`, both regime
formulas evaluate to `n³`. -/
theorem boundary_formulas_agree {n a₁ b₁ c₁ a₂ b₂ c₂ : ℤ} (hn : 1 ≤ n)
    (h₁ : IsBalancedSplit (3 * n) a₁ b₁ c₁) (h₂ : IsBalancedSplit 0 a₂ b₂ c₂) :
    n ^ 3 + (n - a₁) * (n - b₁) * (n - c₁) = n ^ 3 ∧
      (n - a₂) * (n - b₂) * (n - c₂) = n ^ 3 := by
  have h1' : IsBalancedSplit (3 * n) n n n := ⟨by omega, by omega, le_rfl, le_rfl, by omega⟩
  have h2' : IsBalancedSplit 0 0 0 0 := ⟨le_rfl, by omega, le_rfl, le_rfl, by omega⟩
  rcases balancedSplit_unique h₁ h1' with ⟨rfl, rfl, rfl⟩
  rcases balancedSplit_unique h₂ h2' with ⟨rfl, rfl, rfl⟩
  constructor <;> ring

end LatticeTetrahedraDisplacement
