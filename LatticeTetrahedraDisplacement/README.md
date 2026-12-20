# `LatticeTetrahedraDisplacement`: Library Notes

Unconditional pure-kernel Lean 4 (`v4.35.0`, targeted Mathlib imports) formalization of the
displacement law for lattice tetrahedra in `{0, ..., n}³` for every `n ≥ 1`.

## Proof Architecture

1. **`Defs.lean`**: Defines `InCubeGrid`, `regularTet`, `transportCost`, `displacement`, `augMatrix`, `sixVolume`, `IsBalancedSplit`, `hadamardSign`, `hadamardMatrix`, `permWeight`, `assignWeight`, and `InRhombicDodecahedronRows` directly over `ℤ` and `Fin`.
2. **`Smoothing.lean`**: Proves `balancedSplit_exists_unique`, discrete smoothing `smoothing_product_bound` (Lemma 2) by strong induction on sum of squares `f₀² + f₁² + f₂²`, its complementary form `smoothing_complement_bound`, and `boundary_formulas_agree` at `s = 3n`.
3. **`Hadamard.lean`**: Proves the exact determinant identity `det (hadamardMatrix P) = -4 * det (augMatrix P)` (Lemma 1a), the explicit 48-element bijection between `Bool × S₄` and `S₃ × Bool³` giving `displacement n P = 6n - assignWeight (hadamardMatrix P)` (Lemma 1b), rhombic dodecahedron row membership `InRhombicDodecahedronRows` (Lemma 1c), and Part 1 (`nondegenerate_displacement_le`).
4. **`HallAndEgervary.lean`**: Proves 3×3 Hall's theorem (`hall_3x3`), the 3×3 Egerváry cover theorem (`egervary_cover_3x3`) by pure integer Hungarian dual descent, single-variable affine box corner reduction (`abs_affine_le_of_endpoints` / `det9_box_le_corners`), `|det S| ≤ 4` for 3×3 `±1` matrices (`abs_det9_pm_one_le_four`), Lemma 5 (`assignWeight_det_bound`) via the explicit 8-term nonnegative polynomial certificate, and Part 3 (`upper_regime_bound`).
5. **`DominantAndRD.lean`**: Proves Lemma 3 (`dominant_diagonal_det_bound`) by sign normalization and 6-entry affine corner reduction, Lemma 4 and the explicit convex decomposition of every `RD_n` row into cube vertices and allowed apexes over `ℚ` (`rhombic_dodecahedron_no_matching_det_bound`), and Part 2 (`lower_regime_bound`).
6. **`Witnesses.lean`**: Proves exact attainment with four distinct grid points (`Function.Injective P`) across all `0 ≤ s ≤ 3n` (`lower_regime_attained`) and all `3n ≤ s ≤ 6n - 3` (`upper_regime_attained`).
7. **`Sanity.lean` and `Verify.lean`**: 24 affirmative/negative definition tests + 13 hypothesis-satisfiability witnesses (`Sanity.lean`), and 26 direct kernel `#print axioms` queries over the 13 compared theorems and 13 explicitly listed supporting declarations (`Verify.lean`, checking `Defs` transitively and omitting unlisted public definitions such as `upperWitness`).

## Trust Boundary

All 13 compared declarations (5 core main theorems + 8 supporting statements: the `s = 3n` boundary identity and 7 structural lemmas) are proved unconditionally in pure-kernel Lean 4 with zero `sorry` outside `Challenge.lean`, zero `native_decide`, zero external hypotheses, and Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
