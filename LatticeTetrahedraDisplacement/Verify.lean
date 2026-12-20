/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LatticeTetrahedraDisplacement

/-!
# Verification Harness for `LatticeTetrahedraDisplacement`

Prints the axiom dependencies of 26 explicitly listed public declarations in
`LatticeTetrahedraDisplacement`: 13 compared theorems and 13 explicitly listed
supporting declarations across `Smoothing`, `Hadamard`, `HallAndEgervary`,
`DominantAndRD`, and `Witnesses` (declarations in `Defs` are checked transitively
through those queries, while unlisted public definitions such as `upperWitness`
and the 37 `Sanity.lean` tests and witnesses are not directly queried here).
Only Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) are
permitted — zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms.

Generated and checked by AI systems.
-/

-- Compared structural lemmas (7)
#check @LatticeTetrahedraDisplacement.balancedSplit_exists_unique
#print axioms LatticeTetrahedraDisplacement.balancedSplit_exists_unique
#check @LatticeTetrahedraDisplacement.hadamard_reduction
#print axioms LatticeTetrahedraDisplacement.hadamard_reduction
#check @LatticeTetrahedraDisplacement.smoothing_product_bound
#print axioms LatticeTetrahedraDisplacement.smoothing_product_bound
#check @LatticeTetrahedraDisplacement.dominant_diagonal_det_bound
#print axioms LatticeTetrahedraDisplacement.dominant_diagonal_det_bound
#check @LatticeTetrahedraDisplacement.egervary_cover_3x3
#print axioms LatticeTetrahedraDisplacement.egervary_cover_3x3
#check @LatticeTetrahedraDisplacement.assignWeight_det_bound
#print axioms LatticeTetrahedraDisplacement.assignWeight_det_bound
#check @LatticeTetrahedraDisplacement.rhombic_dodecahedron_no_matching_det_bound
#print axioms LatticeTetrahedraDisplacement.rhombic_dodecahedron_no_matching_det_bound

-- Compared main theorems (6)
#check @LatticeTetrahedraDisplacement.nondegenerate_displacement_le
#print axioms LatticeTetrahedraDisplacement.nondegenerate_displacement_le
#check @LatticeTetrahedraDisplacement.lower_regime_bound
#print axioms LatticeTetrahedraDisplacement.lower_regime_bound
#check @LatticeTetrahedraDisplacement.upper_regime_bound
#print axioms LatticeTetrahedraDisplacement.upper_regime_bound
#check @LatticeTetrahedraDisplacement.lower_regime_attained
#print axioms LatticeTetrahedraDisplacement.lower_regime_attained
#check @LatticeTetrahedraDisplacement.upper_regime_attained
#print axioms LatticeTetrahedraDisplacement.upper_regime_attained
#check @LatticeTetrahedraDisplacement.boundary_formulas_agree
#print axioms LatticeTetrahedraDisplacement.boundary_formulas_agree

-- Public supporting theorems and definitions (13)
#check @LatticeTetrahedraDisplacement.balancedSplit_unique
#print axioms LatticeTetrahedraDisplacement.balancedSplit_unique
#check @LatticeTetrahedraDisplacement.balancedSplit_complement
#print axioms LatticeTetrahedraDisplacement.balancedSplit_complement
#check @LatticeTetrahedraDisplacement.smoothing_complement_bound
#print axioms LatticeTetrahedraDisplacement.smoothing_complement_bound
#check @LatticeTetrahedraDisplacement.hadamardMatrix_det_eq
#print axioms LatticeTetrahedraDisplacement.hadamardMatrix_det_eq
#check @LatticeTetrahedraDisplacement.four_mul_sixVolume_eq
#print axioms LatticeTetrahedraDisplacement.four_mul_sixVolume_eq
#check @LatticeTetrahedraDisplacement.displacement_eq_six_mul_sub_assignWeight
#print axioms LatticeTetrahedraDisplacement.displacement_eq_six_mul_sub_assignWeight
#check @LatticeTetrahedraDisplacement.hadamardMatrix_inRhombicDodecahedronRows
#print axioms LatticeTetrahedraDisplacement.hadamardMatrix_inRhombicDodecahedronRows
#check @LatticeTetrahedraDisplacement.assignWeight_ge_three_of_det_ne_zero
#print axioms LatticeTetrahedraDisplacement.assignWeight_ge_three_of_det_ne_zero
#check @LatticeTetrahedraDisplacement.hall_3x3
#print axioms LatticeTetrahedraDisplacement.hall_3x3
#check @LatticeTetrahedraDisplacement.abs_affine_le_of_endpoints
#print axioms LatticeTetrahedraDisplacement.abs_affine_le_of_endpoints
#check @LatticeTetrahedraDisplacement.det_eq_det9
#print axioms LatticeTetrahedraDisplacement.det_eq_det9
#check @LatticeTetrahedraDisplacement.abs_det9_pm_one_le_four
#print axioms LatticeTetrahedraDisplacement.abs_det9_pm_one_le_four
#check @LatticeTetrahedraDisplacement.lowerWitness
#print axioms LatticeTetrahedraDisplacement.lowerWitness
