# Outside-Lean Barriers (`LatticeTetrahedraDisplacement`)

**Outside-Lean barrier count: 0.**

All 13 compared claims (6 core theorem parts + 7 compared structural lemmas, including the 3×3 Egerváry cover theorem `egervary_cover_3x3` and the rhombic-dodecahedron determinant bound `rhombic_dodecahedron_no_matching_det_bound`) are proved 100% unconditionally inside the Lean 4 kernel (`v4.35.0`) with zero external hypotheses, zero unproved axioms, zero `sorry` outside `Challenge.lean` Comparator stubs, and zero `native_decide`. Outside the 13 compared claims, the library also proves and axiom-checks the standalone 3×3 Hall marriage dichotomy (`hall_3x3`, used in `rhombic_dodecahedron_no_matching_det_bound` and `egervary_cover_3x3`) as a supporting theorem.
