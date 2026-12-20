# Displacement Law for Lattice Tetrahedra in the Cube: Balanced-Product Maxima

Unconditional pure-kernel Lean 4 (`v4.35.0`, targeted Mathlib imports) formalization
packaged for the Palomar Registry. It proves the exact balanced-product maximum
of `6 * Vol(P)` as a function of the minimum taxicab displacement `s(P)` from the
two inscribed regular tetrahedra `T₀, T₁` in `{0, ..., n}³` for every `n ≥ 1`.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion destination:** https://mathdiscoveries.org/results/displacement-law-for-lattice-tetrahedra-in-the-c
- **License:** Apache-2.0

## Main Results (`Challenge.lean`, 13 compared theorems)

Six core theorem parts (`comparator-roles.json` role `core`):

- `LatticeTetrahedraDisplacement.nondegenerate_displacement_le` (**Part 1**): every non-degenerate lattice tetrahedron `P ∈ {0, ..., n}³` (`n ≥ 1`, `D(P) > 0`) satisfies `s(P) ≤ 6n - 3`.
- `LatticeTetrahedraDisplacement.lower_regime_bound` (**Part 2**): for `s(P) ≤ 3n` with balanced split `(a, b, c)` of `s(P)`, `D(P) ≤ n³ + (n - a)(n - b)(n - c)`.
- `LatticeTetrahedraDisplacement.upper_regime_bound` (**Part 3**): for `3n ≤ s(P) ≤ 6n - 3` with balanced split `(a, b, c)` of `s(P) - 3n`, `D(P) ≤ (n - a)(n - b)(n - c)`.
- `LatticeTetrahedraDisplacement.lower_regime_attained` (**Part 4a**): for every `n ≥ 1` and `0 ≤ s ≤ 3n`, four distinct grid points attain `s(P) = s` and `D(P) = n³ + (n - a)(n - b)(n - c)`.
- `LatticeTetrahedraDisplacement.upper_regime_attained` (**Part 4b**): for every `n ≥ 1` and `3n ≤ s ≤ 6n - 3`, four distinct grid points attain `s(P) = s` and `D(P) = (n - a)(n - b)(n - c)`.
- `LatticeTetrahedraDisplacement.boundary_formulas_agree` (**Part 4c**): at `s = 3n`, both regime formulas evaluate to `n³`.

Seven self-contained structural lemmas (`comparator-roles.json` role `aux`):

- `LatticeTetrahedraDisplacement.balancedSplit_exists_unique`: existence and uniqueness of the balanced 3-part integer split.
- `LatticeTetrahedraDisplacement.hadamard_reduction` (**Lemma 1**): `4 * D(P) = |det V|`, `s(P) = 6n - w(V)`, and row membership of `V` in `RD_n`.
- `LatticeTetrahedraDisplacement.smoothing_product_bound` (**Lemma 2**): balanced-split product maximality.
- `LatticeTetrahedraDisplacement.dominant_diagonal_det_bound` (**Lemma 3**): dominant-diagonal determinant bound.
- `LatticeTetrahedraDisplacement.egervary_cover_3x3`: self-contained 3×3 Egerváry cover theorem (zero external hypotheses).
- `LatticeTetrahedraDisplacement.assignWeight_det_bound` (**Lemma 5**): `|det V| ≤ 4 * P₃(w(V))` for every 3×3 integer matrix `V`.
- `LatticeTetrahedraDisplacement.rhombic_dodecahedron_no_matching_det_bound` (**Lemma 4 + Hall case (b)**): `|det V| ≤ 4 n³` when rows lie in `RD_n` and no permutation matches three entries of magnitude `≥ n` (`|V[k][σ(k)]| ≥ n`).

## Definition Domain Conventions

- All coordinates, volumes (`D(P) = |det [1 | P]|`), displacements (`s(P)`), Hadamard entries (`V[k][p]`), assignment weights (`w(V)`), and balanced splits (`IsBalancedSplit m a b c`) live in `ℤ` rather than `ℕ`, avoiding truncating-subtraction or Euclidean-division artifacts.
- `InCubeGrid n P` restricts every point `P i` (`i : Fin 4`) to `{0, ..., n}³`. Upper bounds apply to all 4-tuples in `{0, ..., n}³` (coincident tuples have `sixVolume P = 0`), while both sharpness theorems (`lower_regime_attained`, `upper_regime_attained`) additionally prove `Function.Injective P` (four distinct vertices).
- `displacement n P` and `assignWeight V` use `Finset.inf'` / `Finset.sup'` over `Finset.univ_nonempty` on finite types (`Bool × Equiv.Perm (Fin 4)` and `Equiv.Perm (Fin 3)`), with no default or sentinel values.

## Files

- `Challenge.lean`: tactic-free public definitions (12 definitions) and all 13 compared theorem stubs (`sorry` placeholders for Palomar Comparator).
- `Solution.lean`: re-exports `LatticeTetrahedraDisplacement` matching all 13 compared theorems in `comparator.json`.
- `LatticeTetrahedraDisplacement.lean`: root barrel re-exporting all proof modules.
- `LatticeTetrahedraDisplacement/Defs.lean`: the 12 public definitions.
- `LatticeTetrahedraDisplacement/Smoothing.lean`: balanced splits, Lemma 2 smoothing, and boundary agreement.
- `LatticeTetrahedraDisplacement/Hadamard.lean`: Lemma 1 Hadamard reduction and Part 1 non-degeneracy ceiling.
- `LatticeTetrahedraDisplacement/HallAndEgervary.lean`: 3×3 Hall's theorem, 3×3 Egerváry cover, Lemma 5, and Part 3 upper regime.
- `LatticeTetrahedraDisplacement/DominantAndRD.lean`: Lemma 3 dominant diagonal, Lemma 4 and `RD_n` convexity over `ℚ`, and Part 2 lower regime.
- `LatticeTetrahedraDisplacement/Witnesses.lean`: explicit four-distinct-point sharpness constructions for Parts 4a and 4b.
- `LatticeTetrahedraDisplacement/Verify.lean`: kernel `#print axioms` harness with 26 direct queries covering the 13 compared theorems and 13 explicitly listed supporting declarations across `Smoothing`, `Hadamard`, `HallAndEgervary`, `DominantAndRD`, and `Witnesses` (`Defs` declarations are checked transitively; unlisted public definitions such as `upperWitness` and `Sanity.lean` are not directly queried).
- `LatticeTetrahedraDisplacement/Sanity.lean`: 24 affirmative/negative tests covering all 12 public definitions plus 13 hypothesis-satisfiability witnesses covering all 13 compared theorems (37 theorems total).
- `LatticeTetrahedraDisplacement/BARRIERS.md`: records zero outside-Lean barriers (100% pure-kernel Lean 4 coverage).

## Build and Check

```bash
lake exe cache get
lake build
lake env lean LatticeTetrahedraDisplacement/Verify.lean
lake build LatticeTetrahedraDisplacement.Sanity
```

`lake build` compiles the default Lake targets (`LatticeTetrahedraDisplacement`, `Challenge`, and `Solution`). `Verify.lean` runs 26 direct kernel `#print axioms` queries over the 13 compared theorems and 13 explicitly listed supporting declarations (checking `Defs` transitively; omitting unlisted public definitions such as `upperWitness`), confirming only Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` outside `Challenge.lean` and zero `native_decide`. Independent `Challenge`/`Solution` equivalence checking runs via Palomar Comparator after submission.

## Prior Work

- M. Hudelson, V. Klee, and D. Larman, [Largest j-simplices in d-cubes: some relatives of the Hadamard maximum determinant problem](https://doi.org/10.1016/0024-3795(95)00541-2), *Linear Algebra Appl.* 241–243 (1996), 519–598 (Zbl 0861.15004; verified from zbMATH review, full article not read) — solves the unconstrained maximum (`s = 0` endpoint `D = 2n³`).
- OEIS Foundation Inc., [A103656](https://oeis.org/A103656) (number of lattice tetrahedra in `{0,...,n}³`), [A103657](https://oeis.org/A103657) (distinct volumes of lattice tetrahedra in `{0,...,n}³`), and [A366158](https://oeis.org/A366158) (distinct determinants of 3×3 matrices with entries in `{0,...,n}`).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
