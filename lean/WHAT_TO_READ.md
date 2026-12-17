# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), parts of the paper *The relative elliptic Lehmer problem over the full torsion field at exponent one up to epsilon*. It proves the paper's two deductions in Section 7: Theorem B's bound (11) from the intermediate inequalities (7), (8), (9) and (10) with the size bounds of Sections 5.3 and 6.1 (Section 7.1), and Theorem A from the bound (11) at finitely many primes (Section 7.2). It also proves Lemma 4.1 from the coordinate description of Section 3.1, the global inequality (8) on the multiplicative group, and elementary, combinatorial and algebraic steps of Sections 1–7.

Theorems A and B themselves are not formalized. Their inputs rest on the Néron–Tate height, higher (upper-numbered) ramification groups and the Herbrand function, the formal group of an elliptic curve at a supersingular place, Serre's mod-p surjectivity theorem, local class field theory and the discrepancy bound of Baker and Petsche [BP, Section 4.2, Theorem 8, (32)]. Mathlib provides the Weil height of algebraic numbers and a naive height on points of Weierstrass curves, inertia subgroups and abstract formal group laws, but not these objects.

The deductions take their inputs as explicit hypotheses, in the definitions `DeepInput` and `ShallowInput`. These record numerical consequences only: the sizes, height bounds and contact sums of the point sets of Sections 5.3 and 6. The construction of those point sets, the local estimates of Sections 2–6, the good-place normalization behind (8), and the application of Theorems A and B to the actual groups E and 𝔾_m are not formalized. The bound (6) is proved from the per-entry depth bound after removal of the local origin, which is itself taken as a hypothesis.

No cited result is assumed as an axiom. The Lean files contain no axioms of their own, and no computer check is taken as given.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv), each with its Lean theorem or the reason it is outside the formalization. The statements are in [RelEllLehmer/Paper/Statements.lean](RelEllLehmer/Paper/Statements.lean), the definitions in [RelEllLehmer/Defs.lean](RelEllLehmer/Defs.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## Proved

Theorems A and B as implications (Section 7):

- `thmB_of_inputs` (Section 7.1, (11)): for fixed data — a prime p ≥ 5, integers b, s, l ≥ 1 and constants δ, C, C₁, C₂ > 0 — there are constants c′, C′ > 0 such that every point whose relative degree D ≥ 1, minimal level n ≥ s and height h ≥ 0 satisfy the deep-case and shallow-case inputs has h ≥ c′ / (D p^{8 v_p(D)}) · exp(−C′ √(log 3D) · log log 9D). The constants do not depend on the point.
- `thmA_of_thmB` (Section 7.2): if the bound of Theorem B holds at each prime of a finite set of more than 16/ε primes, then h ≥ c₀ D^{−1−ε} for one constant c₀ > 0.
- `thmA_of_inputs` (Sections 7.1 and 7.2 together): Theorem A's bound for the non-CM case, from the inputs of Section 7.1 at each prime of such a set.

Steps of the paper's proofs:

- `sec1_1_sharpness` (Section 1.1): if division points of a point of height h₀ have heights h₀/m^e and degrees between 1 and C m^e (e = 2 on E, e = 1 on 𝔾_m), no bound h ≥ c D^{−κ} with κ < 1 holds for all of them. The two facts about division points are hypotheses.
- `eq1_second_inequality` (Lemma 2.1, second inequality of (1)): ∫_u^w dr/f(r) ≥ (w − u)/f(u) for a positive nonincreasing function f, in place of the orbit size |I^r x|.
- `sec3_1_traceless_span` (Section 3.1): for a prime p ≥ 5 and a nonscalar X ∈ M₂(𝔽_p), the matrices gXg⁻¹ − X, g ∈ GL₂(𝔽_p), span exactly the traceless matrices.
- `sec4_2_normalization` (Section 4.2): a cocycle with values in a p-primary module, normalized to vanish at a central element acting by u with v_p(u − 1) = n, takes values killed by p^n.
- `lemma4_1_extension` (Lemma 4.1): the extension of the cocycle, from the coordinate description of Section 3.1 taken as hypotheses (additive coordinates at levels m and n, elements of level 2n are p^n-th powers modulo H, trivial actions on M[p^m] and M[p^n]).
- `eq3_multiplicative` ((3) on 𝔾_m): in a field with an ultrametric norm, ‖u^p − 1‖ ≤ max(‖u − 1‖^p, ‖p‖ ‖u − 1‖) when ‖u − 1‖ < 1.
- `eq3_iterate` (Section 5, after (3)): depths obeying the step bound (3) are at least min(p^k c₀, 1) after k steps, and each step adds at least one once depth one is reached.
- `sec5_1_small_orbit` (Section 5.1): a finite p-group acting on a nonempty finite set Z with v_p(|Z|) ≤ B₀ has an orbit of size at most p^{B₀}.
- `eq6_capped_contact` ((6) from (5)): depths with sum at least p^{−2B₀}, each at least min(p^L c, 1) after L ≥ 2B₀ multiplications, have capped sum at least one.
- `eq7_average` ((7)): the averaging over places, from row bounds on a set of places of weight at least δ.
- `eq8_multiplicative` ((8) on 𝔾_m): for N ≥ 2 distinct nonzero elements of a number field L and any finite set S of finite places, the sum over S and over ordered pairs of the local projective contact log⁺|x_i|_w + log⁺|x_j|_w − log|x_j − x_i|_w is at most 2([L:ℚ] N log N + (N − 1) Σ_i h_L(x_i)), where h_L is the logarithmic height relative to L. The absolute values are Mathlib's, which include the local degrees. The paper's form divides by [L:ℚ] and takes S to be the places above v; inside `thmB_of_inputs`, (8) remains a hypothesis.
- `sec6_1_constant_run` (Section 6.1): the choice of k, with the explicit bound k ≤ ⌊log₂ M⌋ L.
- `sec6_2_level_contact` (Section 6.2): depths with sum at least one obeying the step bound have sum at least 1 + k after k steps.
- `eq10_identity`, `eq10_average` ((10)): (2/t) Σ_{0≤i<j<t} (1 + i) = (t² − 1)/3, and the lower bound (t² − 1)/3 for the mean off-diagonal contact of t levels of d points each. The lower bound assumes symmetric nonnegative contacts in which every point of level i has total contact at least 1 + i with each level j > i (the level bound of Section 6.2).
- `sec7_3_orbit_divides` (Section 7.3): for a transitive action and a normal subgroup, all orbits of the subgroup have one size, which divides the size of the set. This is the group form of the divisibility of degrees.
- `sec7_3_division_fields`, `sec7_3_isogeny` (Section 7.3): the division-field bound and the bound on isogenous abelian varieties, as implications from Theorem A and the stated degree and height relations.

## Not formalized

- Theorems A and B as stated, the CM case of Theorem A (it rests on [R] and [AZ]) and the application of Elkies' theorem [El, ElR].
- Lemma 2.1's first inequality and Lemma 2.2 (upper ramification, the formal group at a supersingular place), (2) and the index formula of Section 3.1, Lemma 3.1, (4), (5), (3) on E, the global inequality (8) on E, the Frobenius congruence of Section 6.2 and the scope-of-the-base examples of Section 7.3.

## Where the Lean proofs take another route

- Section 3.1: the proof computes directly with shear and swap matrices instead of using the simplicity of 𝔰𝔩₂ in characteristic p ≥ 5.
- (8) on 𝔾_m: the proof bounds the archimedean determinant by expanding it over permutations (N log N) instead of Hadamard's inequality (N log N / 2); this changes only the constant.
- Section 6.1: the proof gives the explicit bound k ≤ ⌊log₂ M⌋ L for the paper's C′(n + 1)lt.

## How this release was checked

On the Lean files of this folder:

- every proof was built from an empty project, with the prebuilt dependencies, by the command of [README.md](README.md), and Lean's `#print axioms` was run for each of the 21 theorems: each depends on `propext`, `Classical.choice` and `Quot.sound`, and on no other axiom;
- Lean's kernel replayed all 12 modules that contain declarations (the remaining module only imports other modules);
- the export of the whole library was rechecked by seven checker runs, and all seven checker runs passed: Lean's kernel checker in its default and `--paranoid` modes, `lean4lean`, `con-leche`, `con-ron`, and NanoDa (the copy bundled with the comparator and the standalone NanoDa 0.4.32);
- `lake comparator` passed in its standard mode, with the bundled NanoDa, and in its `--paranoid` mode, with the bundled NanoDa and NanoDa 0.4.32.

## Comparing the statements

The folder [comparator](../comparator) includes these two inputs:

- `Challenge.lean`, which states the 21 theorems of `RelEllLehmer/Paper/Statements.lean` with their proofs left open;
- `comparator.json`, which lists those theorems and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

`lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement, using only those axioms. It does not check that these statements match the paper; [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and this guide describe that correspondence. [comparator/README.md](../comparator/README.md) gives the commands.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
