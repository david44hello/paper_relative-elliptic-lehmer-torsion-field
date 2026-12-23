# David's Relative Lehmer Conjecture Holds up to Epsilon for Elliptic Curves over the Rationals

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/HIRUK.BSWSE  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25568651  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25322422  
**Hexagon:** https://hexagonmath.org/2612.04115  

## Summary

Let E be an elliptic curve over a number field K with infinitely many primes of good supersingular reduction. Put F = K(E_tors) and D = [F(P) : F] for a point P of infinite order. For every epsilon > 0 we prove that the Néron–Tate height of P is at least c(E,K,epsilon) D^(-1-epsilon). This holds in particular for every elliptic curve over the rationals and whenever the j-invariant has a real conjugate. Division points show that no exponent below one can work. The endpoint c/D remains open. This establishes David's relative Lehmer conjecture up to epsilon in these cases. The new case is that of curves without complex multiplication. The estimate extends Habegger's height gap at D = 1 to arbitrary algebraic points, with no normality assumption. It retains the entire infinitely ramified p-power torsion tower at every auxiliary prime p, which a bound over the prime-to-p torsion field cannot do. We descend the orbit of P modulo translations by torsion. A translation cocycle on a deep congruence subgroup extends across a block of levels after a controlled multiplication. A small orbit under wild inertia then provides a local origin for comparing whole conjugate sets. An upper ramification estimate for the coefficients of these sets gives enough pairwise contact to overcome the archimedean discrepancy. Choosing among finitely many supersingular primes absorbs the cost of the p-part of D.

## Repository Contents

- `paper/relative_elliptic_lehmer_torsion_field_v2.pdf` — Frozen `v2` manuscript PDF (15 pages).
- `paper/relative_elliptic_lehmer_torsion_field_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_relative-elliptic-lehmer-torsion-field/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_relative-elliptic-lehmer-torsion-field/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_relative-elliptic-lehmer-torsion-field/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 11 of 21 checked statements are proved unconditionally (the integral lower bound of display 1, traceless matrix span in Section 3.1, abstract cocycle normalization in Section 4.2, ultrametric binomial and depth-iteration bounds for display 3, finite p-group small-orbit existence in Section 5.1, the multiplicative global inequality of display 8 over a number field, constant-size runs in Section 6.1, level contact growth in Section 6.2, the sum identity of display 10, and normal-subgroup orbit divisibility in Section 7.3), and 10 (the non-CM deductions of Theorem A and Theorem B in Sections 7.1 and 7.2, sharpness in Section 1.1, cocycle extension in Lemma 4.1, capped contact in display 6, row averaging in display 7, average contact in display 10, and the isogeny and division-field implications of Section 7.3) are proved from unformalized local estimates and numerical inputs established in Sections 3.1 and 5–7 of this paper including displays 5 and 7–11, the coordinate description of Section 3.1, division-point heights and degrees, and the Baker–Petsche discrepancy bound cited from Baker and Petsche, 2005 Theorem 8, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A and B, Lemmas 2.1, 2.2, and 3.1, Néron–Tate heights, formal groups, upper-numbered ramification, Galois images, local class field theory, and the elliptic discrepancy bound are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:36:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
