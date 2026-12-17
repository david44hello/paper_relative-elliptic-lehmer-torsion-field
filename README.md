# David's Relative Lehmer Conjecture Holds up to Epsilon for Elliptic Curves over the Rationals

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *David's Relative Lehmer Conjecture Holds up to Epsilon for Elliptic Curves over the Rationals*.

## Summary

For any elliptic curve `E` over a number field `K` with infinitely many primes of good supersingular reduction — in particular every elliptic curve over `ℚ` and every curve whose `j`-invariant has a real conjugate — let `F = K(E_tors)` and `D = [F(P) : F]` for a point `P` of infinite order. For every `ε > 0`, we prove that the Néron–Tate height of `P` is at least `c(E, K, ε) D^(-1 - ε)`, establishing David's relative Lehmer conjecture up to epsilon in the non-CM case while retaining the entire infinitely ramified `p`-power torsion tower at every auxiliary prime `p`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/relative_elliptic_lehmer_torsion_field_v1.pdf` | Frozen `v1` manuscript PDF (15 pages) |
| `paper/relative_elliptic_lehmer_torsion_field.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`RelEllLehmer`, `11` unconditional `PROVED` + `10` conditional `PROVED GIVEN` = `21` mapped declarations across `15` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`11` unconditional `PROVED` + `10` conditional `PROVED GIVEN` = `21` mapped declarations, `0` custom axioms; local estimates of Sections 2–6, inequality (8) for `E`, and Theorems A–B kept in paper):** Key steps of the proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including the deduction of bound (11) in Theorem B from (7)–(10) and Sections 5.3/6.1 bounds, the non-CM bound in Theorem A from (11) at finitely many primes, Lemma 4.1 from Section 3.1 coordinates, inequality (8) for the multiplicative group, the traceless-matrix span in Section 3.1, and elementary steps of Sections 1–7. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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
