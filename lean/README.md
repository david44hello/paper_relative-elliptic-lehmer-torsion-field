# Lean proofs: the relative elliptic Lehmer problem over the full torsion field

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_relative-elliptic-lehmer-torsion-field).

This folder proves in Lean 4, with Lean's mathematical library, the paper's deduction of Theorem B's bound (11) from its intermediate inequalities (7), (8), (9) and (10) (Section 7.1), its deduction of Theorem A from that bound at finitely many primes (Section 7.2), Lemma 4.1 from the coordinate description of Section 3.1, the global inequality (8) on the multiplicative group, and elementary, combinatorial and algebraic steps of Sections 1–7, among them the traceless span of Section 3.1 over 𝔽_p. Each deduction takes its inputs as explicit hypotheses. Theorems A and B themselves are not formalized: they rest on the Néron–Tate height, upper ramification groups, the formal group of an elliptic curve at a supersingular place and local class field theory. No cited result is assumed as an axiom.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 21 distinct declarations across 21 mapped rows (14 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
