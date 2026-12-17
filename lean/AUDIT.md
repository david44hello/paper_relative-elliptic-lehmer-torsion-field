# Kernel axiom audit

Lean reported dependencies for 21 distinct declarations in 21 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 14.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `RelEllLehmer.eq10_average` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.eq10_identity` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.eq1_second_inequality` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.eq3_iterate` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.eq3_multiplicative` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.eq6_capped_contact` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.eq7_average` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.eq8_multiplicative` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.lemma4_1_extension` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.sec1_1_sharpness` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.sec3_1_traceless_span` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.sec4_2_normalization` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.sec5_1_small_orbit` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.sec6_1_constant_run` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.sec6_2_level_contact` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.sec7_3_division_fields` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.sec7_3_isogeny` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.sec7_3_orbit_divides` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.thmA_of_inputs` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.thmA_of_thmB` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelEllLehmer.thmB_of_inputs` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
