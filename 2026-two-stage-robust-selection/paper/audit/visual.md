# Production check · 16 December 2026

The checked [preprint](../paper.pdf) has 26 A4 pages. SHA-256:
`c305f7cf94d920694cbefbe880d77d9d43dd37a4ac849a54aea2c8c24e03d3a7`.

Poppler rendered all pages at 600 pixels on the long edge for contact-sheet inspection. The final pagination keeps the heading of §8 with §8.1. No clipped text, overlapping panels or displaced table headings were apparent. The checks below concern layout, not correctness or priority.

| Physical pages | Layout checked |
|---|---|
| 1–2 | Title, author, abstract, game (1), scope and Figure 1 |
| 3–7 | Price formula, integer construction, signed attack, scan and the separate P′ argument |
| 8–12 | DP recurrence, rounding bounds and the Figure 2 inset at size three |
| 13–17 | Small gaps, attack oracle, rational entries and column alignment in Tables 1–3 |
| 18–19 | Lean names, declaration map, fixed-set qualification and axiom inventory |
| 20–22 | Scope limits, AI disclosure, artifact links, both related-work comparisons, dated search and Table 4 |
| 23–25 | Appendix equations, tie variants and policy costs |
| 26 | Garey and Johnson (SP2) and twelve linked PDFs with page sets and full digests |

Final pdfTeX logs: no warnings, overfull or underfull boxes, missing glyphs or unresolved references. `pdffonts` reports embedded Type 1 fonts only (15 entries in the paper, 9 in the phase map, 8 in the gap plot). No raster figures are used.

- [Phase map](../fig_phase_map.pdf): `35013ae23a492216fe3afab2fb608a9411dc50a37c44597777b0e7acabfb77bf`.
- [Gap comparison](../fig_gap.pdf): `9c60b3d5ab0a995256f8a68ed8cd6e609c3dd4c4c9ad188c58225d4795e57040`.

The [ledger](ledger.csv) records the separate anchor and evidence checks. The linked sources use physical PDF page numbers; third-party PDFs are not included.
