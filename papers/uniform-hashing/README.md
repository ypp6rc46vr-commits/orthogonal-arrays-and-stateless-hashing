# Uniform stateless hashing and differences between functions

Jiming Zhang · English preprint, version 2 · [PDF](en/main.pdf) · [LaTeX](en/main.tex) · [Checksums](SHA256SUMS)

For m inputs, n symbols and independence parameter t, let s = n + m/t. Theorem 1 combines uniform sampling over distinct functions with exact t-independence, O(t log s) stored bits and expected random bits, expected O(t) + polylog(m+n) initialization time and worst-case O(t) stateless evaluation.

Theorems 10 and 11 concern two other constructions. They control the frequencies of prescribed differences for each fixed pair of distinct indices, for six symbols and for growing alphabets respectively, under the parameter restrictions in the paper. These guarantees do not all belong to a single family.

## Verification

The archive contains 190 local modules including dependencies. The 125 audited declarations include auxiliary and conditional results. They cover selected retry, conditional sampling and packing identities (44), scan and projection counts and a conditional interval argument (37), calculations for a separate parameter range (16), and bucket, interpolation and window arguments (28). See the hypotheses in the audit log.

The character sums, Fourier estimates, tower geometry, concrete field representations, full sampling and decoding procedures, and end-to-end running time and space bounds are not formally verified.

The [source tree](lean/) and [ZIP](lean-source.zip) use Lean 4.24.0 and a pinned mathlib revision. See the [clean build](clean-build.log) and [declaration types and axioms](audit.log). Generative AI tools were used in developing theorem proofs, writing Lean code, and drafting the manuscript. AI-assisted internal checks are not external peer review.

Compile the standalone source three times with pdfLaTeX in `en/`. From this directory, with elan installed:

```sh
shasum -a 256 -c SHA256SUMS
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

The [MIT license](lean/LICENSE) covers only the original Lean code, not the paper or third-party dependencies.
