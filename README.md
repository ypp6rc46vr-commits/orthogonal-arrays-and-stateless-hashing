# Orthogonal arrays and stateless hashing

**Jiming Zhang** · Research preprints and partial Lean 4 formalizations

These are author preprints, not peer-reviewed publications. [Checksums](SHA256SUMS) · [Version archive and verification instructions](ARCHIVE.md)

## Orthogonal arrays

- **Prescribing the size of a simple orthogonal array over an arbitrary common alphabet** · [English PDF](papers/common-alphabet-arrays/en/main.pdf) · [LaTeX](papers/common-alphabet-arrays/en/main.tex) · [Reading notes](papers/common-alphabet-arrays/en/READING_NOTE_v02.md) · [Proof scope](papers/common-alphabet-arrays/) · [Lean ZIP](papers/common-alphabet-arrays/lean-source.zip)

   The construction works with any common alphabet, including composite sizes, under two-sided size and divisibility conditions. For strength two the sufficient size threshold is linear in the number of columns for each fixed alphabet.

- **Simple orthogonal arrays of prescribed size over six symbols** · [English PDF](papers/six-symbol-arrays/en/main.pdf) · [LaTeX](papers/six-symbol-arrays/en/main.tex) · [中文 PDF](papers/six-symbol-arrays/zh/main.pdf) · [中文 LaTeX](papers/six-symbol-arrays/zh/main.tex) · [Proof scope](papers/six-symbol-arrays/) · [Lean ZIP](papers/six-symbol-arrays/lean-source.zip)

   For six symbols the sufficient size threshold is linear in the dimension of the marginal tests, up to a factor exponential in the strength. The algorithm constructs the whole array with the prescribed number of distinct rows. It does not guarantee extra separation or fast access to a single row.

- **Prescribing the index of simple six-symbol orthogonal arrays at growing strength** · [English PDF](papers/growing-strength/en/main.pdf) · [LaTeX](papers/growing-strength/en/main.tex) · [Proof scope](papers/growing-strength/) · [Lean ZIP](papers/growing-strength/lean-source.zip)

   Two sufficient conditions trade off the required row count against divisibility of the index. For strengths divisible by neither four nor nine, one condition covers all indices in its stated size range.

- **Orthogonal arrays of prescribed size with distinct and separated rows** · [PDF](arrays.pdf) · [LaTeX](arrays.tex)

   Deterministic constructions of orthogonal arrays without repeated rows. The paper distinguishes choosing the size, prescribing the size, and simultaneously controlling pairwise distances.

   [Partial Lean checks](lean-source.zip) · [Scope and reproduction](ARCHIVE.md#what-lean-checks-for-the-two-original-papers)

## Stateless hashing

- **Uniform stateless hashing and differences between functions** · [English PDF](papers/uniform-hashing/en/main.pdf) · [LaTeX](papers/uniform-hashing/en/main.tex) · [Proof scope](papers/uniform-hashing/) · [Lean ZIP](papers/uniform-hashing/lean-source.zip) · [Clarifications](papers/uniform-hashing/CLARIFICATIONS_v02.md) · [Reading notes](papers/uniform-hashing/READING_NOTE_v02.md)

   The first construction samples uniformly from distinct functions and supports exact independence with compact storage and worst-case linear query time in the independence parameter. Two separate constructions address the difference distribution of each fixed pair of functions.

- **Exact independence and pairwise XOR frequencies for functions on words** · [English PDF](papers/word-xor/en/main.pdf) · [LaTeX](papers/word-xor/en/main.tex) · [Proof scope](papers/word-xor/) · [Lean ZIP](papers/word-xor/lean-source.zip)

   A single family combines exact independence with a bound on each XOR frequency for every pair of distinct indices. Queries use the prepared state. This is different from the cyclic differences in the uniform hashing paper.

Each source is self-contained. Run pdfLaTeX three times for English papers or XeLaTeX three times for Chinese translations to resolve references.

Generative AI tools were used in developing theorem proofs, writing Lean code, and drafting the manuscripts. Each paper contains a statement of its verification scope.

## License

The [MIT License](LICENSE) applies only to the original Lean code, build files and accompanying software documentation in the Lean archives. It does **not** cover the manuscripts, PDFs or LaTeX sources. Copyright 2026 Jiming Zhang. Third-party dependencies retain their own licenses.
