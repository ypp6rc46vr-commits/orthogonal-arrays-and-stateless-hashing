# Exact independence and pairwise XOR frequencies for functions on words

Jiming Zhang · English preprint v02 · [PDF](en/main.pdf) · [LaTeX](en/main.tex) · [Checksums](SHA256SUMS)

Drawing an index uniformly makes the values at any $K$ distinct inputs independent and uniform. Fixing two distinct indices instead and drawing a uniform input gives a second guarantee: each specified XOR, including zero, occurs infrequently. This is an upper bound on each probability, not a relative error estimate around the uniform distribution.

Theorem 1 assumes a fixed integer $A \ge 2$, sufficiently large $w$, and $w \le K \le w^A$. The space bound includes parameters and workspace. Initialization is measured in bit operations, read-only queries in word operations including division. Theorem 8 treats the auxiliary prediction problem under its own hypotheses.

## Verification

[Three Lean modules](lean/Check119/) check 16 local statements. Label124 treats segment sizes and cancellation under explicit hypotheses, Fast124 checks bucket and storage arithmetic, and Overlap124 checks scalar bounds used in the degree and measure arguments. These are not complete proofs of the construction, distribution, resource bounds or prediction theorem.

The [build log](clean-build.log) and [type and axiom audit](audit.log) come from a clean build of the extracted [archive](lean-source.zip) with cached pinned dependencies. Compile the English source three times with pdfLaTeX in its directory. For the proofs, use elan and run:

```sh
shasum -a 256 -c SHA256SUMS
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

Generative AI tools were used in developing theorem proofs, writing Lean code, and drafting the manuscript. Internal checks are not external peer review. The [MIT license](lean/LICENSE) applies only to the original Lean code, not to the paper or dependencies.
