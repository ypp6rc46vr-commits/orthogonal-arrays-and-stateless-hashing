# Prescribing the index of simple six-symbol orthogonal arrays at growing strength

Jiming Zhang · English preprint v02 · [PDF](en/main.pdf) · [LaTeX](en/main.tex) · [Checksums](SHA256SUMS)

The index is the number of occurrences of each specified pattern on any $t$ columns. The algorithm writes the entire array with distinct rows. It does not promise a minimum distance between the rows or fast access to individual entries.

For $m$ columns and $N$ rows, both sufficient conditions require $6^t\mid N$ and the length hypothesis of Theorem 1. They trade off the size of $\min(N,6^m-N)$ against additional divisibility of the index. If neither four nor nine divides $t$, the second condition needs no extra divisor. For $t=12$ the two sufficient divisors are twelve and two; the theorem does not rule out odd indices.

Compared with the [earlier six-symbol construction](../six-symbol-arrays/), this paper studies a smaller sufficient distance from the two endpoints in a restricted regime. The asymptotic threshold $m^{t-1+o(1)}$ requires $\log m/(t^3\log(2t))\to\infty$. For the explicit finite thresholds see Theorem 1.

## Verification

The [Lean module](lean/Check119/Stride125.lean) checks a recurrence exponent and a numerical contradiction under the stated stabilizer and density assumptions. The analytic estimates, combinatorial construction and bit complexity remain paper proofs. See the [clean build](clean-build.log), [types and axioms](audit.log) and [source archive](lean-source.zip).

Compile the English source three times with pdfLaTeX. For the local checks use elan and run:

```sh
shasum -a 256 -c SHA256SUMS
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

Generative AI tools were used in developing theorem proofs, writing Lean code, and drafting the manuscript. Internal checks are not external peer review. The [MIT license](lean/LICENSE) covers only the original Lean code, not the paper or dependencies.
