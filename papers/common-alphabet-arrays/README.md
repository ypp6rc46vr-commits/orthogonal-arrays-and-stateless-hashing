# Prescribing the size of a simple orthogonal array over an arbitrary common alphabet

Jiming Zhang · English preprint, version 2 · [PDF](en/main.pdf) · [LaTeX](en/main.tex) · [Reading notes](en/READING_NOTE_v02.md) · [Checksums](SHA256SUMS)

An orthogonal array balances every choice of $t$ columns. Here all columns use the same alphabet of $n$ symbols. The construction prescribes the number of rows exactly and forbids duplicates. This matters when repeating a smaller array would give the right frequencies but repeat observations.

Assume $n\ge 2$, $m\ge t\ge 2$, $0<N<n^m$ and $n^t\mid N$. Set $S=\min(N,n^m-N)$ and $d=\sum_{i=0}^t\binom mi(n-1)^i$. Both the array and its complement must be large enough.

- **All strengths.** Theorem 1 suffices if $S\ge C_n^t d$. Alternatively, it suffices that $\lfloor\log_2m\rfloor\ge 2^{8000nt}$ and $S\ge m^{t-2^{-50t}}$.
- **Strength two.** Theorem 2 suffices if $S\ge K_n m$. This is the right order for each fixed alphabet size, not a universal constant independent of $n$. The proof uses a theorem of Wei and Wooley on sums of powers of primes.

The deterministic algorithms write the entire array in $(mN)^{O(1)}$ bit operations with an absolute exponent under the stated promises. The thresholds can be very large. These results do not give fast individual row access or a distance guarantee beyond distinctness. For six symbols the [companion paper](../six-symbol-arrays/) gives sharper parameters in the all-strength bounds.

## Verification

The [Lean source](lean/) and [ZIP](lean-source.zip) use Lean 4.24.0 and a pinned mathlib revision. The [audit](audit.log) checks six local statements in two files: a conditional congruence, two frequency identities, one sampling inequality, a geometric sum identity and a valuation under explicit assumptions. The analytic input, full representation argument, deterministic construction and total bit cost remain written proofs. See the [clean build log](clean-build.log).

Compile the standalone article three times with pdfLaTeX in `en/`. With elan installed, from this paper directory:

```sh
shasum -a 256 -c SHA256SUMS
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

Generative AI tools were used in developing theorem proofs, writing Lean code, and drafting the manuscript. AI-assisted internal checks are not external peer review. The [MIT license](lean/LICENSE) applies to original Lean code only, not the manuscript or third-party dependencies.
