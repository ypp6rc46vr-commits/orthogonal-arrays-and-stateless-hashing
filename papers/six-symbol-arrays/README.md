# Simple orthogonal arrays of prescribed size over six symbols

Jiming Zhang · English preprint, version 4 · [PDF](en/main.pdf) · [LaTeX](en/main.tex) · [Checksums](SHA256SUMS)

[指定规模的六元简单正交阵 · 中文译稿 v2](zh/main.pdf) · [中文 LaTeX](zh/main.tex) · Translation of English v4. Both versions have the same proof scope.

Repeating rows preserves balance but loses distinctness. Deleting rows to meet a prescribed size can destroy balance. This paper constructs exactly $N$ different words over six symbols, with every pattern on every $t$ columns appearing exactly $N/6^t$ times.

For $m\ge t\ge2$, $0<N<6^m$ and $6^t\mid N$, put $S=\min(N,6^m-N)$ and $d=\sum_{j=0}^t\binom{m}{j}5^j$. Theorem 1 gives two alternative sufficient conditions:

- $S\ge C^t d$ for an absolute constant $C$. For this alphabet the dependence on test dimension improves from $d^{3/2}$ in the [earlier paper](../../arrays.pdf) to $d$.
- If $\lfloor\log_2 m\rfloor\ge 2^{204t}$, it suffices that $S\ge m^{t-e_t}$ with the positive exponent saving defined in the paper.

The deterministic bit bound is polynomial in $mN$ for full table output. The constants are large. The theorem does not give a sharp threshold, a minimum distance beyond distinctness, or an efficient row lookup algorithm.

## Verification

The audit covers 28 local declarations in four modules. [Rate125](lean/Check119/Rate125.lean) concerns coefficient identities, orientation, exchanges and conditional exponent comparisons. [Jet125](lean/Check119/Jet125.lean) checks local interpolation and shared-label calculations. [TreeV125](lean/Check119/TreeV125.lean) and [TreeV125DP](lean/Check119/TreeV125DP.lean) cover selected bounds and a finite moment step. The count includes a counterexample to an older intermediate size estimate that omitted a binomial factor, not a positive lemma for the current bound.

The full construction, the verification of all scale assumptions, the final combination of cases and the bit complexity are written proofs, not end-to-end Lean theorems.

The [source tree](lean/) and [ZIP](lean-source.zip) use Lean 4.24.0 and a pinned mathlib revision. See the [clean build](clean-build.log) and [declaration types and axioms](audit.log). Generative AI tools were used in developing theorem proofs, writing Lean code, and drafting the manuscript. AI-assisted internal checks are not external peer review.

Compile the standalone source three times with pdfLaTeX in `en/` or with XeLaTeX in `zh/` (CTeX and Fandol fonts). From this directory, with elan installed:

```sh
shasum -a 256 -c SHA256SUMS
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

The [MIT license](lean/LICENSE) covers only the original Lean code, not the paper or third-party dependencies.
