# Orthogonal arrays and stateless hashing

**Jiming Zhang** · Research preprints and partial Lean 4 formalizations

These are author preprints, not peer-reviewed publications. The two original papers address different aspects of the questions in Section 7 of [Harvey and Sahami, STOC 2024](https://arxiv.org/abs/2405.08787v1). Each paper can be read independently.

[Current checksums](SHA256SUMS) · [Original release (v1.0.0)](https://github.com/ypp6rc46vr-commits/orthogonal-arrays-and-stateless-hashing/releases/tag/v1.0.0) · [Original source tree](https://github.com/ypp6rc46vr-commits/orthogonal-arrays-and-stateless-hashing/tree/v1.0.0)

## Correction to the hashing paper (Section 6)

The sentence “the derivative is one” in [the original text](https://github.com/ypp6rc46vr-commits/orthogonal-arrays-and-stateless-hashing/blob/v1.0.0/hashing.tex#L217) applies to the full step only. For the intermediate equation $w^p+\alpha^p w=\phi(x_H)$, the derivative is $\alpha^p$, a nonzero constant and hence a unit. At a simple pole, the reciprocal equation applies to the full extension first. Transitivity then gives the different exponent for the intermediate field. The unramifiedness conclusion, theorem statements and complexity bounds are unchanged.

**Version 1.1.0** updates [the proof on page 6](hashing.pdf#page=6), its [source](hashing.tex#L217) and the Lean verification statement. The arrays paper is unchanged.

## Papers

1. **Orthogonal arrays of prescribed size with distinct and separated rows** · [PDF](arrays.pdf) · [LaTeX](arrays.tex)

   Deterministic constructions of orthogonal arrays without repeated rows. The paper distinguishes choosing the size, prescribing the size, and simultaneously controlling pairwise distances.

2. **Stateless hashing from algebraic geometry codes over growing fields** · [PDF](hashing.pdf) · [LaTeX](hashing.tex)

   Constructions of independent hash values on any prescribed set of up to $t$ inputs. The paper distinguishes the support of the distribution from uniform sampling over distinct functions and accounts separately for initialization, queries and random bits.

3. **Uniform stateless hashing and differences between functions** · [English PDF](papers/uniform-hashing/en/main.pdf) · [LaTeX](papers/uniform-hashing/en/main.tex) · [Proof scope](papers/uniform-hashing/) · [Lean ZIP](papers/uniform-hashing/lean-source.zip) · [Clarifications](papers/uniform-hashing/CLARIFICATIONS_v02.md) · [Reading notes](papers/uniform-hashing/READING_NOTE_v02.md)

   The first construction samples uniformly from distinct functions and supports exact independence with compact storage and worst-case linear query time in the independence parameter. Two separate constructions address the difference distribution of each fixed pair of functions.

4. **Simple orthogonal arrays of prescribed size over six symbols** · [English PDF](papers/six-symbol-arrays/en/main.pdf) · [LaTeX](papers/six-symbol-arrays/en/main.tex) · [中文 PDF](papers/six-symbol-arrays/zh/main.pdf) · [中文 LaTeX](papers/six-symbol-arrays/zh/main.tex) · [Proof scope](papers/six-symbol-arrays/) · [Lean ZIP](papers/six-symbol-arrays/lean-source.zip)

   For six symbols the sufficient size threshold is linear in the dimension of the marginal tests, up to a factor exponential in the strength. The algorithm constructs the whole array with the prescribed number of distinct rows. It does not guarantee extra separation or fast access to a single row.

5. **Prescribing the size of a simple orthogonal array over an arbitrary common alphabet** · [English PDF](papers/common-alphabet-arrays/en/main.pdf) · [LaTeX](papers/common-alphabet-arrays/en/main.tex) · [Reading notes](papers/common-alphabet-arrays/en/READING_NOTE_v02.md) · [Proof scope](papers/common-alphabet-arrays/) · [Lean ZIP](papers/common-alphabet-arrays/lean-source.zip)

   The construction works with any common alphabet, including composite sizes, under two-sided size and divisibility conditions. For strength two the sufficient size threshold is linear in the number of columns for each fixed alphabet.

6. **Exact independence and pairwise XOR frequencies for functions on words** · [English PDF](papers/word-xor/en/main.pdf) · [LaTeX](papers/word-xor/en/main.tex) · [Proof scope](papers/word-xor/) · [Lean ZIP](papers/word-xor/lean-source.zip)

   A single family combines exact independence with a bound on each XOR frequency for every pair of distinct indices. Queries use the prepared state. This is different from the cyclic differences in the uniform hashing paper.

7. **Prescribing the index of simple six-symbol orthogonal arrays at growing strength** · [English PDF](papers/growing-strength/en/main.pdf) · [LaTeX](papers/growing-strength/en/main.tex) · [Proof scope](papers/growing-strength/) · [Lean ZIP](papers/growing-strength/lean-source.zip)

   Two sufficient conditions trade off the required row count against divisibility of the index. For strengths divisible by neither four nor nine, one condition covers all indices in its stated size range.

Each source is self-contained. Run pdfLaTeX three times for English papers or XeLaTeX three times for Chinese translations to resolve references.

## What Lean checks for the two original papers

[Download the Lean project](lean-source.zip) · [SHA-256 checksums](SHA256SUMS)

The [original Lean archive](https://github.com/ypp6rc46vr-commits/orthogonal-arrays-and-stateless-hashing/blob/v1.0.0/lean-source.zip) remains available. This snapshot contains 250 proof modules under `Check119/`, with a pinned toolchain, dependency manifest, two audit files and four example files. The formalization is **partial**. The hypotheses in the Lean statements matter.

| Paper | Entry point | Scope |
| --- | --- | --- |
| Arrays, Theorem 2 | `ArraysStrong119.verified` in `ArraysStrongFinal.lean` | Given a generator of suitable uniform lists allowing repeats, the same output has distinct rows, exact marginals, the size bound with exponent $(3/2+\varepsilon)t$, and the two-sided distance bound for sufficiently large $m/t$. |
| Arrays, Sections 17–19 | `JointSplit119.original`, `JointUnion119.joint` | Index decomposition and a conditional final construction given admissible input blocks, labels and numerical hypotheses. |
| Hashing, Lemma 3 | `StocLaw119.stateless`, `StocLaw119.mix` | For $m\ge 2$, joint uniformity of the auxiliary polynomial hash with sparse corrections, including mixing over the prime choice. |
| Arrays, Theorem 2 (costs) | `CloseArray119.verified`, `CloseArray119.fixed` | Output and cost guarantees conditional on the list generator and local costs. |
| Hashing, Section 6 | `CloseTower119.derivative_half` | The intermediate derivative is nonzero and not one under the stated hypotheses. This does not prove the entire geometric argument. |

The list and label constructions and the full bit-time analysis are not verified end to end. The auxiliary hash result does not certify the full tower construction, compact sampler or distinct-function guarantees. Examples of earlier algorithms in the project are not proofs of the strengthened claims.

## Reproduce the checks for the two original papers

With Lean installed via elan, unpack the archive in an empty directory. The project pins Lean 4.24.0 and mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

```sh
unzip lean-source.zip -d lean
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean AuditClosure.lean
lake env lean RunClosure.lean
lake env lean RunArrays.lean
lake env lean RunJoint.lean
lake env lean RunStoc.lean
```

The eight declarations inspected by `Audit.lean` and 56 inspected by `AuditClosure.lean` use only `propext`, `Classical.choice` and `Quot.sound`. The audit files print selected theorem types so that their parameters and assumptions can be inspected. The hash example counts 4,225 occurrences for each of nine output pairs.

Generative AI tools were used in developing theorem proofs, writing Lean code, and drafting the manuscripts. Each paper contains a statement of its verification scope.

## License

The [MIT License](LICENSE) applies only to the original Lean code, build files and accompanying software documentation in the Lean archives. It does **not** cover the manuscripts, PDFs or LaTeX sources. Copyright 2026 Jiming Zhang. Third-party dependencies retain their own licenses.
