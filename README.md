# Orthogonal arrays and stateless hashing

**Jiming Zhang** · Research preprints and partial Lean 4 formalizations

These are author preprints, not peer-reviewed publications. The two papers address different aspects of the questions in Section 7 of [Harvey and Sahami, STOC 2024](https://arxiv.org/abs/2405.08787v1). Each paper can be read independently.

## Papers

1. **Orthogonal arrays of prescribed size with distinct and separated rows** · [PDF](arrays.pdf) · [LaTeX](arrays.tex)

   Deterministic constructions of orthogonal arrays without repeated rows. The paper distinguishes choosing the size, prescribing the size, and simultaneously controlling pairwise distances.

2. **Stateless hashing from algebraic geometry codes over growing fields** · [PDF](hashing.pdf) · [LaTeX](hashing.tex)

   Constructions of independent hash values on any prescribed set of up to $t$ inputs. The paper distinguishes the support of the distribution from uniform sampling over distinct functions and accounts separately for initialization, queries and random bits.

Each source is self-contained. Run pdfLaTeX three times on the corresponding file to resolve references.

## What Lean checks

[Download the Lean project](lean-source.zip) · [SHA-256 checksums](SHA256SUMS)

This snapshot contains 214 proof modules under `Check119/`, with a pinned toolchain, dependency manifest, audit and three examples. The formalization is **partial**. The hypotheses in the Lean statements matter.

| Paper | Entry point | Scope |
| --- | --- | --- |
| Arrays, Theorem 2 | `ArraysStrong119.verified` in `ArraysStrongFinal.lean` | Given a generator of suitable uniform lists allowing repeats, the same output has distinct rows, exact marginals, the size bound with exponent $(3/2+\varepsilon)t$, and the two-sided distance bound for sufficiently large $m/t$. |
| Arrays, Sections 17–19 | `JointSplit119.original`, `JointUnion119.joint` | Index decomposition and a conditional final construction given admissible input blocks, labels and numerical hypotheses. |
| Hashing, Lemma 3 | `StocLaw119.stateless`, `StocLaw119.mix` | For $m\ge 2$, joint uniformity of the auxiliary polynomial hash with sparse corrections, including mixing over the prime choice. |

The list and label constructions and the full bit-time analysis are not verified end to end. The auxiliary hash result does not certify the full tower construction, compact sampler or distinct-function guarantees. Examples of earlier algorithms in the project are not proofs of the strengthened claims.

## Reproduce the checks

With Lean installed via elan, unpack the archive in an empty directory. The project pins Lean 4.24.0 and mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

```sh
unzip lean-source.zip -d lean
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean RunArrays.lean
lake env lean RunJoint.lean
lake env lean RunStoc.lean
```

The eight declarations inspected by `Audit.lean` use only `propext`, `Classical.choice` and `Quot.sound`. The audit prints selected theorem types so that their parameters and assumptions can be inspected. The hash example counts 4,225 occurrences for each of nine output pairs.

Generative AI tools were used in developing theorem proofs, writing Lean code, and drafting the manuscripts. Each paper contains a statement of its verification scope.
