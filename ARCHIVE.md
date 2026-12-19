# Version archive

[Current manuscripts](README.md)

These records preserve the earlier texts and their corrections. Dates refer to Git commits. The original files remain at their existing paths.

## Stateless hashing

For current results use [Uniform stateless hashing and differences between functions](papers/uniform-hashing/). Its three constructions have different guarantees.

[First commit at this path, 2026-12-18](https://github.com/ypp6rc46vr-commits/orthogonal-arrays-and-stateless-hashing/commit/201022c5f00c0ebd7f25e88e23f7ace84fa1e341) · [PDF at that commit](https://github.com/ypp6rc46vr-commits/orthogonal-arrays-and-stateless-hashing/blob/201022c5f00c0ebd7f25e88e23f7ace84fa1e341/hashing.pdf) · [Source](https://github.com/ypp6rc46vr-commits/orthogonal-arrays-and-stateless-hashing/blob/201022c5f00c0ebd7f25e88e23f7ace84fa1e341/hashing.tex)

**Stateless hashing from algebraic geometry codes over growing fields** · [PDF](hashing.pdf) · [LaTeX](hashing.tex)

Constructions of independent hash values on any prescribed set of up to $t$ inputs. The paper distinguishes the support of the distribution from uniform sampling over distinct functions and accounts separately for initialization, queries and random bits.

[Current checksums](SHA256SUMS) · [Original release (v1.0.0)](https://github.com/ypp6rc46vr-commits/orthogonal-arrays-and-stateless-hashing/releases/tag/v1.0.0) · [Original source tree](https://github.com/ypp6rc46vr-commits/orthogonal-arrays-and-stateless-hashing/tree/v1.0.0)

## Correction to the hashing paper (Section 6)

The sentence “the derivative is one” in [the original text](https://github.com/ypp6rc46vr-commits/orthogonal-arrays-and-stateless-hashing/blob/v1.0.0/hashing.tex#L217) applies to the full step only. For the intermediate equation $w^p+\alpha^p w=\phi(x_H)$, the derivative is $\alpha^p$, a nonzero constant and hence a unit. At a simple pole, the reciprocal equation applies to the full extension first. Transitivity then gives the different exponent for the intermediate field. The unramifiedness conclusion, theorem statements and complexity bounds are unchanged.

**Version 1.1.0** updates [the proof on page 6](hashing.pdf#page=6), its [source](hashing.tex#L217) and the Lean verification statement. The arrays paper is unchanged.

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
