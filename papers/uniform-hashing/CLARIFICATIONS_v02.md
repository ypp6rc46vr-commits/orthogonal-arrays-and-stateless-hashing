# Clarifications to the English second version

*Uniform stateless hashing and differences between functions*  
Jiming Zhang

Page numbers refer to the 27-page English paper. The three theorems use separate families. The following points clarify the exposition and the scope of the verification. The theorem statements and their parameter ranges are unchanged.

**Independence and cost, pp. 1–3.** In the observation on orthogonal arrays (line 58), a uniform draw from the distinct functions must be $t$-independent. Each prescribed output vector on any $t$ distinct inputs then occurs in exactly $N/n^t$ rows. In each resource bound, storage bounds the size of every completed object. Expectations apply to the number of fair bits consumed and to initialization time. Evaluation time is worst case. Temporary initialization space is a separate resource.

**The correction maps, Lemma 2 and Sections 21–23 (lines 138, 590, 603, 644).** The later constructions specify how the correction record $U$ enters the coefficients used to generate the raw symbols. A particular map may coincide with the earlier one. For six symbols, $b=5$ gives $w(c)=6-5+c=c+1$ in both branches. The characteristic-seven branch uses $\ell$ on the field value. The growing-characteristic branch reduces the field element's integer label modulo six.

**The support bound and prior work, p. 16 (lines 496–503).** For $a=\lfloor t/2\rfloor$, use every support of size $a$ and, on each support, every choice of a nontrivial character at each selected coordinate. This gives $\binom ma(n-1)^a$ products. Pairwise inner products involve at most $2a\le t$ coordinates. Theorem 1.1 of Kuperberg, Lovett and Peled [12] gives a simple array of size **at most** $(Cnr)^{Ct}$ in the notation of this paper.

**Column permutations, Section 21, pp. 18–19 (lines 565–577).** The tests range over ordered pairs of distinct rows and the five nonzero residues modulo six. Equality is preserved in every column, so $D_0$ stays fixed. For a pair differing in $v$ columns, the count for one fixed nonzero residue has law $\mathrm{Bin}(v,1/5)$. After some permutations have been fixed, only the remaining unequal columns contribute random trials. The factor ten counts five residues and two tails.

**Separation, p. 26 (line 795).** The fraction of inputs on which two distinct members differ is $1-D_0$. It exceeds $3/4$ in Theorem 10. Theorem 11 guarantees at least $1-B_d$. This latter bound is positive at each admissible parameter choice but can approach zero. For example, take $d=2$, $m=t^2$ and $n=\lfloor35t/(1-44/t)\rfloor+1$ for sufficiently large integers $t$. Then $B_2=44/t+35t/n<1$ tends to one. This describes the numerical guarantee alone. It does not establish the existence of a pair of functions with vanishing relative distance.

**Partial formal verification, p. 26 (line 801).** In the second branch of Theorem 10, the checks include selected projection, degree and threshold statements. The arithmetic checks include an integer quotient identity under explicit reciprocal bounds and a numerical inequality used in the retry analysis. They do not establish all packed-word masks, machine carries and borrows, or a complete storage implementation. The character-sum bounds, Fourier estimates and end-to-end resource analysis rely on the paper proofs.
