# Reading notes for the English second version

**Three constructions.** Theorem 1 concerns uniform sampling of distinct functions with exact independence on sets of at most $t$ inputs. Theorems 10 and 11 each use a separate family and compare two fixed members of that family at a random input. The full-table comparison in Section 21 (pp. 18–19) charges for enumerating the table. Its column permutations do not provide the local access bounds of Theorem 10.

**Sections 2–4, pp. 3–5.** In Lemma 2, $Q$ is a positive integer and $S\subseteq[m]$. The proof of Lemma 3 continues into Section 4. The temporary notation $m=M$, $t=u$, $\lambda=b/A$ ends at the proof square before the branch selection. When $b=0$ the scan returns the empty set immediately. The calculation that divides by $b^k$ is used only for $b>0$.

**Section 7, p. 7.** The first trace-zero value under discussion is the first **nonzero** value of trace zero. Zero itself has trace zero. If the indicated value first occurs above the base, all preceding values are zero.

**Section 12, pp. 10–11.** One complete attempt starts with one Toeplitz matrix and offset. A batch with no prime ends that attempt. A hit leads to $t$ independent uniform draws from $[M]_0$. A rejected draw discards the whole attempt, including the chosen prime. Each admissible tuple of the seed and unreduced draws therefore has mass $2^{-(2L+a-1)}M^{-t}$ per complete attempt. If the prime search is instead described as a loop ending at the first hit, conditioning on the hit divides all these masses by the same hit probability. The normalized label law is unchanged. The cost includes unsuccessful batches.

**Sections 13–15, pp. 12–14.** In the independent proposal each position has a single state. Absence has probability $Q/A$ and each of the $b$ colors has probability $1/A$. The states of distinct positions are independent. At one position the different colors are mutually exclusive.

**Sections 17–18, pp. 14–16.** The prefix is a fixed interval of input positions. For a prescription on $i$ prefix positions and $j$ suffix positions, $i+j\le t$, the block counts multiply to $n^{gD-i}$ masks for every fixed label. Exactly $|\Lambda|/n^j$ labels satisfy the suffix prescription. Their product is $N/n^{i+j}$, where $N=n^{gD}|\Lambda|$. In the full-table branches the count follows directly with $N=n^m$.

**Section 25, pp. 23–25.** For Theorem 11 a position $k\in[m]$ selected by Lemma 3 represents the input $x=k-1\in[m]_0$. Apply the field encoding to the integer $x+1=k$, giving $\xi=\rho(k)$. No extra shift is applied. When $b=0$ there are no overwrites, but all the index digits are still retained.
