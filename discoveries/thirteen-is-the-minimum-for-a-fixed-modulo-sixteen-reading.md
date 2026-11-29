# Thirteen is the minimum for a fixed modulo-sixteen reading

A single fixed table of weights for the odd residues modulo 16 needs **exactly 13 cyclic values**. The two readings are the known product residue $pq\bmod16$ and the weight sum $w(p)+w(q)\bmod k$. No choice of eight weights can separate all unordered residue pairs when $1\le k\le12$. The table $(0,0,1,2,1,3,8,10)$, in order of increasing odd residue, works for $k=13$. All 36 unordered residue pairs have representatives that are products of distinct odd primes. [Minimum proof](../PrimeFactors/FixedSixteenWeightMinimum.lean) · [Working table, decoder and prime witnesses](../PrimeFactors/SixteenResiduePairSignature.lean)

## Why the finite check is small

Consider moving from an odd residue $x$ to $9x\bmod16$. The eight differences $w(9x)-w(x)$ must all be distinct. An equality between the differences for $x$ and $y$ would give equal tags for the pairs $\{9x,y\}$ and $\{9y,x\}$, which have the same product. These pairs are different whenever $x\ne y$. Moving a second time returns to $x$, so the differences occur in opposite pairs. In particular none can equal its own negative. The same distinct-difference criterion characterizes a separating table in every nonidentity direction of an abelian group. [Directional criterion and normalization](../PrimeFactors/FixedSixteenWeightMinimum.lean)

For every $k\le12$, fewer than eight residues modulo $k$ are both noninvertible and different from their own negative. Hence some difference in direction 9 is invertible. Multiplying all input residues by the starting point moves that edge to the positions labelled 1 and 9. Subtracting a common weight and multiplying by the inverse difference lets us set $w(1)=0$ and $w(9)=1$. Two further symmetries let us arrange $w(7)\le w(15)$ and put the least of the four weights on the order-four residues at position 3. Each change preserves the distinction between pairs. [Checked input permutations and output changes](../PrimeFactors/FixedSixteenWeightMinimum.lean)

The remaining six weights are assigned in residue order $7,15,3,11,5,13$. Each assignment is discarded as soon as two pairs of the same product class have equal tags. An independent enumeration counted the following prefixes after seven of the eight weights were assigned. The six searches together made 105,220 tag-inequality comparisons in that enumeration. The Lean proof checks that no final weight works in any of the six cases. The previous product-dependent lower bound already rules out $k<7$. [Finite certificate](../PrimeFactors/FixedSixteenWeightMinimum.lean) · [Earlier lower bound](how-many-values-one-additive-reading-needs.md)

| Cyclic modulus $k$ | Seven-weight prefixes | Complete tables after normalization |
| --- | ---: | ---: |
| 7 | 0 | 0 |
| 8 | 0 | 0 |
| 9 | 16 | 0 |
| 10 | 13 | 0 |
| 11 | 226 | 0 |
| 12 | 208 | 0 |

For a supplied valid tag, the existing decoder checks at most six candidate pairs in the given product class. For example, the known product residue 9 and tag 6 select $\{11,11\}$ in the fixed table. Obtaining the tag from an unknown product still requires evaluating the corresponding weighted divisor information. If the weights may instead depend on the public product residue, the optimal modulus remains four or seven according to the branch. [Decoder and product-dependent optima](../PrimeFactors/SixteenResiduePairSignature.lean)
