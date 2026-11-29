# How two residue lanes cancel in a grid digit

The degree-six floor formula starts with $2^{29}$ positive odd indices to test. If the two prime residues modulo 64 are supplied, just **two terms** contribute to the parity on either grid. At degree seven the long formula tests $2^{33}$ positive odd indices and the short formula keeps one term per grid. The same reduction holds at every degree from zero through seven. [Degree-six and degree-seven reduction](../PrimeFactors/HigherGridParityResidues.lean) · [Origin of the three floors](which-newton-digits-remember-the-prime-endings.md)

| Degree $r$ | Required residue modulus $L$ | Nonzero terms on each grid |
| ---: | ---: | ---: |
| 0 | 8 | 1 |
| 1 | 16 | 1 |
| 2 | 32 | 2 |
| 3 | 32 | 1 |
| 4 | 64 | 4 |
| 5 | 64 | 2 |
| 6 | 64 | 2 |
| 7 | 64 | 1 |

Here is the identity behind the reduction. Take opposite odd residues $b$ and $-b$ modulo $L$, with $0<b<L/2$. Write the denominator of the long sum as $U=2LM$ and suppose the odd multiplier $w$ is coprime to $M$. Each index $i=b+Lj$ with $0\le j<M$ pairs with $U/2-i$ on the opposite lane. The sum of $\lfloor wi/U\rfloor$ over both lanes has parity
$$
\frac{w-1}{2}+\left\lfloor\frac{bw}{L}\right\rfloor \pmod 2.
$$
Indeed, each reflected pair contributes $(w-1)/2+\lfloor 2wi/U\rfloor$ modulo two. Multiplication by $w$ permutes the residues modulo $M$. Writing $c=\lfloor wb/L\rfloor$, the complete sum of $\lfloor(wj+c)/M\rfloor$ over $j$ equals $(w-1)(M-1)/2+c$. Combining these contributions removes $M$ from the parity. [Exact affine sum and paired residues](../PrimeFactors/DyadicParityLaneCollapse.lean)

For the grid digit the multipliers are $w=pq,p,q$. Their three constant terms sum to an even number. Increasing either odd factor by $L$ changes the three remaining quotients by an even total. Lucas's theorem reduces the binomial parity test to the low digits of the squared residue. Thus each surviving $b$ contributes just the parity of $\lfloor bxy/L\rfloor+\lfloor bx/L\rfloor+\lfloor by/L\rfloor$, where $x=p\bmod L$ and $y=q\bmod L$. Degree zero already starts on the short period. [Small residue formula](../PrimeFactors/HigherGridParityDefinitions.lean) · [Proof and exact lane counts](../PrimeFactors/HigherGridParityResidues.lean)

For a check with known factors, take $1769=29\cdot61$. At degree six the grid starting at 1 keeps $b=9,15$, which contribute 260 and 434 before reducing modulo two. The grid starting at 9 keeps $b=19,27$, which contribute 551 and 783. The two resulting bits are both zero. The floor-sum collapse computes the digit from supplied residues. Finding those residues using only the product is a separate question. [Prime-product digit theorem](../PrimeFactors/PrimeProductGridDigits.lean)
