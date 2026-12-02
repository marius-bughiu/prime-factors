# When two small rational parity words can coincide

For two distinct reduced fractions with a common denominator $v$, consider the parity of $\lceil it/v\rceil+\lceil jt/v\rceil$ at each integer phase $t\ge0$. If $1\le i<j\le3$, this sequence determines the two fractions except for **one alternating sequence**. The pairs $(1,2)$, $(2,3)$ and $(1/2,3/2)$ all produce $0,1,0,1,\ldots$. The result allows an unknown constant bit to be added to one word. Both words start at zero, so agreement at phase zero fixes that bit. The same classification applies to floors, since at a phase off a multiple of $v$ both reduced fractions add one when rounded up. [Complete equivalence and floor identity](../PrimeFactors/OddPrefixRationalPeriods.lean)

| Numerators | Denominator | Least period | First phase with value 1 |
|---|---|---:|---:|
| 1 and 2 | $v$ odd | $2v$ | $\lfloor v/2\rfloor+1$ |
| 1 and 3 | $v>1$, coprime to 3 | $v$ | $\lfloor v/3\rfloor+1$ |
| 1 and 3 | $v=1$ | 1 | No such phase |
| 2 and 3 | $v$ coprime to 6 | $2v$ | $\lfloor v/3\rfloor+1$ |

The proof counts transitions from 0 to 1 in a proposed period $T$. When there are $k$ such transitions and $p$ is another period, counting over $pT$ shows that $T$ divides $pk$. In the first two nonconstant families $k=1$. The last family has $k=3$ for $v\ge5$, with 3 coprime to $2v$. At $v=1$ its word alternates. Together, the period and the first one distinguish every pair outside the stated exception. For two proposed periods $T,S$, comparing the first $T+S$ phases suffices. Agreement there transfers the $T$-shift to every position of the second word's $S$-cycle. [Rising-edge counts and finite comparison](../PrimeFactors/OddPrefixRationalPeriods.lean)

## Four labels at a common product

Suppose four distinct reduced labels of numerator at most three represent four nonzero endings modulo a prime $d$, allowing either sign. Suppose also that each denominator occurs an even number of times, and the sum of the four ceiling parities vanishes at every phase. With four entries the denominators must occur in pairs. A single common denominator would force four distinct positive numerators among 1, 2 and 3. Thus there are two different denominators, and both pairs must give the exceptional alternating word. After doubling all four labels, the magnitudes are either $\{1,2,3,4\}$ or $\{1,3,4,6\}$. [Denominator pairing and reduction](../PrimeFactors/OddPrefixSmallRationalProducts.lean)

For a partition into two factor pairs with equal product modulo $d$, the two products of magnitudes must agree up to sign. Their squares must therefore agree. The three squared-product differences for the first set are 55, 140 and 20. The second set gives 567, 308 and 108. Every difference divides $124740=2^2\cdot3^4\cdot5\cdot7\cdot11$. **For prime $d>11$ the equal-product condition excludes every partition.** At $d=11$, the endings 1 and 2 have the same product as 6 and 4, which represent $1/2$ and $-3/2$. This checks the boundary for the rational phase calculation. [Signed-product exclusion and width-eleven control](../PrimeFactors/OddPrefixSmallRationalProducts.lean)

These statements compare a restricted family of mathematical words at known phase indices. Using their classification on an actual prime product additionally requires a proof that its measured prefix parities impose the stated phase and denominator conditions. The $T+S$ count charges comparisons after the two candidate words and a common phase are supplied. [Rational-column bridge and its hypotheses](../PrimeFactors/OddPrefixRationalWrap.lean)
