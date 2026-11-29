# When guessing 10 is optimal before one ninth

Stopping at numerator 14 on the width-128 grid leaves exactly one ambiguous observation. The public product is 9 modulo 128, and all fourteen Jacobi-prefix parities are even. On this observation, **10 is the most common signed factor sum modulo 32** in the two prime intervals below. It is the unique best guess if each wrong answer costs one mistake. Even this guess is wrong on **33.248% to 33.419%** of products with that observation. [Optimality and error bounds](../PrimeFactors/NinthPredictionPrimeFrequency.lean) · [The six exceptional ordered endings](the-six-residue-pairs-that-need-the-first-ninth.md)

Let $X=2^{1020}$. Count every prime product $N=pq\equiv1\pmod8$ with $10X<p\le13X<q\le16X$. Each has two distinct 1,024-bit prime factors and a 2,048-bit product. Each product occurs once. The predictor receives $N\bmod128$ and the parities of the inclusive Jacobi sums through $\lfloor jN/128\rfloor$ for $j=1,\ldots,14$. We orient $p+q$ by choosing the sign that gives 2 modulo 8. [Sample membership and product widths](../PrimeFactors/JointDyadicPrimeFrequency.lean) · [Measured observations](../PrimeFactors/NinthPredictionPrimeFrequency.lean)

| Event | Share among all eligible products | Share given the ambiguous observation |
|---|---:|---:|
| The early readings leave two answers | 0.58370%–0.58818% | 100% |
| The optimal guess is wrong | 0.19456%–0.19607% | 33.248%–33.419% |

Across the full sample, this is about one wrong answer per 512 products. The four ordered factor endings $(1,9),(9,1),(127,119),(119,127)$ give 10. The two endings $(3,3),(125,125)$ give 26. Every other attainable observation determines the answer exactly. Lean proves that choosing 10 on the exceptional observation makes mistakes precisely on the latter two cells. Any rule choosing a different answer there misses at least the four cells giving 10. [Error set and comparison with every deterministic rule](../PrimeFactors/NinthPredictionPrimeFrequency.lean)

The frequencies count actual products. Bennett, Martin, O’Bryant and Rechnitzer give an unconditional estimate for each prime residue class modulo 128 at the three endpoints. Lean takes those inequalities as premises. They put the population of every ordered residue cell between $0.99808Z$ and $1.001921Z$ for one positive $Z$. Even the upper bound on two cells falls below the lower bound on four. Applying the bounds to each group and its complement yields the percentage ranges above. [Prime interval transfer](../PrimeFactors/JointDyadicPrimeFrequency.lean) · [BMOR, Theorem 1.3 and equations (1.10)–(1.11)](https://personal.math.ubc.ca/~gerg/papers/downloads/EBPAP.pdf#page=5)

For a supplied product with the exceptional observation, both sums remain possible from those readings. Numerator 15 distinguishes them exactly. The direct scan through the early cutoff still visits $\lfloor14N/128\rfloor$ positions. These error rates describe the stated prime population and measurement information. [Exact final reading](../PrimeFactors/NinthPrefixExceptionalStates.lean)
