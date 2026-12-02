# When one short relation still separates two rows

Consider two possible pairs of endings at a prime grid width $d>50$. For each positive site $j$, the answer for a pair $(a,b)$ is the parity of the sum of the least residues $ja\bmod d$ and $jb\bmod d$. Suppose the pairs have the same product modulo $d$ and are distinct up to swapping and simultaneous negation. They differ somewhere by site $\lceil d/3\rceil$ whenever all their short odd relations lie on one integer line. This includes comparisons with several surviving relations. [First-third theorem](../PrimeFactors/OddGridRankOneThird.lean)

A short odd relation is an integer tuple $(k_1,k_2,k_3,k_4)$ with odd coordinates of magnitude at most 25 and $k_1a+k_2b+k_3c+k_4e\equiv0\pmod d$. The line condition means every such tuple is an integer multiple of a fixed vector $A$. An empty collection qualifies. When a relation occurs, the entries of $A$ are odd. If they are all $\pm1$, a signed sum of the four endings vanishes and an earlier counting argument gives separation. If some entry has magnitude at least three, the fraction of distinguishing sites can be bounded without assuming equal products. [Signed sums](../PrimeFactors/OddGridSignedRelationThird.lean) · [Quantitative bound](../PrimeFactors/OddGridRankOneThird.lean)

The degree-25 approximation to a square wave has thirteen positive, decreasing sine coefficients $\beta_1,\beta_3,\ldots,\beta_{25}$. Averaging a product of four approximations over the grid removes every term except a short odd relation. If some coordinate of $A$ has magnitude at least three, the tuning that allows the largest total absolute coefficient is $(1,1,1,3)$ up to signs and permutation. Only the multipliers $t=\pm1,\pm3,\pm5,\pm7$ can then contribute. Setting $\beta_k=0$ for $k>25$ gives the normalized bound

$$
\frac{2}{16}\sum_{t=1,3,5,7}\beta_t^3\beta_{3t}
=0.10272961107585578\ldots < \frac{10273}{100000}.
$$

Combining this exact coefficient calculation with the error bound for the square-wave approximation gives $181d<1{,}200{,}000E$, where $E$ counts the differing sites through $\lceil d/3\rceil$. In particular, at least one of those sites differs. [Fourier coefficients](../PrimeFactors/OddGridRankOneSpectrum.lean) · [Character orthogonality at every arity](../PrimeFactors/OddGridResonantCoefficientSum.lean) · [Line bound](../PrimeFactors/OddGridRankOneCoefficientBound.lean) · [Approximation error](../PrimeFactors/OddGridAbsoluteSineMean.lean)

At the selected prime width 50,021, the rows $(1,44414)$ and $(51,35199)$ have the same product, 44,414 modulo 50,021. They were chosen to satisfy the relation $(1,1,1,3)$. An independent exact replay checks that all eight multiples above occur and that these are the only short odd relations. The smoothed correlation attains the stated coefficient bound before rounding. Direct parity calculations give 7,661 differences among the first 16,674 sites, including the first one, and 11,216 differences among all 25,010 positive half-grid sites. [Exact rational and integer control](../tests/test_rank_one_fourier.py)

The bounded relation check for specified rows forms $26^2=676$ pair sums on each side and examines every matching pair of sums. Applying the result to an unknown product requires the grid readings as a separate input. A direct scan for site $j$ reaches $\lfloor jN/d\rfloor$ Jacobi symbols. Comparisons with independent short relations require other arguments. [Observation model](what-a-rational-prefix-grid-determines-at-an-odd-prime.md)
