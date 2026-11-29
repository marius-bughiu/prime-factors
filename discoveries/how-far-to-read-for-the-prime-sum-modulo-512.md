# How far to read for the prime sum modulo 512

Suppose the known number $N=pq$ is one modulo eight, with $p,q$ distinct odd primes. Its remainder modulo 512 permits fourteen residues for $p+q$, in seven pairs of the form $\{s,-s\}$. **Four preselected parity bits identify the pair. Three suffice if each question can depend on earlier answers.** Each bit is the parity of a Jacobi sum from 1 through $\lfloor bN/64\rfloor$, for an odd numerator $1\le b\le31$. The public value $N\bmod64$ selects the questions and $N\bmod512$ converts the resulting label into a pair of sum residues. [Finite sampling theorem](../PrimeFactors/RawPrefixSumSampling.lean) · [Fourteen initial sums](../PrimeFactors/SixReadingSumPopulation.lean)

| $N\bmod64$ | Four sites attaining the earliest endpoint | Earliest last numerator with three adaptive questions | Earliest last numerator with three questions in increasing order |
|---:|:---|---:|---:|
| 1 | 1, 5, 11, 17 | 25 | impossible |
| 9 | 3, 5, 7, 9 | 23 | impossible |
| 17 | 1, 3, 5, 7 | 11 | 21 |
| 25 | 1, 3, 5, 11 | 25 | 25 |
| 33 | 1, 3, 7, 11 | 19 | 19 |
| 41 | 1, 3, 11, 13 | 17 | 19 |
| 49 | 7, 11, 13, 15 | 15 | impossible |
| 57 | 1, 5, 9, 13 | 15 | impossible |

A single list chosen for all products needs **six** sites. The numerators **3, 5, 7, 11, 13, 17** achieve both the minimum size and the earliest possible worst-case endpoint. In each public panel there are 203 winning four-site lists among the 1,820 possibilities. Across all panels there are 280 winning six-site lists. The three-question column allows requests to move backwards. Requiring successive requests to increase gives the last column. Seven distinct outcomes in every panel already force at least three binary answers in the worst case. [Exact counts and witnesses](../benchmarks/raw-prefix-sum-sampling.json) · [Exhaustive menu and decision-tree search](../experiments/raw_prefix_sum_sampling.py)

## Why the cutoffs are necessary

For $x=\lfloor bN/64\rfloor<N$, the parity of the signed prefix equals the parity of the count of integers through $x$ coprime to $N$. Inclusion–exclusion gives the bit

$$
\left(\left\lfloor bN/64\right\rfloor+
      \left\lfloor bp/64\right\rfloor+
      \left\lfloor bq/64\right\rfloor\right)\bmod2.
$$

The factors in this formula let us verify every possible reading. They are unnecessary when directly measuring a prefix from the product. At each fixed $N\bmod512$, all 256 odd residues for the first factor can be paired with $q\equiv Np^{-1}\bmod512$. They produce nine distinct full words of sixteen bits. Even with all sixteen bits, every full word permits both signs of its sum residue. Simultaneously negating the factor endings exchanges the two sums and preserves every bit. Two words with different sum outcomes must differ at a selected position for the list to succeed. Lean checks the finite table against the prefix identity, verifies both the preselected lists and the three-answer trees, and uses pairs of words to exclude every smaller preselected list. The exact three-query endpoint minima and increasing-order restrictions come from the exhaustive Python replay. Dirichlet's theorem makes every residue row realizable by two distinct primes above any prescribed lower bound. [Prefix identity](../PrimeFactors/PrimeProductGridDigits.lean) · [Reduction to factor endings](../PrimeFactors/DyadicParityLaneCollapse.lean) · [Sampling and realization proofs](../PrimeFactors/RawPrefixSumSampling.lean)

For example, $4097=17\cdot241$ and $14849=31\cdot479$ are both one modulo 512. **Every** odd numerator through 15 returns one for both products. At 17 the first returns zero and the second returns one. Their sums are 258 and 510, giving opposite pairs $\{254,258\}$ and $\{2,510\}$. Even taking all eight earlier readings leaves these pairs indistinguishable from those bits and the public remainder. The replay checks a similar pair of actual products for each row of the table. Its signed Jacobi sums and coprime counts are evaluated independently at the same integer positions. [Sixteen direct measurements](../benchmarks/raw-prefix-sum-sampling.json) · [Primality and acquisition checks](../tests/test_raw_prefix_sum_sampling.py)

## What the readings cost

A shared direct scan through the largest requested $b$ visits exactly $\lfloor bN/64\rfloor$ positions. A signed-sum implementation evaluates one Jacobi symbol per position. A parity-only implementation can toggle a bit whenever the gcd with $N$ is one. In the latter scan, the first nontrivial gcd already supplies a factor. A forward scan serving backwards requests would need to retain earlier prefix parities or revisit earlier positions. For $2^{2047}\le N<2^{2048}$, even the best public row's direct schedule visits at least $\lfloor7\cdot2^{2047}/64\rfloor$ positions. Knowing which four questions to ask does little to reduce that cost. [Measured positions on the toy examples](../benchmarks/raw-prefix-sum-sampling.json)

The optimality proofs concern distinctions available from these sixteen raw parity questions and the public remainder. Other acquisition methods have different costs. For example, a smoothed single-cutoff formula can recover an entire signed prefix using $O(\sqrt N\,\mathrm{polylog}\,N)$ bit operations under its stated precision analysis. Six even-order quadratic readings also determine the opposite pair by a different arithmetic calculation. Both descriptions still leave the sign of the sum residue and the unknown factors to be determined. [Smoothed one-cutoff bounds](smoothing-one-jacobi-prefix-at-a-time.md) · [Six even-order readings](six-readings-for-the-low-bits-of-the-prime-sum.md)
