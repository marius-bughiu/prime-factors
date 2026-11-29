# How many values one additive reading needs

Suppose $N=pq$ with distinct odd primes, and we want the unordered pair of prime remainders modulo 16. The product remainder $r$ is already known. Give each odd remainder $a$ a weight $w_r(a)$ and read the single sum $w_r(p)+w_r(q)$ modulo $k$. If $r=1$ or $9$, **seven values are necessary and sufficient**. For every other odd $r$, four suffice and are necessary. All 36 unordered pairs of odd remainders modulo 16 occur for pairs of distinct primes at most 97. [Exact table sizes, decoder and prime witnesses](../PrimeFactors/SixteenResiduePairSignature.lean)

The reason concerns equal remainders. Once the first remainder $a$ is chosen, its partner must be $r/a$ modulo 16. This partitions the eight odd residues into pairs and fixed points. At $r=1,9$ there are four fixed points and two distinct pairs. Six possible answers would ordinarily fit in six values, but the four fixed points must receive distinct *doubled* weights. Modulo six only three doubles occur. A seven-valued table has enough doubles. At every other $r$ the four pairs have no fixed points, so each can take its own label. [Conditional tables and the lower bound](../PrimeFactors/SixteenResiduePairSignature.lean)

A table can also be **fixed in advance**. In order of the odd residues $1,3,5,7,9,11,13,15$, the eight weights $0,0,1,2,1,3,8,10$ modulo 13 distinguish all pairs given the product residue. Thirteen is optimal. A separate proof rules out every smaller modulus by normalizing two weights and checking the remaining assignments. [Lower-bound proof and counts](thirteen-is-the-minimum-for-a-fixed-modulo-sixteen-reading.md) The earlier modulus-eight result includes a proof of optimality for both the fixed and product-dependent choices. [Modulus-eight theorem](one-weighted-reading-for-the-prime-classes.md) · [Fixed table modulo 16](../PrimeFactors/SixteenResiduePairSignature.lean)

## The exact count at every higher binary precision

For every $e\ge5$ the minimum cyclic alphabet size when the weights may depend on $r=N\bmod 2^e$ is

$$
 k_{\min}=2^{e-2}+\begin{cases}2,&r\equiv1\pmod8,\\0,&\text{otherwise.}\end{cases}
$$

For instance, modulo 32 the minimum is ten or eight, and modulo 1,024 it is 258 or 256. In general, let an involution on a finite set of size $g$ have $f$ fixed points. Any additive alphabet must provide at least $(g+f)/2$ orbit labels and at least $f$ distinct doubles. These two conditions are sufficient. Label the fixed points with distinct doubles, then assign a remaining label to each two-element orbit by putting zero on one member and the label on its partner. The number of square roots of an odd residue modulo $2^e$ supplies $f$ in this application. [General capacity theorem and all-depth specialization](../PrimeFactors/SixteenResiduePairSignature.lean)

The weight sum can be obtained from the divisor coefficient at $N$ by removing the known terms at 1 and $N$. If two adjacent divisor prefixes are used, fix the weights from $N$ before evaluating **both** prefixes. The bounds above concern how much information the answer contains. Computing such a weighted prefix from the product costs additional work. The cube-root-scale evaluator in this repository covers the explicit modulus-eight weights. The proof for arbitrary precision establishes existence of a suitable table. [Prefix identity](../PrimeFactors/SixteenResiduePairSignature.lean) · [Cost measured at period eight](grouping-eight-periodic-divisor-readings.md)
