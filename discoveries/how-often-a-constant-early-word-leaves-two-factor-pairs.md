# How often does a constant early word leave two factor pairs?

At prime grid width **1,009**, take all **1,016,064** ordered pairs of nonzero residues, with their product remainder supplied. Exactly **12 rows**, one in 84,672, have both a constant normalized first-third word and two genuinely different possible factor pairs. Six lie in public product class 3 with an all-zero word. Six lie in class −3 with an all-one word. Swapping the two factors or negating them together counts as the same possible pair.

The scan includes sites 1 through **⌊1,009/3⌋ = 336**. “Normalized” means removing two public floor terms from each inclusive Jacobi-prefix parity. The sample gives equal weight to all ordered modular pairs. It specifies neither the probability for a given integer nor a distribution on prime inputs. [Population and numerical control](../PrimeFactors/OddPrefixFlatPopulation.lean) · [Measured parity identity](../PrimeFactors/EarlyOddGridPopulation.lean)

## The exact count at every prime width

Let d > 6 be prime. A normalized zero word through ⌊d/3⌋ allows equal endings (a,a). There are exactly four additional ordered rows across **all** products, the swaps and simultaneous negatives of (1,3). All four have product 3. If 3 is a square modulo d, its two square roots contribute exactly two diagonal rows in that public class. Those two rows represent one further possible pair. If 3 is a nonsquare, the four off-diagonal rows already represent a single pair. Negating the second ending gives the matching all-one classification at public product −3.

Consequently exactly **12** ordered rows admit two possible pairs from a constant word if 3 is a square modulo d, and **zero** if it is a nonsquare. Every other constant word determines its pair up to the two stated symmetries. Each admissible row can be realized by distinct primes larger than any specified threshold. [Exact set and cardinality](../PrimeFactors/OddPrefixFlatPopulation.lean) · [Prime realization](../PrimeFactors/EarlyOddGridPopulation.lean)

Rounding changes the answer. The previously checked ceiling endpoint ⌈d/3⌉ detects every flat row. The family (1,3) versus (s,s), with s² = 3 modulo d, was already known to need that last site. The new count proves these examples and their all-one counterparts exhaust the ambiguity from constant words at the floor endpoint. Nonconstant observations have a separate uniqueness question. [Earlier first-third theorem and sharpness examples](when-the-first-third-detects-a-flat-parity-grid.md)

## A bound for shorter scans

Fix an integer H ≥ 2 and a prime d > 2H. Put K = ⌊d/H⌋. Among all products together, the number of ordered pairs of **unequal** residues producing the normalized zero word through K is at most

$$
4\sum_{j=1}^{H-2}\sum_{h=1}^{\lfloor(H-2)/j\rfloor}(H-1-jh).
$$

For H equal to 3, 5, 8 and 16 this bound is respectively 4, 36, 164 and 1,076. The bound is independent of d. For fixed H, the proportion of all ordered unit pairs that are unequal and give the zero word therefore falls at least as fast as a constant times 1/(d−1)². Equal pairs always give zero. Some unequal rows in this bound are identified by their product and word up to the allowed symmetries. [Uniform counting theorem](../PrimeFactors/OddPrefixFlatPopulation.lean)

To see what is being counted, sort the two positive representatives a < b. Their first bits agree, so a and b have the same parity. Their later bits force ⌊ja/d⌋ = ⌊jb/d⌋ at every scanned site. Each floor starts at zero and rises by either zero or one at each step, so its parity sequence fixes every increment.

Write c = (a+b)/2 and h = (b−a)/2. Dirichlet approximation supplies integers j and m with 1 ≤ j ≤ K and |jc−md| ≤ d/(K+1) < H. If this distance were at most jh, the multiple md would lie between ja and jb. Unit residues and j < d exclude either endpoint, so the two floors would differ. The signed integer offset t = jc−md must satisfy jh < |t| < H. For each j, h and signed offset t, the congruence jc = t modulo d fixes the center c. Counting the available offsets and the two orders gives the displayed sum. Bounding each inner term by H and using the harmonic sum bounds its growth by O(H² log H). [Descriptor and counting proof](../PrimeFactors/OddPrefixFlatPopulation.lean)
