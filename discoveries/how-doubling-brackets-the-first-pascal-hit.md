# How doubling brackets the first Pascal hit at every factor ratio

For $803=11\cdot73$, the four Pascal streams at scales one and two first reveal a factor at column 33. At the old balanced search cap $\lfloor803/3\rfloor=267$, **all four gcds are 1**. The first hit lies between the public probes 32 and 64. Doubling from one and then bisecting this interval finds 33, whose gcd with 803 is 11. The method uses only 803 and the scale budget to choose each query. [Bounded run](../tests/test_pascal_doubling_search.py)

Let $N=pq$ with distinct primes $p<q$. Choose $1\le B<p$, so every scale from 1 through $B$ is coprime to the product. For an input with no size promise about $p$, trial division through $B$ either finds a divisor or verifies this condition. At column $k$, ask whether any $\binom{aN-1}{k}$ or $\binom{aN+k}{k}$ with $1\le a\le B$ shares a factor with $N$. The combined answer is monotone as long as $k<p^2$. There its first positive index is

$$
T=p\min_{1\le a\le B}\min(aq\bmod p,\ p-(aq\bmod p)).
$$

Dirichlet approximation gives $(B+1)T\le p^2$ and $\gcd(T,N)=p$. The earlier balanced hypothesis guaranteed that the public cap $N/(B+1)$ lay in the monotone region. The proof of monotonicity below $p^2$ works at any prime ratio. [Threshold and approximation](../PrimeFactors/PascalTwoSidedMenu.lean) · [Balanced comparison](how-many-pascal-columns-a-two-sided-search-needs.md)

Probe $1,2,4,\ldots$ until the first yes. That power $U$ is the least power of two greater than or equal to $T$. Since $T\ge p\ge2$,

$$
T\le U<2T\le p^2.
$$

This proves the search stops before leaving the monotone region despite never knowing $p$ or $T$. The preceding probe $U/2$ returned no. Bisection on that bracket needs at most $\log_2 U-1$ further yes/no decisions. Including doubling, at most $2\lceil\log_2 T\rceil$ decisions suffice, each costing up to $2B$ coefficient gcds. [All-ratio bracketing theorem](../PrimeFactors/PascalDoublingSearch.lean)

On 803 the twelve decisions used 48 binomial gcds when all four streams were evaluated. If the evaluator provides the raw gcds, column 64 already contains 11. Trial division finds 11 directly. The smaller number of decisions gives an index bound and leaves the cost of the binomials at those indices to be paid. [Exact row computations and public query sequence](../tests/test_pascal_doubling_search.py)
