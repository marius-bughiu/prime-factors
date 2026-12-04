# When a trillion Chebyshev updates still give no split

For one deliberately constructed **2,048-bit product of two 1,024-bit primes**, choose a seed uniformly among all residue classes and iterate $x\mapsto x^2-2$ a trillion times. Even if every pair of values is compared, the probability of *any* equality modulo either prime is **less than $2^{-132}$**. A proper factor from a pair difference requires at least one such equality. The same bound holds at every horizon strictly below $2^{126}$. The proof counts seeds exactly enough to establish the inequality, without running a trillion steps. [Full-width theorem](../PrimeFactors/ChebyshevLargeSeedObstruction.lean) · [Selected factors and primality certificates](../PrimeFactors/ChebyshevLargeSeedControl.lean)

This answers a cost question left by the shorter comparison schedule. That schedule retains all splits visible by time $T$. On this input the chance that even one split is available can still be tiny. The result concerns this map, this chosen input and uniform seeds. For multiple uniform seeds the union bound gives at most the number of draws times the single-seed bound. A different map or a choice of seed correlated with the factors requires its own analysis. [Width-capped comparison schedule](how-long-a-chebyshev-orbit-tail-can-be.md)

## Why the possible starting values are scarce

At an odd prime $p$, every seed can be written as $z+z^{-1}$ over a field extension. The order of $z$ divides either $p-1$ or $p+1$. Iterating the map squares $z$, and two traces agree precisely when the two powers are equal or inverse. If an odd prime $r$ divides the order of $z$, any repeat separated by $t>0$ steps forces $2^t\equiv\pm1\pmod r$. This is independent of the starting index of the comparison. [Classical orbit description by Vasiga and Shallit](https://cs.uwaterloo.ca/~shallit/Papers/vas.pdf#page=14) · [Formal trace and order reduction](../PrimeFactors/ChebyshevRareShortRepeats.lean)

Choose an obstructing prime $r\mid p-1$ for the split group and $s\mid p+1$ for the other group, with no such signed return through $T$. A returning seed must come from the subgroups of orders $(p-1)/r$ and $(p+1)/s$. Pairing each lift with its inverse bounds the total number of returning seeds at $p$ by
$$
B_p=\tfrac12\big((p-1)/r+(p+1)/s\big).
$$
The two inversion-fixed elements are shared by both groups. The Chinese remainder theorem then bounds the fraction of all $pq$ seeds with a local repeat by $B_p/p+B_q/q$. At the small prime $67$, with $r=11,s=17,T=3$, the bound five is attained exactly at the seeds $0,1,2,65,66$. [Lean count, overlap and CRT](../PrimeFactors/ChebyshevRareShortRepeats.lean) · [Independent integer controls](../tests/test_chebyshev_large_seed_obstruction.py)

## How the full-width example was chosen

Use $r=21\cdot2^{128}+1$ and $s=111\cdot2^{128}+1$. Both are prime. The congruences $2^{21\cdot2^{126}}\equiv-1\pmod r$ and $2^{111\cdot2^{126}}\equiv-1\pmod s$ imply that a signed return at either modulus requires $2^{126}\mid t$. [Signed-order witnesses in Lean](../PrimeFactors/ChebyshevSignedOrderControl.lean) · [Direct modular-power check](../tests/test_chebyshev_signed_order_control.py)

The two large primes are each 1 modulo $2^{600}r$ and $-1$ modulo $s$. They come from the same arithmetic progression, beginning the searches at $13\cdot2^{1020}$ and $15\cdot2^{1020}$. Primality has short modular witnesses at bases 3 and 7, respectively. Lean verifies both widths, the product, its factorization, and the final probability bound by integer arithmetic. The independent Python check reconstructs the progression and both prime values. The unhinted benchmark receives only the product and one Fermat midpoint. It reports the entire product as unresolved under that budget. [Reproducible construction](../tests/test_chebyshev_large_seed_obstruction.py) · [Factorization certificate](../PrimeFactors/ChebyshevLargeSeedControl.lean)
