# How sign-related lanes can share modular powers

Equal square classes can share the [small rational approximation](choosing-a-quadratic-collision-row-with-smaller-integers.md) that picks weights $a,t$. Their giant exponents still differ. The Chinese remainder theorem (CRT) lets us build those powers from a shared set of components. A corresponding shift of the baby index preserves every collision gcd.

## Why the signs are enough

Let $j$ be the candidate factor remainder modulo $m$, with $aj^2\equiv tN\pmod m$. The quadratic row has intercept $B=mb-2aj$, which satisfies $jB\equiv-aj^2-tN\pmod{m^2}$. At any component $r$ dividing $m$, stationarity gives $B+2aj\equiv0\pmod r$. Replacing $j$ by $j+rh$ changes $jB+aj^2+tN$ by $rh(B+2aj+arh)$, a multiple of $r^2$. Consequently $B\bmod r^2$ depends only on $j\bmod r$, and replacing $j$ by its negative negates this local intercept.

For $m$ the product of distinct odd primes, the remainders with a given unit square differ by choices of these local signs. Pick centered CRT components $C_i$, each supported at one squared prime modulus. Their signed sum $S=\sum_i\epsilon_i C_i$ represents the correct lane intercept modulo $m^2$. The new exponent differs from the original by $S-B=m^2z$. Thus the baby index moves from $i$ to $i+z$. Subtracting the translated powers multiplies the old difference by a unit and preserves its gcd with $N$. [Lean local sign law, CRT construction and gcd](../PrimeFactors/CollisionInterceptSigns.lean)

Starting with the exponent having all negative signs, flipping component $i$ multiplies the giant power by a precomputed power with exponent $2C_i$. A group with $k$ components and all $2^k$ sign choices needs one starting power, $k$ toggle powers and $2^k-1$ modular multiplications to assemble the group. This count excludes CRT construction and the shared baby table.

Lean bounds the index shift for a centered row. With $D=j^2+m^2X^2$, $w=mc-jb$, $|2(jc+mbX^2)|\le D$ and centered components $2|C_i|\le m^2$, it suffices to have
$$
\frac{|jw|}{mD}+\frac{2|aj|}{m^2}<\frac12.
$$
Then $|z|\le\lceil k/2\rceil$. A shared baby interval can be extended by this many positions at each end. The proof gives sufficient public conditions, including $16\le K$, $K^2\le m$, $N\le4D$ and $(K+1)|w|\le N$ together with the coefficient and lane bounds. The measured $K=10$ example below uses its explicitly checked shifts. [Lean interval bound](../PrimeFactors/CollisionInterceptWindow.lean)

## What changes in a complete search?

For $N=16{,}000{,}580{,}003$, $m=105=3\cdot5\cdot7$, and base two, the 48 unit lanes form six groups of eight. Each search inferred its range from the public product and the balance assumption that the larger prime is at most twice the smaller. Both recovered the factors **100,003 and 160,001**. The batch computes products of differences and checks one gcd per lane, with individual checks available for a saturated gcd. [Reproducible search and counters](../experiments/collision_sign_orbits.py)

| Complete finite scan | Centered exponents | Signed CRT |
| --- | ---: | ---: |
| Fixed-base giant generation, modular squares and products | 963 | 311 |
| Baby entries | 669 | 671 |
| Baby seed and stride powers | 13 | 18 |
| Baby rolling multiplications | 668 | 670 |
| Batch multiplications | 32,064 | 32,160 |
| Total full-modulus squares and products | **33,708** | **33,159** |
| Batch gcds | 48 | 48 |

Caching only the shared exponent gives 459 operations for giant generation on this example. The signed version also uses three small-modulus inverses for its CRT projectors. All setups need one inverse of the base. Five lanes had shift $-1$, 35 had zero and eight had $+1$. The search verified all 32,112 original lane/index gcds against their translated counterparts. At lane 11 a gcd of 160,001 becomes one if the exponent is changed and the baby index is left at its old value. An independent example at $25{,}283$ gives the same failure and recovers 131 after moving index $-1$ to $-2$.

The signed method saved **549 full-modulus operations**, about 1.63% of this complete finite scan. Two paired timing runs on one arm64 machine with CPython 3.9.6 gave 3.722/3.748 ms and 3.947/3.834 ms for centered/signed. The faster method changed between runs. On larger inputs the cost depends on how the collisions are batched.

## How many rows remain at 2,048 bits?

For **every odd 410-bit modulus**, the unit remainders give more than $2^{344}$ distinct small slopes $j^2/N\bmod m$ when $N$ is invertible modulo $m$. Even allowing multiple slopes to reuse one bounded pair $(a,t)$, covering all such slopes with $1\le a\le\lfloor\sqrt m\rfloor$ requires more than $2^{139}$ distinct pairs. A fixed $(a,t)$ can serve at most $\gcd(a,m)$ slopes. If $m$ is an odd prime, one representative chosen per slope gives exactly $(m-1)/2$ different pairs for any cap below $m$. These are lower bounds on explicit enumeration of these classes. Other factoring strategies may use different information. [Lean population proof](../PrimeFactors/ProjectedSlopeMenuPopulation.lean)
