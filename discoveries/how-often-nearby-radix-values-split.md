# How often does a nearby radix value split the product?

Give the radix calculation every binary width and every integer adjustment from $-2^{128}$ to $+2^{128}$. **Fewer than one in $2^{303}$ eligible prime pairs yields a proper factor anywhere in that range.** The population is uniform over distinct 1,024-bit primes whose product has 2,048 bits. Each pair is counted once, with the smaller prime first. The bound includes choosing the width and adjustment after seeing the product. [Combined Lean theorem](../PrimeFactors/UnrestrictedRadixNeighborhood.lean)

At $B=2^k$, write $N=AB^2+SB+L$ with $S,L<B$. The unadjusted candidate is
$$
T=AB+\left\lfloor\frac{S+\lfloor\sqrt{\max(0,S^2-4AL)}\rfloor}{2}\right\rfloor .
$$
A success means $1<\gcd(N,T+\delta)<N$ for some $k\ge1$ and $|\delta|\le2^{128}$. The usual digit interval is $[AB,AB+S]$. The signed adjustment may cross either end. The formal theorem also includes $k=0$, where $T=N$ and every nonzero permitted offset has absolute value smaller than either prime.

## A factor just outside the digit interval

For $607{,}027=641\times947$, the only success at radius four, across all binary widths, occurs at $B=128$. The digits are $A=37,S=6,L=51$. The discriminant is $-7{,}512$, so $T=4{,}739$. Subtracting four gives $4{,}735=5\times947$, one below the digit interval $[4{,}736,4{,}742]$. Every candidate within both the radius-four neighborhood and its width's digit interval misses. In ordinary Fermat factorization, the 15th midpoint gives $794^2-607{,}027=153^2$. The benchmark identifier is `radix-outside-window-607027`. [Independent exhaustive fixture](../tests/test_unrestricted_radix_neighborhood.py)

## Coverage of the full-width prime population

At radius $J=2^{128}$ the four regions contribute the following upper bounds. The two interior rows assume $A>0$. If $A=0$, a positive interior candidate is at most $\lfloor N/B\rfloor$, which is smaller than either prime. Zero gives gcd $N$. A negative candidate has absolute value at most $J$, smaller than every eligible prime.

| Candidate and discriminant | Upper bound on pairs | Fraction of eligible pairs |
| --- | ---: | ---: |
| Inside, nonnegative discriminant | $2^{1718}$ | $<2^{-303}$ |
| Inside, negative discriminant | $2^{1537}(2J+1)$ | $<2^{-355}$ |
| Positive candidate below $AB$ | $2^{1035}J$ | $<2^{-858}$ |
| Above $AB+S=\lfloor N/B\rfloor$ | $130\cdot2^{1153}$ | $<2^{-861}$ |

Inside the interval, a divisible candidate must be a prescribed multiple of the prime. For a nonnegative discriminant its distance from the rounded root restricts the partner's low binary digits. For a negative discriminant the root is clipped to zero, and each fixed dividing prime, radix and partner quotient allows at most $2J+1$ odd partners. [Rounded-root population](../PrimeFactors/RoundedRadixNeighborhoodPopulation.lean) · [Clipped midpoint population](../PrimeFactors/RadixMidpointErrorPopulation.lean)

Below the interval, writing the candidate as $pm$ forces the partner to be just above $mB$. The same $m$ restricts the residue of $p$ modulo $B$. Counting the two requirements together gives at most $2^{1025}J$ pairs per width and orientation. Above the interval, the partner lies just below a radix multiple. Summing the four **pair counts** and dividing by the proved lower bound of $2^{2046}/21{,}000{,}000$ eligible pairs gives the combined $2^{-303}$ bound even when a pair succeeds in several regions. [Lower-endpoint bound](../PrimeFactors/BelowRadixWindowPopulation.lean) · [Upper-endpoint bound](../PrimeFactors/AboveRadixWindowPopulation.lean) · [Prime population bound](../PrimeFactors/ChebyshevPrimeSample.lean)

## Small exhaustive census

The census uses primes of the stated width and requires a product of twice that width. Each column counts distinct prime pairs. A pair can have both an inside and an outside hit at different trials. Once $2^k>N$, the center and both interval endpoints are zero. Checking the first such width therefore covers every larger width. [Independent census](../tests/test_unrestricted_radix_neighborhood.py)

| Bits per prime | Eligible pairs | Radius | Inside | Outside | Either |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 148 | 0 | 7 | 0 | 7 |
| 8 | 148 | 1 | 10 | 0 | 10 |
| 8 | 148 | 2 | 12 | 0 | 12 |
| 8 | 148 | 4 | 18 | 18 | 34 |
| 10 | 1,718 | 0 | 32 | 0 | 32 |
| 10 | 1,718 | 1 | 43 | 0 | 43 |
| 10 | 1,718 | 2 | 55 | 27 | 82 |
| 10 | 1,718 | 4 | 74 | 120 | 192 |

Trying every signed adjustment literally would test $2^{129}+1$ candidates per width before removing duplicates. The full-width theorem counts what the whole neighborhood contains, regardless of how its candidates are evaluated.
