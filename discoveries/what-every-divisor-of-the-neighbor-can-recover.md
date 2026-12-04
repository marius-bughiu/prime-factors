# What every divisor of the neighbor can recover

Suppose someone gives us the **complete factorization of $N+1$**. We can try every divisor as the scale for the two signed coefficient squares. This recovers 136,992,161 = 8,369 × 16,369 at scale 93, where every power of two fails. Even with this extra information, **fewer than one in $2^{485}$** eligible 2,048-bit products split by this test. The sample chooses distinct 1,024-bit primes uniformly, conditions on a 2,048-bit product, and counts each pair once. [Lean proof](../PrimeFactors/BinarySplitAllScales.lean)

## What a successful scale measures

Fix an orientation, with $P$ the plus-one output and $Q$ the minus-one output. Put $g=\gcd(P-1,Q+1)$ and $d=|P-Q-2|$. The complete set of successful integer scales is

$$\{b\ge2 : b\mid g,\quad b^2>d\}.$$

Thus at least one scale works precisely when $g\ge2$ and $g^2>d$, and $g$ itself works whenever any scale does. This gives a criterion using the true factors. From the product alone we know $g$ divides $N+1=(P-1)Q+(Q+1)$. For each candidate divisor $b$, the algorithm tries at most two signed offsets, checks the normalized discriminant for an integer square, and verifies the returned factors. For odd primes every odd successful scale also works at its double. Searching only the even divisors therefore retains all successes, including those missed by powers of two. [Gcd criterion and doubling theorem](../PrimeFactors/BinarySplitAllScales.lean) · [Normalized square and both orientations](../PrimeFactors/BinarySplitSignedScales.lean)

If the prime-power factorization $N+1=\prod r_i^{e_i}$ is supplied, listing its divisors requires enumerating $\prod(e_i+1)$ exponent choices for full enumeration. There are fewer than $2^{241}$ signed candidates at the full bit width by the repository's unconditional divisor bound. This is a worst-case upper bound. Obtaining the factorization of $N+1$ from $N$ costs additional work. The population result already gives this method all the divisors for free. Earlier unrestricted radix neighborhoods still used binary radices, with a square built from three unsigned product digits. [Candidate bound](../PrimeFactors/BinarySplitAllScales.lean) · [Divisor-count theorem](../PrimeFactors/UniformDivisorCount.lean) · [Earlier radix neighborhoods](../PrimeFactors/UnrestrictedRadixNeighborhood.lean)

## Why the population stays small

Write $X=2^{1023}$ and $T=2^{511}$, so $X=2T^2$. Charge each success to its even gcd $b=2s$. The two shifted factors have heads $a=(P-1)/b$ and $c=(Q+1)/b$ with $|a-c|<b$.

- For $s\le T$, the first head lies in an interval with at most $\lfloor X/b\rfloor+2$ choices. There are at most $2b$ offsets for its partner. Each $s$ contributes at most $2X+8T$ pairs.
- For $s>T$, group pairs by the larger head $h=\max(a,c)$. Now $sh\le X$, so $h\le2T$. For a fixed $h$, there are at most $h$ choices of smaller head, $\lfloor X/h\rfloor$ choices of $s$, and two orientations. This contributes at most $2X$ pairs per head.

The two ranges give at most $T(2X+8T)+(2T)(2X)$ pairs. The proved lower bound on the number of eligible pairs gives the stated fraction. This counts actual exact square/factor outputs over both orientations. [Finite count](../PrimeFactors/BinarySplitAllScales.lean) · [Eligible-pair denominator](../PrimeFactors/ChebyshevPrimeSample.lean)

## Small controls

On 136,992,161 the full neighbor factorization is $2\cdot3\cdot31\cdot79\cdot9323$. The only passing divisors are 93 and 186. Trying all 31 divisors above one in increasing order and the negative offset first finds the split on square 14 of 62. Ordinary Fermat needs 665 midpoints. We selected this example from the complete 14-bit census among odd-scale successes missed by every power of two. [Checked example](../PrimeFactors/BinarySplitAllScales.lean) · [Reproducible census](../experiments/binary_split_all_scales.py)

| Factor bits | Eligible pairs | Any dyadic scale | Any integer scale | Extra pairs with an odd scale | Extra pairs requiring an even scale with odd factor |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 14 | 5 | 10 | 2 | 3 |
| 8 | 148 | 25 | 87 | 33 | 29 |
| 10 | 1,718 | 112 | 545 | 172 | 261 |
| 12 | 19,546 | 365 | 3,610 | 1,290 | 1,955 |
| 14 | 228,713 | 1,873 | 22,799 | 7,600 | 13,326 |

Each row counts the whole eligible population using the gcd criterion. The census independently lists the public divisors and evaluates both integer-square tests on every pair through 10 bits, then on every 256th eligible pair in the larger rows. Run `python3 -m experiments.binary_split_all_scales` to reproduce it. [Experiment](../experiments/binary_split_all_scales.py)
