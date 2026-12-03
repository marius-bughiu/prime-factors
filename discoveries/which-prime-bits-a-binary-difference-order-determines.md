# Which prime bits a binary difference order determines

Let $N=pq$ with odd primes $p\equiv2\pmod3$, $q\equiv1\pmod3$, and $p<2q$. Suppose the low $w$ bits of the observed cubic difference order $D$ are supplied. **If the word is odd, it gives the low $w+1$ bits of $p$ directly**. The formula is $p\equiv2D+1\pmod{2^{w+1}}$. For $209$, an order word of $5\bmod8$ identifies $p\equiv11\pmod{16}$. The parity rule works because the two possible gap expressions, $q-p$ and $2q-p-1$, are both even. [Parity and low-bit proof](../PrimeFactors/CubicHasseDegreeBitWindows.lean) · [Definition of the observed order](how-a-finite-difference-order-determines-the-primes.md)

## When two binary words suffice

For an even order word with $w\ge2$, compare $D\bmod4$ with $(N-1)\bmod4$. If they differ, the gap $q-p=D$ is impossible for two odd primes. This leaves the linear candidate $2D+1$ and the unique odd residue solving $x(x+D+1)\equiv2N\pmod{2^w}$. To obtain the latter, start at 1 modulo 2. At each new bit keep the old word if it passes the congruence, and otherwise add the previous modulus. This takes $w-1$ tests. Indeed, the difference between the two quadratic outputs at odd $x,y$ is $(x-y)(x+y+D+1)$, with the second factor odd. The result uses only the supplied bits of $D$ and $N$. At $1,643$, the order word $8\bmod256$ leaves 17 and 53, and the latter is the actual prime. [Uniqueness and bit lift](../PrimeFactors/CubicHasseDegreeBits.lean) · [Sufficiency of reduced inputs](../PrimeFactors/CubicHasseDegreeBitWindows.lean)

## When the ordinary gap leaves many possibilities

At $36,863=191\cdot193$, the actual order is 2. Already modulo 4,096 the equation $x(x+2)\equiv36,863$ permits **64** words. They are exactly $63,127,\ldots,4095$. Completing the square gives $(x+1)^2\equiv0\pmod{4096}$, so $x+1$ is divisible by 64. More generally, if $D=2u$ and $N+u^2\equiv0\pmod{m^2}$ then the gap branch at modulus $m^2$ is equivalent to $m\mid x+u$. The 64 words in the example are solutions of the local congruence. Checking divisibility against the complete product distinguishes the genuine factors. [Singular gap theorem](../PrimeFactors/CubicHasseDegreeBitWindows.lean) · [Direct enumeration and lift checks](../tests/test_cubic_hasse_degree_bits.py)

The bit lift reduces the work **after** acquiring an order word. The proved source for the order is a table of exact translated cubic readings. A faster way to get its low bits directly from the product remains open. [Cost of the current measurement](how-a-finite-difference-order-determines-the-primes.md)
