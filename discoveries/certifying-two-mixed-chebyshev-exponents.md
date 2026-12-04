# Certifying two mixed Chebyshev exponents

For either of the two deliberately chosen primes $r=21\cdot2^{128}+1$ and $s=111\cdot2^{128}+1$, a word with $a$ steps of degree two and $b$ steps of degree three has exponent $2^a3^b$. Among words with at most $10^{12}$ steps, different pairs $(a,b)$ have different exponents modulo each prime, even after identifying a residue with its negative. Reordering steps leaves the pair unchanged. This is a property of the two chosen prime moduli. Applying it to a trace orbit requires a separate statement that the order of its seed contains one of these primes. [Mixed-exponent certificates](../PrimeFactors/ChebyshevMixedOrderControl.lean) · [Primality certificates](../PrimeFactors/ChebyshevSignedOrderControl.lean)

## A short certificate for the whole triangle

Let $n=k2^{128}+1$ be either selected prime and put $g=5^{4k}\bmod n$. Direct modular exponentiation verifies that $g^{2^{125}}=-1$, so $g$ has order $M=2^{126}$. The following three integers per row give a second pair of modular-power checks, $2^{2kT}=g^u$ and $3^{2kT}=g^v$.

| $k$ | $T$ | $u$ | $v$ |
|---:|---:|---:|---:|
| 21 | 42071626475054706619428774022583032857 | 20128651066107978437 | 281081942863615768 |
| 111 | 70251641821100001743842863754285313252 | 10538038464478190100 | 2798193265593022052 |

Raising $2^a3^b$ to the even power $2kT$ removes its sign and gives $g^{ua+vb}$. For a return to $\pm1$, $ua+vb$ must be a multiple of $M$. This positive integer lies strictly below $M$ for every nonempty word of length at most $4{,}226{,}343{,}407{,}257{,}624{,}817$ at both primes.

For a comparison between words with count pairs $(a,b)$ and $(c,d)$, the same computation gives $ua+vb\equiv uc+vd\pmod M$. At the stated trillion-step budget both sides are below $M$, so they are equal as integers. Divide the row by $\gcd(u,v)$, which is 1 in the first case and 4 in the second. The two coefficients are now coprime. Reducing the equality modulo the new first coefficient forces $b\equiv d$ modulo that coefficient, which exceeds $10^{12}$ in both cases. Thus $b=d$ and $a=c$.

The independent test rediscovers the rows by computing base-five logarithms bit by bit in the projected power-of-two group and applying the Euclidean algorithm. Lean checks the six modular-power identities and the integer inequalities directly. [Row reconstruction and bounded comparisons](../tests/test_chebyshev_mixed_order_control.py)
