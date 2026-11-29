# Smaller prefix readings chosen from the product

For every product of two distinct 1,024-bit primes, two exact divisor-prefix readings of **at most 1,017 bits each** suffice to reconstruct the sum and factors. When $N\\equiv3\\pmod4$, at most **1,016 bits each** suffice. The earlier uniform choice used 1,019 bits. The new decoder examines at most 24 small-modulus conditions and performs a single quadratic reconstruction. The readings themselves still require exact information about large divisor sums. [Lean choice, decoder and reconstruction](../PrimeFactors/AdaptivePrefixModulus.lean) · [Earlier 1,019-bit choice](reading-modular-divisor-prefixes.md)

Let $S=p+q$, $L=2^{1023}$ and $H=\\lfloor\\sqrt N\\rfloor$. From $L\\le p<q<2L$ we get
$$2H\\le S,\\qquad 64S<128(H+1)+11L.$$
For $d=q-p<L$, squaring proves $128p+53d<128(H+1)$, which gives the upper bound. The interval is narrow enough to contain only one number in the final congruence class. We obtain $S\\bmod m$ by subtracting $P(N-1)\\bmod m$ from $P(N)\\bmod m$. [Width bound and modular subtraction](../PrimeFactors/AdaptivePrefixModulus.lean)

| Public conditions | Read each prefix modulo | Effective factor-sum modulus |
| --- | --- | --- |
| $N\\equiv1\\pmod4$, $N\\equiv1\\pmod3$ | $m=2^{1017}-5$ | $12m$ |
| $N\\equiv1\\pmod4$, $N\\equiv2\\pmod3$ | $m=2^{1017}-1$ | $12m$ |
| $N\\equiv3\\pmod4$, $N\\equiv1\\pmod3$ | $m=2^{1016}-1$ | $24m$ |
| $N\\equiv3\\pmod4$, $N\\equiv2\\pmod3$ | $m=2^{1016}-3$ | $24m$ |

The product supplies $S\\equiv N+1\\pmod4$ for all these inputs, and modulo eight in the last two rows. When $N\\equiv2\\pmod3$, it also supplies $S\\equiv0\\pmod3$, so $m$ is chosen coprime to three. When $N\\equiv1\\pmod3$, the reading already specifies $S\\bmod3$. That selects one of $+(N+1)$ and $-(N+1)$ modulo nine, giving a factor of three beyond $m$. Here $m$ contains precisely one factor of three. These choices cover all products with the stated prime widths. [Ternary lift](../PrimeFactors/DivisorPrefixModThree.lean) · [Dyadic information](../PrimeFactors/OrderDivisorSumBits.lean)

Four hash-selected 32-bit control products have the four respective combinations of residues. Using nine- or eight-bit readings, each had three candidates after the dyadic test and one after the ternary test. For 2,332,810,189, the lower prefix read 484 and the upper read 374 modulo 507. Their wrapped difference and the product give the sum 97,234 and the primes 43,067 and 54,167. Across the four controls the shorter readings and the earlier eleven-bit readings both took 459,284 scalar row divisions. [Actual residues and operation counts](../benchmarks/ramified-sum-residue.json) · [Kernel-checked decodes](../PrimeFactors/AdaptivePrefixModulus.lean)

The bound concerns exact reconstruction from one congruence class and the public width interval. It is possible to use shorter readings by testing more candidate sums for a square discriminant. This experiment measures the information needed by the stated decoder. [Lifts and remaining candidates on 5,530 smaller products](using-one-factor-sum-residue-twice.md)
