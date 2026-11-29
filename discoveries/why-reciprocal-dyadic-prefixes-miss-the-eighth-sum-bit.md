# Why reciprocal dyadic prefixes can miss the eighth prime-sum bit

Take two products, 72,217 = 257 × 281 and 24,601 = 73 × 337. Both leave remainder 25 modulo 256. For each product, start summing its Jacobi symbols at 1 and stop at the integer part of the product divided by 2, 4, 8, 16, 32, 64 or 128. All seven sums are even for both products. Yet the two prime sums are 538 and 410. Their remainders modulo 256 are 26 and 154, and both are already 2 modulo 8, so the usual choice of sign agrees. [Direct signed-sum controls](../tests/test_dyadic_prefix_ceiling.py)

This ambiguity persists at every finite depth. Choose any finite number of low product bits, any finite set of cutoffs of the form $N/2^j$ with $j\ge1$, and any lower bound for the four primes. There are two products that agree on all those low bits and all those parity readings, with signed prime sums still equal to 26 and 154 modulo 256. Two readings suffice to determine the sum modulo 128 under the same sign convention. An eighth bit in general requires information outside this measurement model. Both the full product and the integer values of the character sums could contain additional information. [Ceiling theorem](../PrimeFactors/DyadicPrefixSumCeiling.lean) · [Seven-bit formula](two-prefix-parities-for-a-signed-prime-sum.md)

## How the two products can keep agreeing

For distinct primes, the parity at $N/2^j$ is the XOR of binary digit $j$ of $N$, $p$ and $q$. Therefore it suffices to match the low bits of the product and the bitwise XOR of its factors. Consider residue pairs $(1,25)$ and $(73+128t,81+128t)$. Each pair has XOR 24. The sums of the second pair are always 154 modulo 256. Their product is

$$25+256(23+77t+64t^2).$$

Suppose the polynomial in parentheses is divisible by $2^k$. Replacing $t$ by $t+2^k$ changes it by $2^k$ times an odd number. One of the two choices thus makes it divisible by $2^{k+1}$. Induction aligns the product residues to any requested depth. Every chosen class is odd, so Dirichlet's theorem on primes in arithmetic progressions supplies actual primes in each class above the requested bound. This existence argument gives neither a size interval for the witnesses nor an evaluation shortcut. [Lifting and prime realization](../PrimeFactors/DyadicPrefixSumCeiling.lean)
