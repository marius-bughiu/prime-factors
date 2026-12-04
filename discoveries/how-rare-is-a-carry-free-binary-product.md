# How rare is a carry-free binary product?

Take two distinct 1,024-bit primes uniformly and keep pairs whose product has 2,048 bits. **Fewer than one pair in $2^{635}$ satisfies the carry-free formula's promise at any binary radix.** This includes trying every radix after seeing the product. The bound concerns the two coefficient inequalities that justify the formula. The frequency of successful gcds outside those inequalities remains unmeasured here. [Population proof](../PrimeFactors/CarryFreeRadixPopulation.lean) · [Radix formula](../PrimeFactors/CarryFreeRadixProduct.lean)

Write the factors as $p=a2^k+b$ and $q=c2^k+d$, with both leading blocks positive. The low blocks are positive since the primes are odd and $k\ge1$. The two conditions are $bd<2^k$ and $ad+bc<2^k$. Each high block is at least $2^{1023-k}$. Thus $ad+bc\ge2^{1024-k}$ forces $k\ge513$. The positive high blocks also give $k\le1023$. For fixed $k$, each high block has at most $2^{1024-k}$ choices.

- **For $513\le k\le682$**, the middle coefficient gives $b,d<2^{2k-1023}$. Counting both high and both low blocks gives at most $2^{2k+2}\le2^{1366}$ pairs at this radix.
- **For $683\le k\le1023$**, put the first low block in $2^i\le b<2^{i+1}$. The low coefficient then gives $d<2^{k-i}$. Including both high blocks gives at most $2^{2049-k}\le2^{1366}$ pairs for this choice of $k,i$.

There are at most $2^{20}$ choices of the two indices, including the first case with a single index for its radix. The resulting bound of $2^{1386}$ includes composite coordinates and overlapping rectangles. The independently proved prime-count bound gives more than $2^{2046}/21{,}000{,}000$ eligible pairs, counting the smaller prime first. Dividing gives the stated fraction. No independence assumption on the digits or estimate of prime counts in short intervals enters the numerator. [Eligible prime population](../PrimeFactors/ChebyshevPrimeSample.lean)

At 10 bits an exhaustive check gives 1,718 eligible prime pairs and 25 that meet the promise. There are 13 hits at $k=7$ and 14 at $k=8$, with two pairs appearing at both radices. One is $769\cdot773=594{,}437$. Ordinary Fermat factorization also succeeds at its first midpoint, since $771^2-594{,}437=4$. [Small exhaustive control](../tests/test_carry_free_radix_population.py)

Requiring a nonnegative perfect-square discriminant before accepting a gcd makes the public test equivalent to the two coefficient conditions on these semiprimes. The same population bound therefore applies directly to the guarded reader. [Exact public recognition theorem](when-a-square-discriminant-forces-the-factor-digits.md)
