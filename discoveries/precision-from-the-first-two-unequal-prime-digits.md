# How the first two unequal prime digits set the precision of their sum

Let $N=pq\equiv1\pmod8$ for distinct primes. Count binary digits from zero and suppose the first two positions where $p$ and $q$ differ are $a<b$. The product and the prefix parities through position $b$ then determine **$p+q$ up to sign modulo $2^{a+b}$**. We choose the sign making the sum 2 modulo 8. For example, positions 3 and 6 give nine bits of signed-sum precision. The common last three prime digits imply $a\ge3$, so the least possible exponent on this branch is $3+4=7$. [General theorem](../PrimeFactors/DyadicDifferencePrecision.lean) · [Fixed seven-bit formula](two-prefix-parities-for-a-signed-prime-sum.md)

## What must be observed

For each $j=3,\ldots,b$, take the parity of the Jacobi-symbol sum over $1\le k\le\lfloor N/2^j\rfloor$. Compare it with binary digit $j$ of $N$. A mismatch says the primes have different digits at $j$. Thus the first two mismatches identify $a$ and $b$ without assigning either digit to a particular prime. Once these positions are supplied, the arithmetic needs only $N\bmod 2^{a+b}$. [Prefix digit identity](../PrimeFactors/DyadicPrefixSignedSum.lean) · [Finite observation criterion](../PrimeFactors/DyadicDifferencePrecision.lean)

Put $R=2^a+2^b$. Below bit $b+1$, every common digit cancels in $p-q$. The sign of $2^a$ depends on which prime owns that digit. The two possible signs of $2^b$ are identical modulo $2^{b+1}$. Consequently $p-q\equiv\pm R\pmod{2^{b+1}}$. Squaring gives more precision than this congruence alone might suggest. Write $p-q=\pm R+2^{b+1}v$. The cross term is divisible by $2^{a+b+2}$ since $2^a\mid R$, and the last term is divisible by the same power since $a<b$. It follows that

$$
(p+q)^2\equiv4N+R^2\pmod{2^{a+b+2}}.
$$

Every higher bit of the full XOR can vary without changing the square residue in this formula. If $s$ and $t$ both solve the congruence and both are 2 modulo 8, their sum is 4 modulo 8. Therefore $2^{a+b+2}\mid(s+t)(s-t)$ implies $2^{a+b}\mid s-t$. This characterizes one signed-sum residue; the true sum, after choosing its sign, supplies existence. [Square and signed-root proofs](../PrimeFactors/DyadicDifferencePrecision.lean)

One can obtain the oriented residue one binary digit at a time. Start at $s=2$ modulo eight. If the residue is known modulo $2^k$ for $k\ge3$, its two lifts differ by $2^k$. Their squares differ by exactly $2^{k+2}$ modulo $2^{k+3}$. Comparing one square with the known target chooses the next bit. This takes $a+b-3$ lift decisions after the readings have been supplied. [Root-lifting identity](../PrimeFactors/DyadicDifferencePrecision.lean)

## A nine-bit example

For $2561=13\cdot197$, the exact signed Jacobi sums through the first eighth, sixteenth, thirty-second, and sixty-fourth are **23, 12, 6, and 3**. The product is 1 modulo 512, so its binary digits in positions 3 through 6 are all zero. The odd readings occur at positions 3 and 6. The resulting square congruence is $s^2\equiv4+72^2\equiv1092\pmod{2048}$. The unique solution congruent to 2 modulo 8, taken modulo 512, is 210. Here the full XOR is 200, including an additional set bit at position 7. Both $72^2$ and $200^2$ have remainder 1088 modulo 2048. [Lean theorem and control](../PrimeFactors/DyadicDifferencePrecision.lean)

The arithmetic characterizes a residue after the prefix parities are available. A direct product-only evaluation can share one scan through $\lfloor N/8\rfloor$ and record the shorter endpoints as it passes them. There are at least $2^{2044}$ positions at the motivating 2,048-bit width. The theorem applies when two unequal digits have been identified; a scan that has seen fewer than two has different input information. [Direct scan cost](../PrimeFactors/JacobiEighthParity.lean)
