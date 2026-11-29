# One 35-bit reading separates the equal prime endings

When both prime factors have the same ending modulo 64, the earlier 32-bit readings leave four possibilities for that common ending. One further measurement splits them into two pairs. For example, when the product is 1 modulo 64, a zero bit leaves endings 1 or 63, and a one bit leaves 31 or 33. In each pair the two remainders are negatives of each other modulo 64. [Higher-precision theorem](../PrimeFactors/SeventhGridDiagonalBit.lean) · [Classes from the original measurements](../PrimeFactors/PrimeGridSignatureClasses.lean)

## The extra measurement

Use the sum of the two finite quadratic readings and the degree-seven polynomial $P(X)=\prod_{j=0}^{6}(X-1-16j)$. If $P(X)=\sum_{t=0}^7 c_tX^t$, the measured quantity is $\sum_{t=0}^7 c_t(F_t+G_t)$, where $F_t,G_t$ are the native readings at order $-2t$. It therefore includes order $-14$. Modulo $2^{35}$ in the rationals with odd denominator, its value is zero or $2^{34}$. The inputs may be measured to 35 bits, or the signed polynomial combination can be supplied directly at that precision. This decoder uses the extra measurement. Whether other bits of the original words also distinguish the diagonal cases on actual prime products remains open. [Native reading and bit](../PrimeFactors/SeventhGridDiagonalBit.lean) · [Arbitrary-degree formula](../PrimeFactors/PrimeProductGridDigits.lean)

The exponent comes from $16^7\cdot7!$, which contains $2^{32}$ exactly. Reflection of the ordered rows and combination of the character signs contribute two further factors of two. After division by $2^{34}$, only the parity of one floor expression survives. Across all 32 unit choices for one prime at each eligible public product remainder, the new bit splits the diagonal class and leaves each of the seven other classes intact. The resulting nine classes identify the unordered prime endings up to simultaneous negation. [Finite classification](../PrimeFactors/SeventhGridDiagonalBit.lean) · [One active term at degree seven](how-two-residue-lanes-cancel-in-a-grid-digit.md)

| $N\bmod64$ | Common ending for bit 0 | Common ending for bit 1 |
| ---: | :--- | :--- |
| 1 | ±1 | ±31 |
| 9 | ±3 | ±29 |
| 17 | ±23 | ±9 |
| 25 | ±5 | ±27 |
| 33 | ±15 | ±17 |
| 41 | ±19 | ±13 |
| 49 | ±25 | ±7 |
| 57 | ±11 | ±21 |

## Two possible prime sums modulo 4096

Once the earlier readings select the diagonal and the 35-bit measurement selects a signed pair $\{r,-r\}$ in the table, the prime sum satisfies

$$
p+q\equiv \pm(r+Nr^{-1})\pmod{4096}.
$$

If the common ending is $r$, then both $p-r$ and $q-r$ are divisible by 64. Expanding their product gives $r(p+q)\equiv N+r^2\pmod{4096}$. Every listed $r$ is odd and thus invertible in this modulus. The other common ending gives the negative expression. [Diagonal lift](../PrimeFactors/SeventhGridDiagonalBit.lean)

Two small products exercise both outcomes at the same public residue. For $24{,}257=127\cdot191$, both endings are 63. The degree-seven reading is zero modulo $2^{35}$. The two sum candidates modulo 4096 are 3,778 and 318, and the actual sum is 318. For $6{,}913=31\cdot223$, both endings are 31. The reading is 17,179,869,184 modulo $2^{35}$. The candidates are 254 and 3,842, and the actual sum is 254. The values here were independently evaluated using the exact Bernoulli sums on periods $4N$ and $8N$. [Exact-rational evaluator](../experiments/even_moment_pair_bounds.py)

There is a further public test. On this diagonal, $N-r^2$ is divisible by 64. If $N\equiv r^2+64\pmod{128}$, the two sum candidates are valid **modulo 8192**. Write the factors as $p=a+64u$ and $q=a+64v$ for the applicable sign $a=\pm r$. The condition says that $u+v$ is odd, so $uv$ is even and $8192\mid(p-a)(q-a)$. The two signs give the same test because $a^2=r^2$. The existing fixed-divisor theorem gives 8192 as the largest dyadic modulus from that factor clue in this case, and 4096 when $N\equiv r^2\pmod{128}$. Both examples above meet the extra condition. Their candidates modulo 8192 are respectively $318,7874$ and $254,7938$. The product $48{,}641=127\cdot383$ has the same two endings 63 as the first example but is 1 modulo 128, giving the 4096 case. [Greatest modulus for a factor clue](../PrimeFactors/FactorClueSumPrecision.lean) · [Criterion in terms of the factor gap](../PrimeFactors/FactorClueSumGap.lean)

The sum lift requires both measured conditions. The eight-row table uses the public product residue, but that residue alone cannot select the column. Acquiring the extra bit from a large input remains the expensive part. [Cost of the direct Jacobi scan](reading-even-moments-with-one-ordered-jacobi-scan.md)
