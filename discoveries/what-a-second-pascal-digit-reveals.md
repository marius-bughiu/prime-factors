# What a second Pascal digit reveals

Two entries in Pascal row 34 give the same remainder modulo 35. Columns 1 and 3 contain 34 and 5,984, both coprime to 35. Reverse their signs, subtract, and divide by 35. The result is 170, whose gcd with 35 is **5**. Knowing the two signed entries modulo $35^2$ suffices for this calculation. [Exact tests](../tests/test_pascal_harmonic_lifts.py)

For $N=pq$ with primes $p\le q$, let $S_k=(-1)^k\binom{N-1}{k}$. Before column $p$, every denominator in $S_k=\prod_{j=1}^k(1-N/j)$ is invertible modulo $N^2$. Expanding the product leaves $1-N\sum_{j=1}^k1/j$ modulo $N^2$. Thus for $0\le a<b<p$, the difference $S_a-S_b$ is divisible by $N$ and

$$
\frac{S_a-S_b}{N}\equiv\sum_{j=a+1}^{b}\frac1j\pmod N.
$$

Write the sum in lowest terms as $A/B$. Since $B$ is coprime to $N$, the comparison gives exactly $\gcd(A,N)$. The column indices alone determine $A$, so one can compute it once and test it directly against each product. The example above tests the numerator of $1/2+1/3=5/6$. The Lean proof also covers intervals after column $p$ when all denominators *inside* the interval are units. In that case the right side acquires a multiplier of $S_a\bmod N$. [First-lift proof](../PrimeFactors/PascalHarmonicLifts.lean)

The same fixed columns can succeed or fail. For columns 1 and 7 the interval sum is $223/140$. The products below were selected to show both outcomes. Each individual signed entry and each of its individual second digits is coprime to the corresponding product. [Bounded controls](../tests/test_pascal_harmonic_lifts.py)

| Product | Difference divided by $N$, modulo $N$ | Gcd |
|---|---:|---:|
| $47{,}053=211\cdot223$ | 23,192 | 223 |
| $47{,}897=211\cdot227$ | 20,871 | 1 |

**For two 1,024-bit primes, every comparison through column 708 gives gcd 1.** With $L=\operatorname{lcm}(1,\dots,708)$, multiplying any nonempty interval sum by $L$ gives a positive integer no larger than $L\sum_{j=1}^{708}1/j$. That upper bound has 1,021 bits. At column 709 even the reduced numerator of the interval from 339 through 709 has 1,027 bits, so its size alone leaves the question open. [Exact cutoff checks](../tests/test_pascal_harmonic_lifts.py)

Across **all** column pairs through $K=2^{30}$, fewer than $2^{86}$ distinct 1,024-bit primes can divide an interval numerator. The proof uses the common denominator $K!$, coprime to every prime of that size. Each positive scaled numerator is at most $K\cdot K!$, limiting how many distinct large primes divide it. Counting their union covers even a choice of columns made after seeing $N$. Turning this count into a probability for a supplied product would require a distribution on its factors. [Population bound](../PrimeFactors/HarmonicIntervalPopulation.lean)
