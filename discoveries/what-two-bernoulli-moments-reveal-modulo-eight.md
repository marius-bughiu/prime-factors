# What two Bernoulli moments reveal modulo eight

Let $N>1$ be a nonsquare integer with $N\equiv1\bmod8$. Form the two complete rational moments $V_4$ and $V_8$ from the ninth Bernoulli polynomial, using the Jacobi character $(a/N)$ twisted by the quadratic characters of discriminants $-4$ and $-8$. Write $E=\sum_{1\le a\le\lfloor N/8\rfloor}(a/N)$. Then

$$
V_4+V_8\equiv 4E\pmod 8.
$$

For rationals, this means that the difference equals eight times a rational with odd denominator. An even $E$ gives residue zero, and an odd $E$ gives residue four. For a product of distinct odd primes in this residue class, the zero case occurs exactly when $2$ has a square root modulo $N$. Lean proves this finite result directly, including for products where the factors are unknown. [Finite congruence and square criterion](../PrimeFactors/NegativeEightSquareReading.lean) · [First-eighth parity proof](../PrimeFactors/JacobiEighthParity.lean)

The two normalized first moments used in the proof are integers. For each $b=4,8$, group the $bN$ terms by their position modulo $N$. Across the $b$ lifts, the character modulo $b$ sums to zero, so the weighted sum is divisible by $N$. Group instead by position modulo $b$. The $N$ lifts permute every residue modulo $N$, and the nonsquare Jacobi character sums to zero there. This gives divisibility by $b$. Since $b$ and $N$ are coprime, division by $bN$ is exact. The individual Bernoulli congruences reduce the problem to those two first moments, whose sum equals $4E$. [Integer period witnesses](../PrimeFactors/NegativeEightSquareReading.lean) · [Individual moment congruences](../PrimeFactors/NegativeEightClassResidue.lean) · [Complete-period identity](../PrimeFactors/EighthClassNumberTransform.lean)

| $N$ | $E$ | $V_4\bmod8$ | $V_8\bmod8$ | Sum modulo 8 | Square root of 2? |
|---:|---:|---:|---:|---:|---|
| $161=7\cdot23$ | 6 | 0 | 0 | 0 | Yes, $18^2\equiv2$ |
| $209=11\cdot19$ | 7 | 4 | 0 | 4 | No |

The table uses exact finite sums. For squarefree $N$ in this residue class, the analytic interpretation uses the generalized Bernoulli formula $L(-8,\chi_{-bN})=-B_{9,\chi_{-bN}}/9=V_b$. The large real magnitudes in these examples and the residues modulo eight measure different properties. Direct evaluations of the two moments use $4N$ and $8N$ terms. The quarter-period formula reduces the number of terms and still grows linearly with the product. [Integer quarter-period formula](quarter-periods-at-minus-eight.md) [Exact values and reproducible arithmetic](what-reflection-preserves-at-minus-eight.md) · [Szmidt, Urbanowicz and Zagier, equations (1)–(2)](https://people.mpim-bonn.mpg.de/zagier/files/acta/71-3/fulltext.pdf)
