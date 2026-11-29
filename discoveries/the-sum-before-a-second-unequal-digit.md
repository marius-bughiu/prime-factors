# The prime sum before a second unequal digit appears

Suppose $N=pq\equiv1\pmod8$ for distinct primes. Observe the parities of the Jacobi sums through $\lfloor N/2^j\rfloor$ for $3\le j<h$. Comparing each parity with digit $j$ of $N$ tells whether the prime digits differ there. The three lowest prime digits already agree. Even if the window ends before a second difference appears, the observations determine the prime sum up to sign at the following precision. Choose the sign giving 2 modulo 8. [Observation and precision theorems](../PrimeFactors/IncompleteDyadicPrecision.lean)

| Observations below position $h$, for $h\ge3$ | Known signed-sum modulus | Square congruence for the oriented sum $s$ |
|---|---|---|
| No unequal digits | $2^{2h-2}$ | $s^2\equiv4N\pmod{2^{2h}}$ |
| Exactly one unequal digit, at $a$ | $2^w$, with $w=\max(2a+1,a+h-1)$ | $s^2\equiv4N+2^{2a}\pmod{2^{w+2}}$ |

Only the public product residue at the indicated signed-sum modulus is needed. When the first two differences occur at $a<b<h$, the corresponding exponent is $a+b$. Together, the three cases cover every observed word. [Two-difference case](precision-from-the-first-two-unequal-prime-digits.md)

## Why the last observed digit gets an extra bit

If the prime digits agree throughout the window, $2^h$ divides $p-q$, so $2^{2h}$ divides its square. Now suppose the only difference is at $a$. Then $p-q=\pm2^a+2^h t$ for some integer $t$. Squaring fixes the gap square modulo $2^{a+h+1}$. There is also a second source of precision. The quotient $(p-q)/2^a$ is odd, and every odd square is 1 modulo 8. Thus the gap square equals $2^{2a}$ modulo $2^{2a+3}$. The larger of the two exponents gives $w+2$. [Two gap-square bounds](../PrimeFactors/IncompleteDyadicPrecision.lean)

Since $(p+q)^2=4N+(p-q)^2$, the signed sum solves the indicated square congruence. Two candidates both congruent to 2 modulo eight have a sum divisible by four with odd quotient. If their squares agree modulo $2^{w+2}$, their difference is therefore divisible by $2^w$. Starting at 2 modulo eight, each further bit requires one square comparison once the readings are supplied. [Signed-root lifting](../PrimeFactors/DyadicDifferencePrecision.lean)

## A window that gains three bits at once

For $1385=5\cdot277$, the first differences occur at digits 4 and 8. The exact signed prefixes at digits 3 through 7 are $21,13,7,3,2$, with public digits $1,0,1,1,0$. Only the second comparison differs. At $h=4$ the readings guarantee six bits of the oriented sum, giving 26 modulo 64. At $h=5$, the new unequal digit raises the guarantee to nine bits, giving 282 modulo 512. At $h=6$, the ninth bit is still the last one guaranteed by this formula. At $h=7$ and $h=8$ the exponents are ten and eleven. The actual prime sum is 282. [Finite-window formulas](../PrimeFactors/IncompleteDyadicPrecision.lean)

For $h>3$ a direct evaluator can collect the whole window in one scan through $\lfloor N/8\rfloor$. This is at least $2^{2044}$ positions for a 2,048-bit product. A bounded observation of a single unequal digit leaves every higher, unobserved digit open. [Direct acquisition cost](../PrimeFactors/JacobiEighthParity.lean)
