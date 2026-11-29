# Two prefix parities give the prime sum up to sign modulo 128

Let $N=pq$ for distinct primes, with $N\equiv1\pmod8$. Suppose we know whether each of two sums is odd or even. The first adds the Jacobi symbols $(k/N)$ for $1\le k\le\lfloor N/8\rfloor$. The second stops at $\lfloor N/16\rfloor$. These two bits and the last seven bits of $N$ determine one of $p+q$ and $-(p+q)$ modulo 128. The answer we report is the one congruent to 2 modulo 8. An eighth-prefix parity was already known to decide whether 2 is a square modulo $N$. The sixteenth-prefix parity distinguishes a further case for the prime sum. [Two-prefix theorem](../PrimeFactors/DyadicPrefixSignedSum.lean) · [Eighth-prefix square criterion](../PrimeFactors/JacobiEighthParity.lean)

## What the two bits measure

Number the binary digits starting at zero. Write $J_j$ for the sum through $\lfloor N/2^j\rfloor$. The signs $+1$ and $-1$ both count as one modulo two. The zero terms are exactly the multiples of $p$ or $q$. Below $N$ these two sets do not overlap. For every $j\ge1$ this gives

$$
J_j\bmod2=\operatorname{bit}_j(N)\mathbin{\mathrm{XOR}}\operatorname{bit}_j(p)
              \mathbin{\mathrm{XOR}}\operatorname{bit}_j(q).
$$

Thus a prefix parity matching the public digit means the corresponding prime digits agree. Because each odd residue modulo eight is its own inverse, $p$ and $q$ share a residue $r$ modulo eight. Write $p=8a+r$, $q=8b+r$, and $H=(p+q)/2$. Then $H^2=N+16(a-b)^2$. The first two binary digits of $a,b$ determine the required correction to $N$. [Digit identity and midpoint congruence](../PrimeFactors/DyadicPrefixSignedSum.lean)

| Comparison with the corresponding digit of $N$ | Difference $a-b$ | Correction $C=16(a-b)^2\bmod128$ |
|---|---|---:|
| Eighth-prefix parity differs | Odd | 16 |
| Eighth-prefix parity matches, sixteenth-prefix parity differs | Twice an odd integer | 64 |
| Both match | Divisible by four | 0 |

Take $t=\lfloor((N\bmod128)+C)/8\rfloor$. The oriented answer is

$$2+8t-16t^2\pmod{128}.$$

Indeed $N+C\equiv1+8t\pmod{128}$, and $u=1+4t-8t^2$ satisfies $u^2\equiv1+8t\pmod{128}$. The difference is $64t^3(t-1)$, divisible by 128. Two odd square roots both congruent to one modulo four have a sum congruent to two modulo four. If their squares agree modulo 128, their difference is divisible by 64. Doubling $u$ therefore gives exactly the desired signed sum modulo 128. [Polynomial and finite decoder](../PrimeFactors/DyadicPrefixSignedSum.lean)

## Why both parities matter

These three products all equal 57 modulo 128. The integer readings in the table come from summing the Jacobi symbols directly. They can be reproduced by listing the nonzero squares modulo each small prime, assigning values $+1,-1,0$ to squares, nonsquares and zero respectively, and multiplying the two prime-symbol values at each integer $k$. Lean independently checks both prefix parities using the quotient identity. A product-only Jacobi scan also checks all 61 eligible pairs of distinct primes at most 97. Eight need correction 0, 36 need 16, and 17 need 64. [Lean prime controls](../PrimeFactors/DyadicPrefixSignedSum.lean) · [Direct signed sums and bounded census](../tests/test_dyadic_prefix_signed_sum.py)

| $N$ | Factors | $J_3$ | $J_4$ | $C$ | Oriented sum modulo 128 |
|---:|---|---:|---:|---:|---:|
| 57 | $3\cdot19$ | 3 | 2 | 64 | 106 |
| 185 | $5\cdot37$ | 7 | 3 | 0 | 42 |
| 697 | $17\cdot41$ | 14 | 10 | 16 | 58 |

The eighth-prefix parity agrees for 57 and 185. The sixteenth-prefix parity agrees for 57 and 697. Since all three answers differ, any single yes-or-no reading together with this product remainder can label at most two of them. When the eighth-prefix parity differs from the product digit, the first row of the correction table already gives the answer.

## Cost of obtaining the readings

After the parities are supplied, the formula uses arithmetic on a fixed number of low bits. A direct measurement can collect both parities in one scan through $\lfloor N/8\rfloor$, recording the partial answer at $\lfloor N/16\rfloor$. Computing only parity permits a coprimality test at each position. For a 2,048-bit product the scan has at least $2^{2044}$ positions, and the first nonunit occurs at the smaller prime. This result establishes the information in two readings. Their direct computation is impractical at the motivating size. [Full-width term count](../PrimeFactors/JacobiEighthParity.lean)
