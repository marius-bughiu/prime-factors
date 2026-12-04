# How far do the first Pascal digits rule out a factor?

For a product $N=pq$ of two 1,024-bit primes, take any two columns $0\le u\le v\le465$ in Pascal row $N-1$. Form their signed difference $A=(-1)^v\binom{N-1}{v}-(-1)^u\binom{N-1}{u}$. Each of its first three base-$N$ digits is either zero or coprime to $N$. Lean checks the following limits for the same observation at higher precision. A digit at position $i$ means $\lfloor A/N^i\rfloor\bmod N$, so position zero is included. [Exclusion theorem and checked inequalities](../PrimeFactors/PascalTruncatedDigits.lean)

| Number of digits | Highest position $r$ | All column pairs through |
|---:|---:|---:|
| 3 | 2 | 465 |
| 4 | 3 | 385 |
| 5 | 4 | 338 |
| 9 | 8 | 262 |
| 17 | 16 | 216 |

These are sufficient bounds for a fixed number of digits. The separate all-precision result applies through column 169 and the sharper one-harmonic estimate rules out a split from the second digit through 708. The first failing height beyond a bound leaves the outcome open. [All-digit result](which-factors-can-appear-in-higher-pascal-digits.md) · [Single harmonic digit](what-a-second-pascal-digit-reveals.md)

## Why the number of digits matters

The low coefficients of $\prod_{j=1}^v(1-X/j)-\prod_{j=1}^u(1-X/j)$ involve reciprocal products of distinct denominators. A coefficient of order $i$ uses exactly $i$ of them. To compute the first $r+1$ digits, choose any positive $D$ divisible by each product of at most $r$ distinct integers from 1 through $v$. Let $f_i$ be $D$ times the signed coefficient of order $i$. When $v<p\le q$, cancelling the full factorial modulo $N^{r+1}$ gives

$$DA\equiv\sum_{i=0}^r f_i N^i\pmod {N^{r+1}}.$$

The modular relation accounts for the higher coefficients even if their denominators do not divide $D$. Every low label satisfies $|f_i|\le(v+1)D$. This follows from the full positive prefix whose coefficient sum at $X=1$ is $v+1$. The canonical digit $d_i$ obeys $Dd_i=f_i-h_i+Nh_{i+1}$ with $0\le h_i\le D$ from the initial carry $h_0=0$ whenever the displayed height is smaller than $p$. If $(v+2)D<p$, divisibility by either prime forces $f_i-h_i=0$. Since $D$ is a unit modulo $N$, this gives $d_i=0$. The proof can also accept a tighter bound on the actual low labels. [Low-coefficient divisibility, truncated congruence and carry proofs](../PrimeFactors/PascalTruncatedDigits.lean)

The least admissible denominator for columns through $K$ is $D_r(K)=\prod_{j=1}^r L(\lfloor K/j\rfloor)$, where $L(t)=\operatorname{lcm}(1,\ldots,t)$. Taking $D_r(K)$ handles every $v\le K$. The table uses the inequality $(K+2)D_r(K)<2^{1023}$; its five entries are verified by the Lean kernel. For three digits, the simpler choice $L(K)^2$ gives the same height guarantee only through 352. [Exact denominator theorem](the-exact-denominator-for-distinct-pascal-terms.md) · [Numerical boundaries](../tests/test_pascal_truncated_digits.py)

## An eighth digit that does split

At $112{,}566{,}049{,}069=333{,}803\cdot337{,}223$, consider all column pairs through 9. At depth $r=2$, the common denominator is $30{,}240$ and $(9+2)D=332{,}640$ is below the smaller prime. Every one of the first three digits for all 45 nonempty intervals passes the predicted zero-or-unit test. For columns 8 and 9 those digits are 0, 87,551,371,498 and 86,255,968,552. The eighth digit is 16,356,013,197 and its gcd with the product gives 333,803. This product was selected to exhibit a split beyond the guaranteed precision. [Exact binomial controls](../tests/test_pascal_truncated_digits.py)

On this finite input the eighth digit uses residues modulo $N^8$. Direct evaluation of column 9 takes nine binomial updates and the independent Fermat baseline finds the factors in five steps. The exclusion at 2,048 bits proves that testing these low digits cannot give a proper factor in the stated windows. It supplies no successful column or evaluation shortcut for other inputs. [Proof and scope](../PrimeFactors/PascalTruncatedDigits.lean)
