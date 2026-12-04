# What the RH estimate predicts about Pascal digit heights

For two 1,024-bit prime factors, the existing three-digit exclusion uses the inequality $(v+2)D_2(v)<p$, where $p$ is the smaller prime and $v$ is the largest Pascal column examined. The analytic estimate from the November RH release puts the last qualifying $v$ between **436 and 505**. Direct integer arithmetic gives **465** for every 1,024-bit $p$. Comparing only the denominator $D_2(v)$ to $p$ would give 466 and would omit the height needed for the digit proof. [Local Lean proof](../PrimeFactors/PascalDenominatorChebyshev.lean) · [Canonical digit theorem](how-far-the-first-pascal-digits-can-reach.md)

Write $L(t)=\operatorname{lcm}(1,\ldots,t)$ with $L(0)=1$. Each prime $\ell$ adds $\log \ell$ to $\log L(t)$ once for each positive power $\ell^e\le t$. This prime-power sum is Chebyshev’s function $\psi(t)$. The exact denominator for products of up to $r$ distinct integers therefore satisfies

$$\log D_r(v)=\sum_{j=1}^r\log L(\lfloor v/j\rfloor)=\sum_{j=1}^r\psi(v/j).$$

The identity holds even when $v/j$ is fractional, since prime powers occur only at integers. The local proof identifies the product-of-prime-powers and recursive definitions of $L$, then reuses the established von Mangoldt sum. [Exact denominator](the-exact-denominator-for-distinct-pascal-terms.md) · [Chebyshev function and LCM identity](../PrimeFactors/SchoenfeldLcmWindow.lean)

Let $H_r=\sum_{j=1}^r1/j$ and $E(x)=\sqrt{x}\log^2 x/(8\pi)$. For $r\ge1$ and $v/r\ge73.2$, adding Schoenfeld’s errors at the actual real arguments gives

$$\left|\log D_r(v)-vH_r\right|<\sum_{j=1}^r E(v/j).$$

For the canonical height $(v+2)D_r(v)$, add $\log(v+2)$ to the center and keep the same error. At fixed $r$ the total error grows as $O_r(\sqrt{v}\log^2 v)$. For a $b$-bit ceiling, both last indices are consequently asymptotic to $b\log 2/H_r$ as $b$ grows. At $b=1024,r=2$ this predicts about 473 before the finite error and the digit-height correction. [Envelope and cutoff proof](../PrimeFactors/PascalDenominatorChebyshev.lean)

The analytic input is Schoenfeld’s Theorem 10. Sutherland reports that the RH-equivalence proof at commit `0e52d7b1` and the resulting strict bound from the compact RH release at `72fead10` passed Lean 4.35’s paranoid comparator. This project’s Lean 4.19 proof takes that published bound as an explicit hypothesis. Its logarithmic identity, integer controls and exact cutoffs are unconditional. [Schoenfeld’s original paper, Theorem 10](https://doi.org/10.1090/S0025-5718-1976-0457374-X) · [Sutherland’s verification and logs](https://math.mit.edu/~drew/shortgrh/) · [Equivalence repository](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/tree/0e52d7b1) · [Compact release](https://github.com/lsernau/grh-lean/tree/72fead10/grh-compact)

Each entry below gives the **last** column passing the named strict inequality for every ceiling $T$ of the stated width. For the canonical digit application, $T$ must be a lower bound for the smaller factor or that factor itself. A 2,048-bit product of two 1,024-bit primes uses the 1,024-bit rows. The 2,048-bit rows describe a separate public size calculation.

| Bits of $T$ | Rank $r$ | Analytic range for $D_r(v)<T$ | Exact | Analytic range for $(v+2)D_r(v)<T$ | Exact |
|---:|---:|---:|---:|---:|---:|
| 1,024 | 2 | 440–509 | 466 | 436–505 | 465 |
| 1,024 | 3 | 359–418 | 388 | 356–415 | 385 |
| 2,048 | 2 | 888–1,009 | 946 | 884–1,004 | 940 |
| 2,048 | 3 | 724–830 | 772 | 720–826 | 770 |

The numerical checks use outward rational bounds for each square root and logarithm, then reconstruct the exact LCM independently on both sides of each cutoff. Lean also verifies the rank-two exact endpoints at both widths and the 436–505 analytic bracket. At 1,024 bits, $D_2(v)$ jumps from 1,016 to 1,025 bits after column 466. The canonical height jumps from 1,017 to 1,025 bits after column 465. [Rational certificates and exact integer checks](../tests/test_pascal_denominator_chebyshev.py)

For the selected small control $40{,}002{,}400{,}027=200{,}003\cdot200{,}009$, $D_2(10)=151{,}200$ fits under 200,003. Its canonical height already fails at column 9, where $11D_2(9)=332{,}640$. Column 8 passes with $10D_2(8)=100{,}800$. The prime factors in this example are known independently, and Fermat’s method recovers them in one square test. The envelope estimates the public denominator and the range of a sufficient exclusion. Crossing it gives no prediction that a factor will appear in the next column. [Checked factorization and heights](../PrimeFactors/PascalDenominatorChebyshev.lean)
