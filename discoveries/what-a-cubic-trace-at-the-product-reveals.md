# What a cubic trace at the product reveals

Two integer recurrences can distinguish the two primes of a selected product. On 11,663, the choice $(r,s)=(-4,3)$ gives residues 2,243 and 10,903. Subtract the initial traces $-4$ and $3$ respectively. The resulting gcds with 11,663 are **107 and 109**. Computing the residues uses the product and the coefficients. The example was selected for its opposite hits, and its twin factors are already visible from $11{,}663+1=108^2$. [Checked residues and gcds](../PrimeFactors/CubicPartnerExamples.lean) · [Independent replay](../tests/test_cubic_partner_readings.py)

Use the polynomial $X^3-rX^2+sX-1$. Its forward power sums start at $U_0=3$, $U_1=r$, $U_2=r^2-2s$ and satisfy $U_{j+3}=rU_{j+2}-sU_{j+1}+U_j$. Swapping $r$ and $s$ gives the corresponding sum of inverse powers. For $N=pq$, the forward reading $U_N$ modulo $p$ equals $U_q$ modulo $p$. This identity holds for any integer matrix trace and even for the full reduced characteristic polynomial. It holds at arbitrary multiples $Nk$ and $qk$. For the cubic, matching both central coefficients at $p$ means exactly that the $q$-th power permutes the three roots, with multiplicities. [General matrix proof](../PrimeFactors/MatrixPartnerTrace.lean) · [Recurrence](../PrimeFactors/CubicPartnerReadings.lean) · [Two-reading equivalence](../PrimeFactors/CubicPartnerExamples.lean)

| Product and parameters | Forward residue | Reciprocal residue | Gcd after subtracting the forward trace | Gcd after subtracting the reciprocal trace |
|---|---:|---:|---:|---:|
| $2{,}183$, $(0,-1)$ | 259 | 1,606 | 37 | 1 |
| $551$, $(0,-1)$ | 383 | 531 | 1 | 19 |
| $11{,}663$, $(-4,3)$ | 2,243 | 10,903 | 107 | 109 |
| $36{,}019$, $(-2,-1)$ | 32,216 | 24,977 | 181 | 181 |

Each residue can be computed by squaring a three-by-three matrix modulo $N$, with $O(\log N)$ matrix multiplications. Finding a coefficient choice that distinguishes the primes is a separate problem. At a local prime one trace can match while the other fails. The paired success criterion describes exactly what follows when both succeed. Grantham studies a fuller six-entry Perrin signature and proves the infinitude of Perrin pseudoprimes using zero-density estimates for Hecke L-functions. These finite trace identities place no condition on zeros. [Order consequences](what-two-perrin-traces-determine-about-three-roots.md) · [Grantham, §§1–2](https://arxiv.org/pdf/1903.06825#page=2)
