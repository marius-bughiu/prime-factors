# Which class-number bits survive at minus two?

Take $N=pq\equiv1\pmod8$ for distinct odd primes. For each of the quadratic discriminants $-4N$ and $-8N$, the value of the ordinary Dirichlet $L$-function at $-2$ agrees with the field's class number **modulo 16**. The **sum** of the two values agrees with the sum of the class numbers **modulo 64**. All three moduli are sharp, already at $N=33$. In particular, the sum of the two values is divisible by eight exactly when 2 has a square root modulo $N$. Computing that sum cheaply for a general 2,048-bit input remains open. [Lean proof](../PrimeFactors/NegativeTwoClassResidues.lean) · [First-eighth square criterion](what-the-first-eighth-of-a-character-sum-reads.md)

| $N$ | $L(-2,\chi_{-4N})$ | $h(-4N)$ | $L(-2,\chi_{-8N})$ | $h(-8N)$ | Sum of $L$-values modulo eight |
| --- | ---: | ---: | ---: | ---: | ---: |
| $33=3\cdot11$ | −3,212 | 4 | −18,472 | 8 | 4 |
| $161=7\cdot23$ | −177,744 | 16 | −918,488 | 8 | 0 |

For 33 the two gaps are $-3216$ and $-18480$. Each is 16 modulo 32. Their sum $-21696$ is 64 modulo 128. Lean checks the finite character sums giving all four entries for 33. The second row is a separate finite example computed with the same quarter sums. The field interpretation uses the classical generalized Bernoulli and finite class-number formulas. [Worked control](../PrimeFactors/NegativeTwoClassResidues.lean) · [Bernoulli formula, equations (1)–(2)](https://people.mpim-bonn.mpg.de/zagier/files/acta/71-3/fulltext.pdf) · [Finite class-number formula, equation (1.2)](https://arxiv.org/abs/2307.16775)

## One quarter of a character period

For conductor $d=4t$, write $\chi$ for its signed quadratic character and $J(a)=(a/N)$ for the Jacobi symbol. The character changes sign after a half-period. Reflecting the other half and using its zero at $t$ gives two integer sums over $0\le a<t$,

$$
L(-2,\chi)=\sum_{a<t}\chi(a)(a^2-2ta),\qquad
h(-d)=\sum_{a<t}\chi(a).
$$

The first formula follows by shifting the cubic Bernoulli polynomial through the half-period. The second follows by shifting its linear counterpart. The complete finite identities hold for every $N>1$ equal to one modulo eight. To interpret the sums as values and class numbers of the indicated fields, we use squarefree $N$ so these are fundamental discriminants. [Quarter-period identities](../PrimeFactors/NegativeTwoClassResidues.lean)

The two conductor lengths are $4N$ and $8N$. Their quarter sums visit $N$ and $2N$ indices respectively, including even positions, whose coefficients are zero. At 2,048 bits this literal method has cost proportional to $N$. The divisibility test applies to readings once obtained. It gives no general runtime bound for computing their low bits by another method. [Definitions and finite square test](../PrimeFactors/NegativeTwoClassResidues.lean)

## Why the sum retains more bits

Let $s$ range over odd residues with $0<s<N$, and put $n=N$. Matching $s$ with $N-s$ reflects the conductor-eight quarter onto the same range. The two gaps are then sums of $J(s)A(n,s)$ and $J(s)B(n,s)$, where $c_4=\chi_{-4}$ and $c_8=\chi_{-8}$,

$$
\begin{aligned}
A(n,s)&=c_4(s)(s^2-2ns-1),\\
B(n,s)&=c_8(s)(s^2-4ns-1)+c_8(2n-s)(s^2-4n^2-1).
\end{aligned}
$$

For each $n\equiv1\pmod8$, both $A$ and $B$ are constant in odd $s$ modulo 16. Their sum is constant modulo 64. Lean checks these identities on eight residues for $n$ and 32 for $s$ modulo 64. The sum of $J(s)$ over the odd representatives below $N$ is zero for each nonsquare $N$ in this class. Indeed, $J(N-s)=J(s)$ pairs the odd and even representatives, and the complete sum vanishes. Multiplication by each constant and summation therefore gives the asserted divisibility. This argument is finite and also covers nonsquare $N$ with repeated prime factors if the comparisons are stated in terms of the finite first moments. [Row identities and congruences](../PrimeFactors/NegativeTwoClassResidues.lean)
