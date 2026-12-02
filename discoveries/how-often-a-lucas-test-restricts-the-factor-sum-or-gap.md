# How often a Lucas test restricts the factor sum or gap

**Fewer than one in $2^{487}$** eligible 2,048-bit products passes the fixed Lucas test below. When a product does pass, a second public calculation can restrict the sum of its prime factors or the distance between them. The Jacobi symbol of the product tells us which quantity the two tests constrain. The frequency bound covers all products of two distinct 1,024-bit primes whose product also has 2,048 bits, with each product counted once. [Finite population bound](../PrimeFactors/TraceThreeLucasPopulation.lean) · [Sum and gap theorem](../PrimeFactors/TraceThreeLucasReadout.lean) · [Prime sample](../PrimeFactors/MixedPrefixSample.lean)

## What is measured

Use the Lucas sequence $U_0=0$, $U_1=1$, $U_{j+2}=3U_{j+1}-U_j$. Its discriminant is $5$. From the public input $N$, compute the Jacobi symbol $s=(5/N)$ and the index $E=N-s$. The ordinary scalar test asks whether $U_E=0\pmod N$. One way to calculate its residue is to raise the matrix $A=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)$ modulo $N$ and read the upper-right entry. Requiring the entire power to be the identity gives a stricter test. For $329=7\cdot47$, the exponent is 328 and $A^{328}=281I\pmod{329}$. Both tests pass on the selected 14-bit product $11{,}663=107\cdot109$. [Matrix identity and checked examples](../PrimeFactors/TraceThreeLucasMatrix.lean)

The parameters here are fixed at $(P,Q)=(3,1)$ for either Jacobi sign. Baillie, Fiori and Wagstaff describe Lucas tests that choose their parameters for each input, including a choice that forces the Jacobi symbol to be negative. Gordon and Pomerance give asymptotic upper bounds on Lucas pseudoprimes with fixed parameters. Our finite count uses the two specified factor widths and an explicit denominator for that population. [Baillie, Fiori and Wagstaff, §§2–3](https://arxiv.org/abs/2006.14425) · [Gordon and Pomerance, Theorem 4](https://math.dartmouth.edu/~carlp/PDF/paper82.pdf)

An independent check used Fibonacci doubling on all 1,718 eligible twenty-bit products of distinct ten-bit primes. Five passed the ordinary scalar test and four also gave the identity matrix. The recurrence gives $U_j=F_{2j}$, which allows the two implementations to be compared. [Reproducible census](../tests/test_trace_three_lucas.py)

## What a successful pair of tests gives

Suppose $N=pq$ with distinct primes $p,q>5$. Let $r$ be a prime and suppose $H=r^k$ divides $E$. If $N$ divides $U_E$ and fails to divide $U_{E/r}$, the public result is one of two residue classes modulo $H^2$. [Checked implication](../PrimeFactors/TraceThreeLucasReadout.lean)

| Public symbol | Quantity restricted | Allowed residues modulo $H^2$ |
| --- | --- | --- |
| $(5/N)=+1$ | Factor sum $p+q$ | $N+1$ or $-(N+1)$ |
| $(5/N)=-1$ | Factor gap $q-p$ | $N-1$ or $-(N-1)$ |

For example, $377=13\cdot29$ has negative symbol and $E=378$. The term at 378 vanishes modulo 377. At $378/7=54$ its residue is 374, which has gcd one with 377. The observed gap classes are $33$ and $16$ modulo $49$. The actual gap is 16. For $1{,}819=17\cdot107$, the symbol is positive, $E=1{,}818$ is divisible by $3^2$, and the term at $E/3=606$ has residue 1,675 with gcd one. The two possible sum residues are $38$ and $43$ modulo $81$. The actual sum is $124\equiv43$. The examples were selected for successful tests with unit residues at the failed indices. [Checked public powers, gcds and prime factors](../PrimeFactors/TraceThreeLucasReadout.lean)

Evaluating the two powers separately by ordinary left-to-right binary powering takes 13 matrix squarings and 8 additional matrix multiplications at 377, or 19 and 10 at 1,819. These counts use the leading bit to initialize each power. The public Jacobi symbol, verification of $r^k\mid E$, the division by $r$, and an optional gcd check cost additional work. The modular powers use neither prime factor. The theorem supplies up to two classes and leaves their orientation unresolved. [Measured entries](../PrimeFactors/TraceThreeLucasReadout.lean) · [Binary Lucas evaluation methods](https://arxiv.org/abs/2006.14425)

## Why the first test is so rarely available

Write $s_p=(5/p)$, $s_q=(5/q)$ and $g=\gcd(p-s_p,q-s_q)$. A local Lucas term vanishes precisely when its index is divisible by the order of the ratio of the two eigenvalues. In a field containing $\sqrt5$, raising an eigenvalue to its $p$th power fixes it when $s_p=1$ and exchanges it with its conjugate when $s_p=-1$. The order therefore divides $p-s_p$. The factorization $s=s_p s_q$ gives the exact equivalence $N\mid U_E$ if and only if $N\mid U_g$. The shorter index depends on the unknown factors. [Local order and exact equivalence](../PrimeFactors/TraceThreeLucasRank.lean)

A failed test at $E/r$ forces $H$ to divide the least common multiple of the two local orders, hence to divide $g$. Expanding $(p-s_p)(q-s_q)$ then gives $s_q p+s_p q\equiv N+s\pmod{H^2}$. The table follows by considering the two possible local orientations at each public sign. [Prime-power witness and signed congruence](../PrimeFactors/TraceThreeLucasReadout.lean)

For the count put $X=2^{1023}$ and $T=2^{517}$. When $1\le g\le T$, both primes divide the same positive integer $U_g<4^g$. Their size implies that $U_g$ has at most $\lfloor2g/1023\rfloor$ distinct prime divisors at least $X$. Summing an upper bound on the possible pairs gives at most $T\lfloor 2T/1023\rfloor^2$ products. When $g>T$, each pair of integers $p-s_p,q-s_q$ has at most four possible original pairs. The finite tail estimate bounds this part by $4(2X)^2/T$. Dividing the combined count by the established lower bound on the number of eligible products yields $2^{-487}$. This calculation uses no statistical independence, unproved prime-distribution premise, or enumeration of large Lucas terms. [Finite bounds](../PrimeFactors/TraceThreeLucasPopulation.lean) · [Denominator](../PrimeFactors/ChebyshevPrimeSample.lean)
