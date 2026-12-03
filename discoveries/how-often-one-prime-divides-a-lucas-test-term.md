# How often one prime divides a Lucas test term

Suppose $N=pq$ is chosen uniformly from all 2,048-bit products of distinct 1,024-bit primes. A Lucas test with public integer parameters $P,Q$ computes a term $U_E$ with $E=N-(D/N)$ and $D=P^2-4Q$. For **any fixed regular pair** with $|P|,|Q|\le4$, the fraction of products for which **either** prime divides $U_E$ is less than $2^{-488}$. This includes the cases where exactly one prime divides it and the cases where both do. [One-prime criterion and count](../PrimeFactors/VariableLucasLocalMenu.lean) · [Unconditional population ceiling](../PrimeFactors/VariableLucasLocalPopulation.lean)

A regular pair has $P,Q,D\ne0$ and $P^2\notin\{Q,2Q,3Q\}$. This restriction keeps every positive-index term nonzero as an integer. The coefficient bounds in the table also ensure $Q$ and $D$ are nonzero modulo both of the 1,024-bit primes. These are bounds on whole menus. A product counts if **any** permitted pair works, even if the parameters are chosen after seeing the product. [Reason for the exclusions](which-lucas-parameters-always-pass.md) · [Coefficient size and prime-field conditions](../PrimeFactors/VariableLucasHeightPopulation.lean)

| Maximum of $\lvert P\rvert,\lvert Q\rvert$ | Cutoff $T$ in the proof | Fraction with at least one local hit |
|---|---:|---:|
| $2^8$ | $2^{508}$ | $<2^{-479}$ |
| $2^{64}$ | $2^{451}$ | $<2^{-421}$ |
| $2^{128}$ | $2^{386}$ | $<2^{-357}$ |
| $2^{256}$ | $2^{258}$ | $<2^{-228}$ |
| $2^{384}$ | $2^{130}$ | $<2^{-100}$ |
| $2^{448}$ | $2^{66}$ | $<2^{-36}$ |
| $2^{480}$ | $2^{34}$ | $<1/16$ |
| $2^{482}$ | $2^{32}$ | $<1/4$ |
| $2^{483}$ | $2^{31}$ | $<1/2$ |
| $2^{484}$ | $2^{30}$ | $<91\%$ |

At height $2^{485}$, the best dyadic cutoff in this counting estimate gives an upper bound exceeding one. The table concerns uniform products and gives no positive success guarantee at larger heights or on a specified product. The regression checks the chosen cutoffs by exact integer comparisons. [Numerical bounds](../PrimeFactors/VariableLucasLocalPopulation.lean) · [Cutoff replay](../tests/test_variable_lucas_local.py)

## How the partner constrains the count

Set $g=\gcd(p-(D/p),q-(D/q))$. The local order theorem proves $p\mid U_E$ **if and only if** $p\mid U_g$, regardless of whether $q\mid U_E$. The same statement holds after exchanging the two primes. When $g=j\le T$, there are at most $(b+1)j/1023$ possible 1,024-bit prime divisors of $|U_j|$ for parameters bounded by $2^b$. The other prime is congruent to either $1$ or $-1$ modulo $j$. Writing $X=2^{1023}$, each such class contains at most $\lceil X/j\rceil$ integers in $[X,2X)$. Sorting each resulting pair covers both possibilities for which prime divides the term. [Local transfer and progression bound](../PrimeFactors/VariableLucasLocalMenu.lean) · [Term growth](../PrimeFactors/VariableLucasGrowth.lean)

The growth in the divisor bound and the decrease in the partner count cancel. Each even $j\le T$ costs at most $\lfloor 2(b+1)(X+T)/1023\rfloor$ candidate pairs per parameter choice. There are exactly $\lfloor T/2\rfloor$ positive even indices through $T$. For $g>T$, all parameter choices share one upper bound of $16X^2/T$ pairs because both signed neighbors are determined by choosing between $p-1,p+1$ and between $q-1,q+1$. The last step divides by the unconditional eligible-pair count, using $X^2<21{,}000{,}000\,\#\mathrm{eligible}$. Reversing the sign of $P$ preserves the absolute values of all terms and the discriminant, so only $2^b(2\cdot2^b+1)$ representative parameter choices need to be charged. [Shared tail](../PrimeFactors/VariableLucasMenu.lean) · [Trace-sign reduction](../PrimeFactors/VariableLucasLocalPopulation.lean) · [Prime-pair denominator](../PrimeFactors/ChebyshevPrimeSample.lean)

## Small control

All 14 full-width products of two distinct six-bit primes were checked with all 28 regular pairs having $|P|,|Q|\le3$. Of the 392 trials, eight gave divisibility at the smaller prime alone, four at the larger prime alone, six at both, and 374 at neither. Four products had at least one local hit somewhere in the menu; two passed a full test. For $41\cdot61=2501$, the choices $(-3,1)$ and $(-2,-3)$ both give $E=2500$ and $g=20$. Their respective remainders modulo 2501 are 738 and 2440, multiples of 41 alone and 61 alone. The regression computes $U_E$ from the public product and checks the reduced term $U_g$ independently against the two known small primes. [Bounded replay](../tests/test_variable_lucas_local.py)
