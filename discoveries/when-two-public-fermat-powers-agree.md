# What two equal modular powers reveal about the prime sum

For the selected product **636,679**, none of the integer bases from 2 through 8 passes the usual Fermat test. Yet 3 and 5 give the **same** output, 525,220, when raised to $N-1$ modulo $N$. Their ratio $u=5/3\bmod N$ therefore passes. Two further powers of $u$ determine the exact prime sum **1,640**, giving $631\times1{,}009$. The input has two ten-bit primes. [Checked powers and deduction](../PrimeFactors/FermatPowerCollisionMenu.lean)

This opportunity is rare at full size. Among all products of two distinct 1,024-bit primes whose product has 2,048 bits, **fewer than one in $2^{359}$** admits even one equality $a^{N-1}=b^{N-1}\pmod N$ with $1\le b<a\le2^{256}$. With the limit 65,536 on both integers, the bound is **one in $2^{481}$**. The numerator and denominator may both depend on the input. [Unconditional finite population bounds](../PrimeFactors/RationalFermatPassPopulation.lean)

## What is gained by comparing outputs?

Write $E=N-1$. A repeated output among $1^E,2^E,\ldots,H^E\bmod N$ tests every pair of integer arguments up to $H$ using $H-1$ modular powers and a table of their outputs. The residue at one is known. Every argument is a unit if $H$ is below the smaller prime. For the selected example, $u=212{,}228$, $u^{E/3}=504{,}125$ and $u^{E/7}=288{,}968$ modulo $N$. Subtracting one gives gcd one in both cases. Since $3^2$ and 7 divide $E$, the two-power witness forces $63\mid\gcd(p-1,q-1)$. The prime sum is then $N+1$ modulo $63^2=3{,}969$. The interval from 1,024 through 2,047 contains only the solution 1,640. The ordinary midpoint benchmark takes 23 tests on this product. [Sum and collision identities](../PrimeFactors/FermatPowerCollisionMenu.lean) · [Earlier witness theorem](how-often-a-fermat-pass-supplies-a-factor-sum-congruence.md)

Small products allow an exhaustive comparison. Among all **1,718** eligible twenty-bit products of distinct ten-bit primes, the following counts use equal weight per product. The ratio column includes the integer cases via denominator one. [Independent census](../tests/test_fermat_pass_population.py)

| Largest argument | Some integer base passes | Some two powers agree |
|---:|---:|---:|
| 5 | 7 | 14 |
| 8 | 8 | 15 |
| 16 | 16 | 38 |
| 32 | 28 | 91 |

For a fixed $N=pq$ put $g=\gcd(p-1,q-1)$. The number of different power outputs over **all units** is exactly $(p-1)(q-1)/g^2$, because every fiber of the power map has size $g^2$. If $H<p<q$ and $H$ exceeds this number, the first $H$ integers are guaranteed to contain a collision. That sufficient threshold depends on the unknown factors. [Image-size identity and pigeonhole theorem](../PrimeFactors/FermatPowerCollisionMenu.lean)

## Why even a very large rounded base has the same limitation

Choose any $0<k<d\le H$ and set $s=\lfloor kN/d\rfloor$. Although $s$ can be almost as large as $N$, the identity $ds=kN-r$ with $0<r<d$ gives $ds\equiv-r\pmod N$. Since $E$ is even and $d$ is a unit, $s^E=1$ exactly when $d^E=r^E\pmod N$. As $k$ varies, its remainders $kN\bmod d$ cover every nonzero residue modulo $d$. Consequently the **exact same products** qualify for some rounded base as for some ratio of this height. In the example $\lfloor2N/5\rfloor=254{,}671$ passes. [Equivalence for every eligible product](../PrimeFactors/RoundedFermatPasses.lean)

For the full-size counting argument a passing ratio requires both primes to divide $a^g-b^g$. A positive integer smaller than $2^{Bg}$ has at most $\lfloor Bg/1023\rfloor$ distinct prime divisors of size at least $2^{1023}$. For $g\le T$, summing over the possible gcd and both integer arguments gives at most $(2^B)^2 T\lfloor BT/1023\rfloor^2$ pairs. All arguments share the same upper tail for $g>T$. Taking $T=2^{384}$ at $B=256$ yields the stated bound after division by the proved population size. The count addresses equality modulo the whole product. [Divisibility and counting proof](../PrimeFactors/RationalFermatPassPopulation.lean) · [Common-divisor tail](../PrimeFactors/CommonPredecessorTail.lean)
