# When the lifted RH progression repeats one base

For $N=2{,}257=37\cdot61$, the compact RH proof uses the progression modulus $M=18{,}480N=41{,}709{,}360$. Even at this modulus, arbitrarily many nonzero contributions to its finite prime-power sum can all come from powers of one prime, $r=164{,}675{,}281$. The base has order three modulo both 37 and 61. Thus every $\gcd(r^j+1,N)$ equals 1, and $\gcd(r^j-1,N)$ equals $N$ when $3\mid j$ and 1 otherwise. Learning this base supplies no proper factor through those tests. [Lean proof](../PrimeFactors/LiftedCubicPrimePowerIsolation.lean)

The sum takes $n\equiv1\pmod M$ and weights $\Lambda(n)$ by $(1-(n/d))(1/n-1/T)$, where $(n/d)$ is the Legendre symbol. In the analytic application, the auxiliary prime $d$ lies in the class $M/2-1\pmod M$. Here $r\equiv1\pmod{18{,}480}$ and $r\equiv47\pmod{2257}$, so $r^j$ enters the progression exactly when $3\mid j$. [Pinned weight definition](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/New/Endgame/PrimeError.lean#L18-L33) · [Pinned modulus and auxiliary class](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/New/Main.lean#L156-L172)

**First choose the finite cutoff $T$.** Lean proves that an arbitrarily large prime $d$ in the prescribed class can then make $r$ a quadratic nonresidue and every other prime through $T$ a residue. The Chinese remainder theorem prescribes those signs, and Dirichlet’s theorem supplies the prime. The exact support below $T$ consists of the integers $r^{3(2j+1)}<T$ for $j\ge0$. At $n=T$ the reciprocal weight vanishes. This construction establishes the claim for $N=2257$ with a cutoff-dependent $d$. The upstream analytic bound fixes its parameters while the endpoint grows. [Finite support theorem](../PrimeFactors/LiftedCubicPrimePowerIsolation.lean) · [Upstream eventual bound](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/New/Main.lean#L131-L141)

## What the two numerical examples show

| Product $N$ | Progression modulus $M$ | Auxiliary prime $d$ | Index $(r^3-1)/M$ | Earlier contributing prime |
|---|---:|---:|---:|---:|
| $37\cdot61=2{,}257$ | 41,709,360 | 729,913,799 | 107,066,033,509,940,589 | $1+8M=333{,}674{,}881$ |
| $1{,}399\cdot2{,}083=2{,}914{,}117$ | 53,852,882,160 | 80,779,323,239 | 82,923,244,890,969 | $1+34M=1{,}830{,}997{,}993{,}441$ |

The first auxiliary is $17M+(M/2-1)$ and the second is $M+(M/2-1)$. For each one, the cube and the earlier prime in the table have symbol $-1$. Both contribute at endpoint $T=r^3+1$. The examples verify the prescribed class and the common order directly, and exhibit a second base for each explicit $d$. [Independent primality, sign, order and index checks](../tests/test_lifted_cubic_prime_power_isolation.py)

For $N=2257$, a literal scan of the nontrivial progression entries through the first supported cube in the isolation construction would visit $107{,}066{,}033{,}509{,}940{,}589$ entries. Checking a supplied base instead takes modular powers and gcds. On the second, deliberately selected product, plain Fermat factorization checks 34 integer midpoints, from 1,708 through 1,741, where $1{,}741^2-N=342^2$. The support theorem provides an existence result for $d$ and gives no efficient way to acquire a second separating base from an arbitrary product. [Fermat comparison](../tests/test_lifted_cubic_prime_power_isolation.py)
