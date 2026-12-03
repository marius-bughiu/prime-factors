# The signed multiplier of a cubic discriminant

A third reading can distinguish the two primes on some coefficient pairs where both original cubic readings return exactly to their starting values. At $N=187$, the selected coefficients $(2,-15)$ pass both cubic tests. The additional reading is **120**. It equals $-1$ modulo 11 and $+1$ modulo 17, so $\gcd(120+1,187)=11$ and $\gcd(120-1,187)=17$. The input discriminant is a unit. The ordinary pair $(0,0)$ also passes both tests and gives the same sign at both primes. [Lean example and orientation proof](../PrimeFactors/CubicDiscriminantOrientation.lean) · [Independent replay](../tests/test_cubic_discriminant_multiplier.py)

## Computing the reading from the product

Write $F=X^3-rX^2+sX-1$. Express $X^j$ modulo $F$ as $a+bX+cX^2$. The three coefficients form the first column of the $j$th power of the companion matrix of $F$. Put $d=b+rc$ and compute

$$W_j=d^3-rcd^2+sc^2d-c^3.$$

All operations can be reduced modulo $N$ along the way. Binary powering takes $O(\log j)$ products of fixed-size matrices. There is no modular square root to choose. This is the cubic change-of-basis index form evaluated on a power. Index forms and their discriminant interpretation are classical. [Companion calculation and integral identity](../PrimeFactors/CubicDiscriminantMultiplier.lean) · [Gaál, index forms](https://ami.uni-eszterhazy.hu/uploads/papers/finalpdf/AAPASM_30_from45to54.pdf)

Let $\Phi_j(r,s)$ be the two coefficients after raising the three roots to the $j$th power, and let $\Delta$ denote the cubic discriminant. Lean proves over the integers, including for repeated roots and index zero, that

$$\Delta(\Phi_j(r,s))=\Delta(r,s)W_j^2.$$

For roots $x,y,z$, the alternating product $(x-y)(x-z)(y-z)$ itself acquires the factor $W_j$. This accounts for the two different local signs. On a regular stationary row, interchanging two roots gives $-1$ and cycling all three or fixing them gives $+1$. At an odd prime dividing a product index $pj$, the multiplier is $W_j\,\Delta^{(p-1)/2}$ on every regular input. Over an odd composite modulus, a multiplier coprime to the modulus preserves the Jacobi symbol of the discriminant. [Signed identities](../PrimeFactors/CubicDiscriminantOrientation.lean)

## What it costs to find a useful row

Any stationary pair with invertible discriminant gives $W_N^2=1$ modulo $N$. Recovering two different primes in this example uses the additional condition $W_N\ne\pm1$ modulo the product. At $713=23\cdot31$ the deliberately selected diagonal row $(-91,-91)$ gives $W_N=185$. Here $185-1$ is divisible by 23 and $185+1$ by 31. At $3{,}551=53\cdot67$, the selected coefficients $(1074,-333)$ give 2,545, congruent to $+1$ at 53 and $-1$ at 67. The values in these examples were selected by bounded searches on small known examples. For uniformly drawn full-width products and uniformly drawn regular coefficient pairs, the probability of passing both stationary tests is already below $2^{-999}$. Finding a useful row at full width remains open. [Stationarity population bound](../PrimeFactors/CubicCoefficientPopulation.lean) · [Coefficient definition](../PrimeFactors/CubicPartnerReadings.lean)
