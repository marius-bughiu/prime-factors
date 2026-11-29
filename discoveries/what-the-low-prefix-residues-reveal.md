# What the low divisor-prefix residues reveal

Parity is the first divisor-prefix reading we can obtain across an arbitrary cutoff using only two integer square roots. It supplies no unknown information about the sum of two odd prime factors. Modulo three the picture changes. On products equal to one modulo three, an exact reading of the adjacent difference selects between two possible sums **modulo nine**. Obtaining this second reading still requires substantial work. [Parity proof](../PrimeFactors/DivisorPrefixParity.lean) · [Modulo-three proof](../PrimeFactors/DivisorPrefixModThree.lean)

## Two square roots give the parity

Let $P(D)=\\sum_{n=2}^D(\\sigma(n)-n-1)$, where $\\sigma(n)$ adds all positive divisors. For every nonnegative integer $D$ put $h=\\lfloor D/2\\rfloor$. Then
$$P(D)\\equiv\\max(0,\\lfloor\\sqrt D\\rfloor-1)+\\lfloor\\sqrt h\\rfloor+h\\pmod2.$$
In the sum over ordered divisor pairs, swapping the coordinates pairs off all terms in the unweighted count except the diagonal. Rows with an even first coordinate reduce to a count at half the cutoff. This also recovers the classical fact that $\\sigma(n)$ is odd precisely on squares and twice squares. [Pairing and the two-square-root formula](../PrimeFactors/DivisorPrefixParity.lean)

For $N=pq$ with two distinct odd primes, $P(N)-P(N-1)=p+q$ is even. Both parity readings therefore coincide. Their common value varies across inputs. For 65 it is zero and for 323 it is one. In both cases the product alone supplies the same value directly. [Kernel-checked controls](../PrimeFactors/DivisorPrefixParity.lean)

## A reading that does distinguish two possibilities

Modulo three, a triangular number $1+2+\\dots+t$ is 1 if $t\\equiv1\\pmod3$, and zero otherwise. Summing over complementary divisors gives the exact count
$$\\sum_{n=1}^D\\sigma(n)\\equiv\\#\\{1\\le v\\le D:\\lfloor D/v\\rfloor\\equiv1\\pmod3\\}\\pmod3.$$
The public triangular term and the contributions $n+1$ convert this to the proper-divisor prefix. Grouping the repeated quotients uses divisors up through $\\lfloor\\sqrt D\\rfloor+1$. The formula avoids a full divisor sieve. Its explicit scan still has square-root size. [Character identity, prefix correction and grouped count](../PrimeFactors/DivisorPrefixModThree.lean)

Write $S=p+q$. If $N\\equiv2\\pmod3$, the factors occupy opposite nonzero residues, so $S\\equiv0\\pmod3$ follows from $N$. If $N\\equiv1\\pmod3$, the factors occupy the same residue. In that case the adjacent prefix difference has the following interpretation.

| Difference modulo 3 | Both prime residues modulo 3 | Consequence for the sum |
| ---: | ---: | --- |
| 2 | 1 | $S\\equiv N+1\\pmod9$ |
| 1 | 2 | $S\\equiv-(N+1)\\pmod9$ |

In the first row, $9$ divides $(p-1)(q-1)$. In the second, $9$ divides $(p+1)(q+1)$. The first case is also equivalent to the existence of a unit of order three modulo $N$. This equivalence gives a second description of the unknown branch. Evaluating either description cheaply from the product remains open here. [Lift modulo nine and group-order characterization](../PrimeFactors/DivisorPrefixModThree.lean)

For example, $2623=43\\cdot61$ and $3127=53\\cdot59$ both have two six-bit prime factors and are both $31\\pmod{36}$. Their adjacent jumps respectively choose $104\\equiv5\\pmod9$ and $112\\equiv4\\pmod9$. These examples distinguish two products with the same public residue, and make no assumption about how cheaply one can compute the readings. [Balanced examples](../PrimeFactors/DivisorPrefixModThree.lean)
