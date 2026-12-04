# When a public change of seed splits a 2,048-bit example

On this selected 2,048-bit product, the same randomly chosen unit can be used in two ways. Start the sequence $x\mapsto x^2-2$ at the unit itself, and **fewer than one in $2^{132}$** such starting values produces even a local repeat in a trillion steps. First transform the unit using the product, and **exactly four in five** reveal the smaller prime in one comparison. On this particular number the public choice $u=2$ succeeds. The benchmark obtains the divisor from $N$ and the base, then Lean certifies both prime factors. [Paired probability theorem](../PrimeFactors/ChebyshevPairedSeedComparison.lean) · [Benchmark input and expected factors](../benchmarks/line-powers.json) · [Direct comparison test](../tests/test_chebyshev_public_seed_family.py)

The primes were deliberately constructed with $p=3G+1$ and $q=5G+1$. Their product satisfies $15N+1=(15G+4)^2$, so one integer square root recovers $G$ whenever that relationship holds. A random pair of 1,024-bit primes carries no such promise. [Identity and exact recovery in Lean](../PrimeFactors/ChebyshevPublicSeedFamily.lean)

## What the public calculation uses

Let $D=N-1$. Given a unit $u$ modulo $N$, compute $y=u^D$ and use $x=y+y^{-1}$ as the seed. Compare $x$ with its first iterate $x^2-2$ by taking their difference’s gcd with $N$. The same gcd is obtained from the simpler calculation
$$
\gcd(u^{3(N-1)}-1,N).
$$
For squarefree $N$, this equivalence holds for every unit and every initial exponent in place of $D$. It follows from $x^2-2=x$ iff $y^3=1$ over each prime field. The benchmark therefore uses a single modular power and a single gcd. Both paths agree at base 2 in the independent check. [Equivalence and exact count](../PrimeFactors/ChebyshevPublicSeedFamily.lean) · [Benchmark evaluator](../experiments/line_powers.py)

Here $\gcd(D,p-1)=\gcd(D,q-1)=G$. Consequently $y^3=1$ always holds modulo $p$. At $q$, $y$ ranges uniformly over the subgroup of order five, and $y^3=1$ holds only at the identity. Exactly four of the five outcomes therefore give gcd $p$ and the fifth gives $N$. For comparison, omitting the factor three in the exponent tests whether $y=1$ at each prime. The two probabilities are $1/3$ and $1/5$ independently, giving a proper split with probability $2/5$. At base 2 that shorter test returns 1 for this input. [Uniform-unit proof and small complete censuses](../tests/test_chebyshev_public_seed_family.py) · [Earlier work on common predecessor divisors](common-predecessors.md)

## Why the original seed rarely repeats

The common integer $G$ is divisible by $2^{520}r$ with $r=21\cdot2^{128}+1$. The construction also arranges $s=111\cdot2^{128}+1$ to divide $p+1$ and $t=123\cdot2^{128}+1$ to divide $q+1$. At each of these three primes, $2^k\equiv\pm1$ requires $2^{126}\mid k$. Counting the trace lifts with a possible short return, then restricting to the same population of units used in the public-power comparison, yields the stated bound. Both large factors have 1,024 bits, and their product has 2,048 bits. [Certified moduli, primality, and common divisor](../PrimeFactors/ChebyshevSeedFamilyControl.lean) · [Local counting theorem](../PrimeFactors/ChebyshevRareShortRepeats.lean)

There is also a distinction on the earlier full-size example. Even there the public degree $N-1$ takes every starting residue into the small set that contained all possible short-return seeds. At either prime the number of possible output residues is less than one in $2^{135}$ of the field. Membership in that set is only a necessary condition for a quick repeat. The four-in-five success proof applies to the separate $3G+1,5G+1$ construction above. [Public Dickson image and exact local gcds](../PrimeFactors/ChebyshevPublicPowerEnvelope.lean) · [Classical Dickson value-set results](https://www.sciencedirect.com/science/article/pii/0022314X88900066)
