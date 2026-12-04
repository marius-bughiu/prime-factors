# What either half of one Pascal remainder reveals

Multiply two distinct 1,024-bit primes to get a 2,048-bit number $N$. Put $k=2\lfloor\sqrt N\rfloor$ and let $C$ be the remainder when $\binom{N-1}{k}$ is divided by $N$. **Either the upper 1,024 bits or the lower 1,022 bits of $C$ determine the larger prime.** The two portions can be supplied independently. We know how to decode both. Computing either portion cheaply from $N$ remains open. [Upper-bit proof](../PrimeFactors/FactorSumPascalCoefficient.lean) · [Lower-bit proof](../PrimeFactors/PascalResidueSuffix.lean)

## Why the same remainder carries both readings

For distinct odd primes $p<q<2p$, the public even index $k$ lies in $[2p,3p)$ and $[q,2q)$. Lucas's theorem shows that at every even index in the intersection the coefficient has residues $\binom{q-1}{2}$ modulo $p$ and $1-p$ modulo $q$. There is an ordinary integer in $[0,N)$ with exactly those residues. Consequently

$$C=\frac{(q-1)(q-2)}{2}-p.$$

In particular $2C+2p+3q=q^2+2$. The leading digits record an approximation to a square. The trailing digits satisfy an invertible congruence. An earlier formula using roughly half this index gives $q-1$ directly if its complete remainder is supplied. Both approaches depend on access to the relevant remainder. [Lucas proof and exact representative](../PrimeFactors/FactorSumPascalCoefficient.lean) · [Earlier square-root index](pascal-readout.md)

## Reading the upper half

Write $z=2^{1024}\lfloor C/2^{1024}\rfloor$, which fills its missing low half with zeros. Compute $a=\lfloor\sqrt{2z}\rfloor$, round $a$ up to the next even integer if it is odd, and add three. The result is $q$. The proof places $2z$ between $(q-4)^2$ inclusive and $(q-2)^2$ exclusive. Since $q$ is odd, the two possible square-root values give the same answer after the parity adjustment. This is one integer square root after receiving the reading. [Rounding and precision theorem](../PrimeFactors/FactorSumPascalCoefficient.lean)

For a small example, $N=9{,}017=71\cdot127$ has $k=188$ and $C=7{,}804$. Removing the lower seven bits gives $z=7{,}680$. The floor of $\sqrt{15{,}360}$ is 123. Rounding up to 124 and adding three recovers 127. Of 186 small half-width controls covered by the rounding theorem, 43 required the parity adjustment. [Finite controls](../experiments/factor_sum_pascal_coefficient.py)

## Reading the lower bits

Write $q=2u+1$. The integer identity implies
$$F(u)=4u^3-(2C+1)u-N-C=0.$$
At any precision $2^b$, replacing $C$ by its low $b$ bits preserves this equation modulo $2^b$. For any integers $x,y$, the quotient of $F(y)-F(x)$ by $y-x$ is the odd number $4(x^2+xy+y^2)-(2C+1)$ when $x\ne y$. Thus $F(x)\equiv F(y)\bmod 2^b$ exactly when $x\equiv y\bmod 2^b$. The cubic permutes the residue classes, so the supplied $b$ bits specify a unique $u\bmod 2^b$.

The implementation starts at zero and inverts the odd slope modulo a growing power of two using extended Euclid. A Newton update from $t$ correct bits yields $2t+2$ correct bits because the quadratic remainder in the expansion has a factor of four. **Nine updates** reach 1,022 bits from scratch. Since the leading bit of the 1,024-bit prime $q$ is one and its trailing bit is one, its other 1,022 bits suffice. This theorem concerns the canonical remainder after reduction by $N$. [Executable Lean update and recovery theorem](../PrimeFactors/PascalResidueSuffix.lean)

At $9{,}017$ the low five bits of $C$ give 28. Two updates return $u\bmod32=31$ and the promised seven-bit width gives $q=64+2\cdot31+1=127$. On all 330 small eligible prime pairs tested, the low-bit decoder returned the larger prime. Substituting low bits of the original binomial **before** reduction gave a wrong answer on 317 of those pairs. A separate 1,022-bit synthetic congruence checks nine updates with a prescribed solution; it does not evaluate a full-width binomial. [Exact low-bit controls](../experiments/pascal_residue_suffix.py)

## What it costs to acquire the observation

The row and column are public. Knowing them does not by itself provide the bits of $C$. Forming the full binomial needs at least $2\lfloor\sqrt N\rfloor+1$ bits of storage for the integer at this index once $\lfloor\sqrt N\rfloor\ge5$. That rules out full materialization at 2,048 bits. It leaves open a method computing just the required digits after reduction. The successful small controls computed the coefficient as an integer, reduced it modulo the product, and only then removed digits. [Materialization bound](../PrimeFactors/FactorSumPascalCoefficient.lean)
