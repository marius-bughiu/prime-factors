# How many Lucas norm choices pass at a fixed trace?

On the worked product $37{,}399=149\cdot251$, exactly **one in 63** valid norm residues passes the first Lucas test at any fixed trace coprime to the product. The count is exact for every product of two distinct odd primes. It samples the norm $Q$ uniformly with the product and trace held fixed. [Exact count and conditional fraction](../PrimeFactors/UniformLucasNormExact.lean)

## The count for a fixed product

Write $N=pq$, fix an integer $P$ coprime to $N$, and take each $0\le Q<N$ once. A valid norm satisfies $\gcd(Q,N)=\gcd(P^2-4Q,N)=1$. Set $D=P^2-4Q$ and $E=N-(D/N)$, using the Jacobi symbol. The first test passes when $U_E=0\pmod N$ for the Lucas recurrence $U_0=0$, $U_1=1$, $U_{j+2}=P U_{j+1}-Q U_j$. The count includes parameters whose integer recurrence already vanishes at the relevant index. [Test definition](../PrimeFactors/UniformLucasNormCount.lean) · [Integer-zero families](which-lucas-parameters-always-pass.md)

For signs $s,t\in\{-1,1\}$, let $G_{s,t}=\gcd(p-s,q-t)$. The number of valid passing choices with local discriminant signs $(s,t)$ is

$$
\left\lfloor\frac{G_{s,t}-1}{2}\right\rfloor^2.
$$

Adding all four terms counts every passing norm. Exactly $(p-2)(q-2)$ norms are valid because the two excluded values in each prime field are $0$ and $P^2/4$, which are distinct. Dividing the sum by this valid count gives the conditional probability. Dividing by $pq$ gives the probability that a uniformly chosen residue both passes the gcd gates and passes the Lucas test. [CRT equality and valid population](../PrimeFactors/UniformLucasNormExact.lean)

| Prime factors | Common divisors for $(+,+),(+,-),(-,+),(-,-)$ | Passing norms | Valid norms | Conditional fraction |
| --- | --- | ---: | ---: | ---: |
| 7 and 13 | 6, 2, 4, 2 | 5 | 55 | $1/11$ |
| 149 and 251 | 2, 4, 50, 6 | 581 | 36,603 | $1/63$ |
| 2,593 and 3,889 | 1,296, 2, 2, 2 | 418,609 | 10,071,217 | $418{,}609/10{,}071{,}217$ |

The last two prime pairs come from selected successful examples. A pass at $E$ is just the first observation. The separate sum or gap result also requires a miss at a divisor index. Each chosen $Q$ can be tested using modular recurrence doubling in $O(\log N)$ steps. The table's closed-form counts use $p$ and $q$ separately. They do not give a procedure to obtain either factor from $N$ or predict that a preselected small integer $Q$ will pass. [Two-reading examples and cost](when-changing-the-lucas-parameters-restricts-the-sum-or-gap.md)

## Average over balanced 2,048-bit products

Choose a product uniformly from the eligible products of two distinct 1,024-bit primes. A trace coprime to that product may be chosen after seeing it. If the norm is then drawn uniformly from its valid residues, the mean probability of a whole-product pass is **less than $2^{-997}$**. The same ceiling holds if the norm is drawn from all unit residues, including the choices whose discriminant fails the public gcd check. Both counts include every automatic zero that belongs to the sampled set. These are averages over products. A selected product such as 37,399 can have a much higher rate. [Both sampling theorems](../PrimeFactors/UniformLucasNormPopulation.lean)

For each fixed pair of signs the signed prime neighbors are even. Halving them puts both between one and $X=2^{1023}$ and determines the original pair uniquely within the sign class. Group the resulting pairs by the gcd $h$ of their halves. A group has at most $\lfloor X/h\rfloor^2$ members, each contributing at most $h^2$ passing norms. Summing over the groups gives $X^3$ per sign pair. Summing all four contributions and using the lower bounds on the number of valid norms and eligible products gives the stated fraction. [Gcd-square estimate](../PrimeFactors/FermatPassPopulation.lean) · [Unconditional sample size](../PrimeFactors/ChebyshevPrimeSample.lean)

## Why the polynomial bound is exact

In a field of odd prime order $p$, write $a=P\bmod p$ and suppose $a\ne0$. Let $g$ be a positive divisor of either $p-1$ or $p+1$. Consider the $g$-th roots of unity $w$ in the algebraic closure, omitting $1$ and $-1$. Each remaining $w$ gives two distinct roots of the characteristic quadratic with ratio $w$ and sum $a$. Their product is
$$
Q=\frac{a^2w}{(1+w)^2}.
$$
The ratios $w$ and $w^{-1}$ give exactly the same $Q$, and no other two ratios do. When $g\mid p-1$, raising to the $p$-th power fixes $w$. When $g\mid p+1$, it takes $w$ to $w^{-1}$. In both cases $Q$ lies in the prime field. The root difference $a(w-1)/(w+1)$ is respectively fixed or negated, giving the required square or nonsquare discriminant. Removing the self-inverse ratios and pairing the rest gives exactly $\lfloor(g-1)/2\rfloor$ ordinary roots of $U_g(a,Q)$. The polynomial degree bound excludes additional norm values. [Roots of unity and sign proof](../PrimeFactors/LucasNormExactCount.lean) · [Norm polynomial degree](../PrimeFactors/LucasNormPolynomial.lean)

For a valid passing $Q$ on $pq$, both local ranks divide the common $G_{s,t}$. Conversely, any pair of local roots at that common index has signs $(s,t)$ and lifts by the Chinese remainder theorem to a unique passing $Q\bmod pq$. This explains the square in the count. [Local ranks](../PrimeFactors/VariableLucasRank.lean) · [Exact product count](../PrimeFactors/UniformLucasNormExact.lean)

The prime-field result also covers every positive index $j$, including multiples of $p$. Set $g_-=\gcd(j,p-1)$ and $g_+=\gcd(j,p+1)$. The entire field contains exactly
$$
\left\lfloor\frac{g_--1}{2}\right\rfloor+
\left\lfloor\frac{g_+-1}{2}\right\rfloor+
\mathbf 1_{p\mid j}
$$
norms with $U_j(a,Q)=0$. The extra norm is $Q=(a/2)^2$. Its repeated characteristic root gives $U_j=j(a/2)^{j-1}$. An independent replay enumerates every nonzero trace and every norm at the ten odd primes through 31 and all positive indices through $2p+3$. For each of the 15 products formed from distinct primes in $\{3,5,7,11,13,17\}$, it also checks the literal composite reading and both local signs at three traces. [Arbitrary-index theorem](../PrimeFactors/LucasNormAllIndices.lean) · [Independent finite replay](../tests/test_lucas_norm_exact_count.py)
