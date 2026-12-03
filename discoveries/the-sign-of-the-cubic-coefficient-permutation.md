# The sign of the cubic coefficient permutation

At a known odd prime $p$, one Jacobi symbol determines the sign of a permutation of all $p^2$ cubic coefficient pairs. Write $M=p^2+p+1$ and $E=\operatorname{lcm}(p^2-1,M)$. Raising the three roots of $X^3-AX^2+BX-1$ to $j$ gives a permutation exactly when $j$ is coprime to $E$. For any positive such $j$, its sign is

$$
\left(\frac{D_p}{j}\right),\qquad
D_p=
\begin{cases}
M & p\equiv1\pmod4,\\
(1-p^2)M & p\equiv3\pmod4.
\end{cases}
$$

The sign is $+1$ for an even permutation and $-1$ for an odd one. At a known $p$, computing $D_p$ needs two small-degree polynomial evaluations. The Euclidean algorithm evaluates the Jacobi symbol. For distinct odd primes $p,q$, if both local maps permute, the sign at product index $N=pq$ on the $N^2$ coefficient rows is $(D_p/q)(D_q/p)$. This expression uses both primes. Directly following the permutation cycles from $N$ visits all $N^2$ coefficient pairs. An efficient way to acquire the sign from $N$ alone remains open. [Permutation criterion](../PrimeFactors/CubicPowerPermutationCriterion.lean) · [CRT sign](../PrimeFactors/CubicPermutationSign.lean)

Two cases have a direct public answer. A square of a permutation has sign $+1$. Inverting all three roots swaps the two coefficients. On an odd modulus $N$, this swaps one pair of rows for each unordered pair of unequal coefficients, giving sign $(-1)^{(N-1)/2}$ from $N$ modulo four. An exponent congruent to $-1$ modulo the local root orders realizes this inversion. [Square and inversion theorems](../PrimeFactors/CubicPermutationSign.lean)

## Where the character comes from

Over the complex numbers, let $T_p(A,B)$ be the coefficients after raising each root to $p$. Its $p^2$ fixed points are unordered norm-one triples of roots of unity of order dividing $E$. Reducing these triples in characteristic $p$ identifies the fixed points with the whole prime-field coefficient plane, compatibly with powering. This description and count occur in Theorem 3.2 and Lemma 4.1 of Küçüksakallı. [Value sets of bivariate Chebyshev maps over finite fields](https://arxiv.org/pdf/1507.00487)

Let $J$ be the Jacobian determinant of $T_p-I$ at a fixed point. Put $a=1-p, b=1-p^2, c=M$ and $g=\gcd(3,p-1)$. The rows fall into five types.

| Action of powering by $p$ on the three roots | Number of rows | $J$ |
| --- | ---: | ---: |
| Three distinct fixed roots | Remaining rows | $a^2$ |
| One fixed, two exchanged | $(p^2-p)/2$ | $b$ |
| Three cycled | $(M-g)/3$ | $c$ |
| Exactly two equal | $p-1-g$ | $ab$ |
| All three equal | $g$ | $b(1-p^3)$ |

For three distinct roots, local logarithms of the roots vary in the plane $h_1+h_2+h_3=0$. The derivative there is $p$ times the indicated permutation or its inverse, with the same determinant for $T_p-I$. At a double root use the coordinates $h_1+h_2,(h_1-h_2)^2$, which scale by $p,p^2$. At a triple root the elementary symmetric functions of degrees two and three on this plane scale by $p^2,p^3$. Multiplying the last column with its stated multiplicities leaves the square class $c b^{(p-1)/2}$, since $1-p^3=ac$. This gives $D_p$. [Square-class calculation](../PrimeFactors/CubicPermutationSign.lean) · [Irreducible family count](../PrimeFactors/CubicIrreducibleFamilyCount.lean)

Here is why that product controls the permutation sign. Evaluate the $p^2$ monomials $A^iB^k, 0\le i,k<p$, at the $p^2$ fixed points, forming a square matrix $V$. For the two fixed-point equations $F=T_p-I$, form a two-column divided-difference matrix at $x=(A,B),y=(U,V')$. Its first column is $(F(A,B)-F(U,B))/(A-U)$, and its second is $(F(U,B)-F(U,V'))/(B-V')$. Both quotients are polynomials. At distinct fixed points this matrix kills the nonzero difference vector. At equal points its determinant is $J$.

The two equations have leading forms $A^p,B^p$, by the cubic moment recurrence. Reduce the divided-difference determinant in both pairs of variables using those equations. Each reduction lowers total degree. The top-degree terms, all of degree $2p-2$, pair each monomial with its complementary exponents $(p-1-i,p-1-k)$, with coefficient one. After reversing both exponents on the right, the coefficient matrix is triangular by total degree with identity diagonal blocks. The reversal has sign $+1$ since the same permutation acts on both coordinate indices. Thus the original coefficient matrix $C$ has determinant one. Evaluation gives $VCV^{\mathsf T}=\operatorname{diag}(J)$, hence $(\det V)^2=\prod J$.

For an odd prime $ell\nmid E$, reduction in characteristic $ell$ preserves the $E$-th roots of unity and the nonzero determinant. Frobenius permutes the rows of the reduced matrix exactly as powering by $ell$. Its action multiplies the determinant by the permutation sign. Euler's criterion gives this same multiplier as $(D_p/\ell)$. Multiplicativity extends the result to every admissible $j$. [Determinant and Frobenius lemmas](../PrimeFactors/CubicPermutationSign.lean)

## Checks and limits

Lean proves multiplicativity, the actual CRT sign, the determinant and Frobenius implications, and the five-type square-class simplification. The identification of the divided-difference matrix and the local Jacobians above is a paper proof. Independent tests compare literal cycles for ten odd primes through 31 and every odd exponent below 50. For $p=3,5,7$ they also differentiate the recurrence directly at every fixed point over auxiliary fields and check $(\det V)^2=\prod J$. [Tests](../tests/test_cubic_permutation_sign.py)

For $35=5\cdot7$ the two local signs are $-1,+1$. For $65=5\cdot13$ both are $-1$. Counting the global cycles confirms the product rule in both examples. Two balanced examples even share the public byte $83$. At $851=23\cdot37$ the global sign is $-1$, and at $1363=29\cdot47$ it is $+1$. The byte alone therefore leaves the sign undetermined. These are selected examples with known primes. [Literal cycle checks](../tests/test_cubic_permutation_sign.py)
