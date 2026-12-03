# What two Perrin traces determine about three roots

For a cubic whose three roots have product one, two coefficients determine the entire unordered list of roots, including multiplicity. If raising the roots to a positive power $q$ preserves both coefficients, there are only two possibilities for their orders. **Either every root order divides $q^2-1$, or every root order divides $q^2+q+1$.** The same choice holds for all three roots. These alternatives hold over any field and each is attained in arbitrarily large prime fields. [Root permutation and order bounds](../PrimeFactors/CubicRootPermutation.lean) · [Sharpness in prime fields](../PrimeFactors/CubicRootOrderSharpness.lean)

## What the two readings say

Let $a,b,c$ be roots of $X^3-rX^2+sX-1$ in a splitting field. Their product is one, so
$$
r=a+b+c,\qquad s=ab+bc+ca=a^{-1}+b^{-1}+c^{-1}.
$$
The forward reading at $q$ is $a^q+b^q+c^q$. The inverse reading is $a^{-q}+b^{-q}+c^{-q}$. Equality to $r$ and $s$ respectively says the powered roots have exactly the original cubic polynomial. Its multiset of roots is unique. This reasoning also covers a repeated root. [Two-coefficient equivalence](../PrimeFactors/CubicRootPermutation.lean)

For a semiprime $N=pq$, the public central readings in the recurrence are taken at $N$ and $-N$. In characteristic $p$, the $N$-th power sum is the $p$-th power of the $q$-th power sum. Since $r,s$ lie in the prime field and Frobenius is injective, a match at both public indices gives the two equalities at the partner exponent $q$. Thus a local match constrains the unknown partner prime. The order bounds below need no information about how often either public reading actually matches. [Finite-field root criterion](../PrimeFactors/CubicRootPermutation.lean)

Grantham's account of the Perrin test defines a signature with six neighboring indices and includes a discriminant-symbol condition. Its two central entries are the ones studied here. For the classical Perrin sequence the recurrence parameters are $r=0$, $s=-1$. The constructions below vary the cubic coefficients. [Grantham, *There Are Infinitely Many Perrin Pseudoprimes*, §2](https://arxiv.org/html/1903.06825)

## The two cycle possibilities

A permutation of three roots either fixes a position or is a three-cycle. In the first case every root returns after at most two steps, so $x^{q^2}=x$. The fixed root also satisfies $x^q=x$. Since every root is nonzero, its order divides $q^2-1$, and the fixed root's order divides $q-1$. In the second case the triple is $x,x^q,x^{q^2}$. Its product is one, giving $x^{1+q+q^2}=1$ for each root. Both cases imply the coarser divisor $q^6-1$. [Cycle classification](../PrimeFactors/CubicRootPermutation.lean)

For $q\ge2$, the **least single universal exponent** for all such passing triples is
$$
L(q)=\operatorname{lcm}(q^2-1,\ q^2+q+1).
$$
The gcd of its two arguments is three when $q\equiv1\pmod3$ and one otherwise. For any lower bound on $p$, choose a prime $p$ above it with $p\equiv1\pmod{L(q)}$. The cyclic multiplicative group of the prime field has an element $x$ of each required order. For order $q^2-1$, use $(x,x^q,(x^{q+1})^{-1})$. For order $q^2+q+1$, use $(x,x^q,x^{q^2})$. The triples each have three distinct roots. Thus every universal exponent must contain both divisors, even if its domain is restricted to separable cubics split in arbitrarily large prime fields. The two triples can belong to different cubics. [Optimal universal exponent](../PrimeFactors/CubicRootOrderSharpness.lean)

## An example where both branches matter

Take $q=3$. The least common exponent is $\operatorname{lcm}(8,13)=104$, versus $3^6-1=728$. In the same field of 313 elements the following triples attain both required orders. [Lean controls](../PrimeFactors/CubicRootOrderSharpness.lean) · [Independent order and coefficient checks](../tests/test_cubic_root_permutation.py)

| Roots | Cubed roots, in the same positions | Forward and inverse traces | Order of first root |
| --- | --- | --- | ---: |
| 5, 125, 312 | 125, 5, 312 | 129, 182 | 8 |
| 27, 277, 294 | 277, 294, 27 | 285, 138 | 13 |

Either central coefficient can matter. Modulo 17 the norm-one triple $(5,9,14)$ and its cube $(6,15,7)$ both have forward trace 11, while the inverse trace changes from 3 to 16. Inverting each root exchanges the roles of the two readings. The finite replay also checks every norm-one multiset for the primes through 29, including repeated roots, and every exponent from 1 through $2p-1$ in each field. [Single-trace counterexample](../PrimeFactors/CubicRootOrderSharpness.lean) · [Bounded enumeration](../tests/test_cubic_root_permutation.py)

The public readings can be obtained from the cubic companion recurrence with a constant number of residues per matrix entry and $O(\log N)$ matrix multiplications by repeated squaring. Using this local order description for a specified product still requires a match and access to a relevant order or an independently certified divisor of it. The exact universal exponent concerns the information conveyed by the two equalities and gives no measured acceleration for factoring a balanced 2,048-bit input.
