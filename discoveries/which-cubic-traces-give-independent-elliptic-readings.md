# Which cubic traces give independent elliptic readings?

Choose an integer trace $r$. For $N=pq$ with distinct primes above three, sum the Jacobi symbol of the discriminant of $X^3-rX^2+sX-1$ over every second coefficient $s\bmod N$. Among all smooth rational traces in this family, only **$r=0$ and $r=-6$** have an integral elliptic $j$-invariant. Those two traces give **exactly the same signed sum on every such product**. Their common value vanishes precisely when at least one of $p,q$ is 2 modulo 3. [Rational classification](../PrimeFactors/CubicDiscriminantEllipticIntegral.lean) · [Equality and vanishing](../PrimeFactors/CubicDiscriminantEllipticCM.lean)

For example, both traces give zero at $55=5\cdot11$, and both give $-5$ at $91=7\cdot13$. Both products are 1 modulo 3. At $1{,}333=31\cdot43$ both choices give $-32$. A supplied sum distinguishes these two prime residue patterns. If $N$ is 2 modulo 3, a single public remainder already settles the entire reading as zero. For the other public residue, the direct evaluator still takes $N$ Jacobi evaluations, at least $2^{2047}$ for a 2,048-bit input. [Independent point and symbol counts](../tests/test_cubic_discriminant_elliptic.py)

## The curve of a signed row

Write $D(r,s)=r^2s^2-4s^3-4r^3+18rs-27$. The substitutions $x=-4s$ and $y=4z$ take $z^2=D(r,s)$ to the Weierstrass curve

$$
E_r:\quad y^2=x^3+r^2x^2-72rx-64r^3-432 .
$$

At an odd prime $p$, its projective point count equals $p+1+T_p(r)$, where $T_p(r)=\sum_s(\frac{D(r,s)}p)$. For each abscissa $s$ there are $1+(\frac{D(r,s)}p)$ possible ordinates, and the point at infinity contributes one. The curve discriminant is $4096(r^3-27)^3$. Thus $r^3=27\bmod p$ is exactly the singular case for this model. At every such trace for $p>3$, rescaling by a cube root of unity reduces the signed sum to $-(\frac{-3}{p})$. When $N$ divides $r^3-27$, the entire product reading therefore costs one Jacobi evaluation, $(\frac{-3}{N})$. At good fibers $T_p(r)$ is the negative Frobenius trace. Chinese remaindering gives $T_N(r)=T_p(r)T_q(r)$. When $E_r$ has good reduction at both primes this is the usual squarefree elliptic $L$-series coefficient $a_N$. The point counts, signs and CRT identity are checked directly. [Weierstrass model and proof](../PrimeFactors/CubicDiscriminantElliptic.lean) · [Coefficient convention and earlier quartic reading](quartic-trace.md)

Every trace that is good at both primes gives the same residue modulo three.

$$
T_N(r)\equiv (p+1)(q+1)\pmod 3 .
$$

Since $(p+1)(q+1)=N+1+p+q$, a supplied sum modulo three gives $p+q\bmod3$ by subtracting the public $N+1$. Additional good traces repeat that same residue. In fact $\#E_r(\mathbf F_p)$ is exactly three times the number of irreducible norm-one cubics with trace $r$ when $r^3\ne27$. For a fixed $s$, let $b$ be the number of distinct base-field roots. The quadratic character equals $b-2$ for reducible cubics on a good trace fiber and equals 1 for irreducible cubics. Every nonzero base-field element occurs as a root for exactly one $s$. Summing gives the factor of three. Moisio’s Theorem 5.1 gives a projective point count for the same irreducible count when the trace and norm are nonzero, using the curve $y^2+xy+cy=x^3$ with $c=r^{-3}$. The finite cubic argument also covers trace zero. [Exact count and congruence](../PrimeFactors/CubicDiscriminantEllipticThird.lean) · [Moisio, §5](https://arxiv.org/pdf/0706.2112)

## Why the two rational choices agree

The invariant is

$$
j(E_r)=\left(\frac{r(r^3+216)}{r^3-27}\right)^3 .
$$

If it is an algebraic integer for rational $r$, its rational cube root $h$ is an integer. The monic equation $r^4-hr^3+216r+27h=0$ then makes $r$ an integer too. The denominator $r^3-27$ must divide $243r$. For $|r|\ge17$, its absolute value exceeds $|243r|$. Checking the remaining integers leaves $0$ and $-6$, both with $j=0$. The classical integrality of CM $j$-invariants therefore excludes every other smooth rational trace from giving a rational curve with complex multiplication in this family. [Checked integer classification](../PrimeFactors/CubicDiscriminantEllipticIntegral.lean) · [Sutherland, integrality of CM invariants](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec20.pdf)

For the two surviving traces a substitution gives $D(-6,3-3s)=-27D(0,s)$. At $p=2\bmod3$, cubing permutes the field, so the sum of the characters of $D(0,s)=-4s^3-27$ vanishes. At $p=1\bmod3$, a nontrivial cube root of unity $u$ gives $(2u+1)^2=-3$. The twist therefore preserves the sum there too. Nonzero cubes have exactly three preimages, so at these split primes $T_p(0)\equiv1\bmod3$ and cannot vanish. This proves equality at each prime before multiplication at $N$. The result concerns this family of signed observations. It uses no numerical equidistribution assumption or coefficient oracle. [Finite-field proofs](../PrimeFactors/CubicDiscriminantEllipticCM.lean)
