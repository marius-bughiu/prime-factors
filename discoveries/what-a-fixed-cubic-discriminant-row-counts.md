# What a fixed cubic discriminant row counts

For $N=pq$ with distinct primes above three, fix the public trace at $r=3$. List the Jacobi symbols of the cubic discriminant as its second coefficient runs through $0,\ldots,N-1$. If the list contains $Z$ zeros, then **$p+q=(Z+4)/2$**. In the same list, the number of positive entries minus the number of negative entries is simply the public Jacobi symbol $(-3/N)$. Thus computing the signed sum as one symbol gives a different observation from obtaining the zero count. [Zero-count theorem](../PrimeFactors/CubicDiscriminantFiberCRT.lean) · [Signed-sum theorem](../PrimeFactors/CubicDiscriminantFiberThree.lean)

For $N=187=11\cdot17$, the 187 symbols consist of 52 zeros, 68 positive entries and 67 negative entries. The zeros give $(52+4)/2=28$, the correct sum. The signed difference is one. For $11{,}371=83\cdot137$, 436 zeros give the sum 220. Direct evaluation visits all $N$ second coefficients, which is at least $2^{2047}$ visits on a 2048-bit input. The proof gives a short interpretation of an exact supplied count. Acquiring that count efficiently for an unknown product remains open. [Independent census](../tests/test_cubic_discriminant_fiber.py)

## What changes with the chosen trace

The cubic is $X^3-rX^2+sX-1$. Its discriminant is $r^2s^2-4s^3-4r^3+18rs-27$. Write $c_p(r)$ for the number of residues $s\bmod p$ where this discriminant vanishes. Each such coefficient has a unique repeated unit root $u$. Its three roots, with multiplicity, are $u,u,u^{-2}$, so $r=2u+u^{-2}$. Equivalently, the inverse repeated roots $x=1/u$ are the distinct roots of

$$
x^3-rx+2=0.
$$

There are at most three. The two sets of exceptional residues modulo $p$ and $q$ give exactly $qc_p+pc_q-c_pc_q$ zeros modulo $N$ by inclusion-exclusion. At trace three the discriminant factors as $-(4s+15)(s-3)^2$. Its two zeros modulo every prime above three are $3$ and $-15/4$. In characteristic three they coincide, giving $q+4$ zeros when $N=3q$ and $q>3$. [Roots and critical traces](../PrimeFactors/CubicDiscriminantFiber.lean) · [CRT count](../PrimeFactors/CubicDiscriminantFiberCRT.lean) · [Trace-three exceptions](../PrimeFactors/CubicDiscriminantFiberThree.lean)

## How often each local count occurs

Fix a prime $p>3$ and vary $r$ over all $p$ traces. Let $e=\gcd(3,p-1)$ and let $a_p=p+1-\#E(\mathbf F_p)$ for the elliptic curve $E:y^2=x^3+1$, including its point at infinity. The first column below counts **distinct** singular choices of the second coefficient.

| Singular choices | Number of traces giving that many |
| --- | --- |
| 0 | $(p+1-a_p)/3$ |
| 1 | $(p-e+a_p)/2$ |
| 2 | $e$ |
| 3 | $(p-2-3e-a_p)/6$ |

In particular, exactly one third of the elliptic point count equals the number of traces with an entirely nonsingular row. The two-choice traces are exactly $3\zeta$ for $\zeta^3=1$. For $p\equiv2\pmod3$, cubing permutes the field and the Lean proof gives $a_p=0$ through a direct count. For $p\equiv1\pmod3$, Gauss's classical formula also evaluates the trace. Write $p=A^2+3B^2$ with $A\equiv1\pmod3$, then $a_p=2A$. The formula in terms of the elliptic point count is kernel-checked for both prime classes. The Gauss evaluation in the second class is an external theorem. [Lean histogram](../PrimeFactors/CubicDiscriminantFiberDistribution.lean) · [Point-count identity](../PrimeFactors/CubicDiscriminantFiberPointCount.lean) · [Gauss formula, Theorem 2.3](https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/Diophantine_m_tuples_in_finite_fields10.pdf#page=6)

The curve enters through collisions. Two distinct inverse roots $x,y$ give the same trace precisely when $xy(x+y)=2$. Put $z=2/(x+y)$ and $t=(x-y)/(x+y)$. Then $z^3+t^2=1$ and both coordinates are nonzero. The inverse sends $(z,t)$ to $((1+t)/z,(1-t)/z)$. Negating $z$ gives the displayed elliptic equation. Adding back the two points with $z=0$, the $e$ points with $t=0$, and the point at infinity accounts for the complete curve. [Collision bijection](../PrimeFactors/CubicDiscriminantFiberCurve.lean) · [Restored points](../PrimeFactors/CubicDiscriminantFiberPointCount.lean)

Over the rational numbers this curve has rank zero and exactly six points. In the coordinates $z^3+t^2=1$, the points with both coordinates nonzero are $(-2,3)$ and $(-2,-3)$. The inverse map gives the single unordered rational collision ${-2,1}$ at trace three. This rational conclusion uses the published curve data. Over finite fields the table counts the additional collisions. [LMFDB curve 36.a4](https://www.lmfdb.org/EllipticCurve/Q/36/a/4)

For a uniformly selected trace modulo $pq$, the number of traces realizing a given ordered pair $(c_p,c_q)$ is exactly the product of the two local frequencies. Hasse's bound $|a_p|\le2\sqrt p$ makes all four frequencies positive for every prime $p\ge23$, hence all 16 joint outcomes are attainable if both primes meet that bound. The Lean implication takes the Hasse inequality as a hypothesis. The CRT identity and the frequencies themselves have no analytic premise. At small primes the zeros in the table matter, for example there are no three-choice traces at 13 or 19. [Joint count and Hasse implication](../PrimeFactors/CubicDiscriminantFiberPointCount.lean) · [Hasse’s theorem and proof](https://math.mit.edu/classes/18.783/2019/LectureNotes8.pdf)
