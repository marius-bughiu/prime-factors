# Can a one-parameter curve family make Hasse zeros common?

The answer depends on how the parameter changes the curve. If its $j$-invariant is a nonconstant rational function of degree at most $d$ at both primes, a uniformly sampled good parameter has limited scope to favor supersingular curves. For a fixed product of two 1,024-bit primes, if at least half the parameters are admitted at each prime, the chance of a proper translated-grid gcd is **less than $d/2^{501}$**. A degree-six family therefore has success probability below $6/2^{501}$ under these conditions. A family with a constant $j$ can behave quite differently. [Finite fiber count](../PrimeFactors/CubicHasseParametricCurves.lean) · [Full-product probability and published analytic premises](../PrimeFactors/CubicHasseParametricCurvesPopulation.lean)

The miss count here concerns the gcd across all translated readings. At 5,429 the last nonzero difference of one Legendre curve reveals 89 from the same measurements. [Independent calculation](how-often-a-random-cubic-order-survives.md)

## What is uniform?

Suppose $N=pq$ with distinct primes $p,q>3$. The public input specifies the family. Choose one residue $t\bmod N$ uniformly subject to both of its reductions being admitted. The rules for admissibility may exclude singular curves, poles of a presentation, or additional parameter values separately at each prime. Write $G_p$ for the number of admitted parameters at $p$ and $H_p$ for the number whose Hasse invariant vanishes. Define $G_q,H_q$ in the same way. CRT gives exactly $G_pG_q$ choices, of which
$$
H_p(G_q-H_q)+(G_p-H_p)H_q
$$
vanish at exactly one prime. Repeated parameters giving isomorphic curves retain their individual weights. At each prime the Hasse invariant is the coefficient of $X^{p-1}$ in $(X^3+a(t)X+b(t))^{(p-1)/2}$. For balanced primes and good reductions, vanishing at exactly one prime is equivalent to a proper gcd on the full translated grid. [CRT calculation](../PrimeFactors/CubicHasseParametricCurvesPopulation.lean) · [Content criterion](../PrimeFactors/CubicHasseRandomCurvesContent.lean)

Write the normalized label as $j(t)/1728=f(t)/g(t)$ with $g(t)\ne0$ on the admitted set, and let $d_p=\max(\deg f,\deg g)$ in the residue field. A label $z$ is reached only at roots of $f-zg$. If the map is nonconstant as a rational function, this polynomial is nonzero and has at most $d_p$ roots. Hence $H_p\le d_p s_p$, with $s_p$ the number of supersingular labels in $\mathbb F_p$. Canceling a common polynomial before taking degrees may sharpen this bound. For a polynomial family $y^2=x^3+A(t)x+B(t)$ a ready-made presentation uses $f=4A^3$, $g=4A^3+27B^2$. If this denominator is a nonzero polynomial, excluding just its zeros gives $G_p\ge p-\deg g$. A restricted set of parameters can instead use its actual $G_p$. [Family construction, degree and domain bounds](../PrimeFactors/CubicHasseParametricCurves.lean)

The two-prime chance is at most $d_ps_p/G_p+d_qs_q/G_q$. In particular, if $G_p\ge p/2$, its first term is at most $2d_p s_p/p$. The published prime-field class-number estimates used previously give $s_p/p<210/\sqrt p$ for a 1,024-bit prime. Combining the bounds gives the stated $d/2^{501}$ ceiling. They apply pointwise to each admissible input, even if the public input influenced the choice of family, provided its resulting presentation satisfies the degree and domain hypotheses and the parameter is sampled as specified. Deliberately weighting certain parameter values changes the distribution. [Class-number inputs and constants](how-often-a-random-short-curve-separates-two-primes.md)

## A public test for collapse at one prime

Starting with integer coefficient lists $f_i,g_i$, form the integer
$$
C=\gcd_{i<j}|f_i g_j-f_j g_i|.
$$
Use zero for the gcd of an all-zero set. At a prime $p$, $p\mid C$ exactly when the two coefficient vectors have rank at most one modulo $p$. If the denominator polynomial survives reduction, this says $f=zg$ as polynomials for a scalar $z$. One nonzero denominator coefficient determines $z$, and the remaining minors verify the same scalar everywhere. The denominator's own coefficient gcd identifies primes where it vanishes identically. Thus $\gcd(N,C)$ tests the two local ranks before any translated coefficient is requested. A proper gcd identifies the prime of collapse. A value of $N$ means both reductions have rank at most one, allowing different constant labels or a zero denominator. Computing all minors needs at most $\binom{d+1}{2}$ integer determinants and gcd updates for degree-$d$ coefficient lists. [Minor-content equivalence](../PrimeFactors/CubicHasseParametricCurvesMinors.lean) · [Denominator test and agreement on the admitted parameters](../PrimeFactors/CubicHasseParametricCurvesScreen.lean)

If more than $d_p$ parameters are admitted, observing one constant label throughout that domain forces polynomial collapse. The size condition matters. The polynomial $t^7-t$ has zero value at every point of $\mathbb F_7$ and independent coefficient vector from the constant denominator $1$. A genuine constant-$j$ family, including smooth rational twists, has identical local vanishing status at every admitted parameter. [Constant-label theorem](../PrimeFactors/CubicHasseParametricCurves.lean) · [Finite-function control](../tests/test_cubic_hasse_parametric_curves.py)

For example, $y^2=x^3+x+5t$ has normalized label $4/(4+675t^2)$. The minor content is $2700$, giving $\gcd(35,2700)=5$. All five parameters at 5 are good and ordinary. At 7, five parameters are good and one is supersingular. Over the product exactly five of 25 good parameters distinguish the primes. Here the coefficients of the presentation already exhibit the exceptional prime. [Direct coefficient and parameter enumeration](../tests/test_cubic_hasse_parametric_curves.py)

## A modular family that always misses some products

The Legendre family $y^2=x(x-1)(x-t)$, with $t\ne0,1$, has normalized label
$$
\frac{4(t^2-t+1)^3}{27t^2(t-1)^2}.
$$
The integral short cubic used in the proof has roots $-1-t,2-t,2t-1$. Substituting $u=3x-(1+t)$ makes this cubic equal to $27x(x-1)(x-t)$. The factor 27 can change the sign of a local trace and preserves its vanishing. [Short presentation, degree, and both-prime exclusion](../PrimeFactors/CubicHasseParametricCurvesLegendre.lean)

Every member has three distinct rational roots. At any prime $p\equiv1\bmod4$, this excludes supersingularity for every good $t$. In fact, for any three distinct roots $a,b,c$ in this characteristic, the character sum of the monic cubic $(x-a)(x-b)(x-c)$ is $2\bmod4$ and has absolute value less than $p$. It cannot vanish modulo $p$. One can see the congruence by expanding a product of three signs modulo four. Outside the roots, the product equals the sum of the signs minus two modulo four. Each individual translated quadratic character sums to zero over the field. The removed terms come in opposite-difference pairs with equal signs because $-1$ is a square. [Split-cubic character and Hasse theorem](../PrimeFactors/CubicHasseParametricCurvesSplit.lean)

Auer and Top give the exact positive count as well. For $p>3$ congruent to $3\bmod4$, precisely $3h(\mathbb Q(\sqrt{-p}))$ of the $p-2$ good Legendre parameters are supersingular. This is a cited class-number result. The finite controls compare it against direct character sums and roots of the Deuring polynomial. At $269\cdot509$, both primes are $1\bmod4$, so the entire family misses. The short curve $y^2=x^3+x+5$ distinguishes this same pair. The repository's earlier Legendre extension-trace result used a different observable for which a **nonzero** local trace was sufficient. [Auer–Top, Proposition 3.2](https://pure.rug.nl/ws/portalfiles/portal/14410242/2002JNumberThAuer.pdf#page=7) · [Earlier extension observable](quadratic-extension-trace.md) · [Distinguishing short curve](../PrimeFactors/CubicHasseRandomCurvesControl.lean)

The probability calculation assumes the translated readings are supplied. A direct acquisition for each chosen curve still takes approximately $\sqrt{N/3}$ shifts, each with a coefficient at exponent $(N-1)/2$. The results constrain low-degree rational parameterizations under uniform sampling, including such modular families. Positive-genus parameter spaces, nonuniform choices, and other observables require their own analysis. [Translated-grid size and cost](which-primes-divide-every-translated-cubic-reading.md)
