# Which first endings pass two short relations?

At a fixed prime width, two supplied independent short relations can confine a normalized comparison to two points. The first ending of the original comparison also passes an explicit polynomial test. For a fixed nonzero public product, **at most four first endings survive a nonzero quartic**. If the projection instead selects a linear equation, at most two nonzero endings survive. Both the choice of equation and its coefficients come from the supplied relations. [Isolated points](when-two-short-relations-isolate-a-grid-shape.md) · [Raw constraints and root counts](../PrimeFactors/BilinearProductProjection.lean)

## Deriving the test

Let the supplied residue pairs be $(a,b)$ and $(c,e)$, with $ab=ce=n\ne0$ in the prime field. Put $x=c/a$, $y=e/a$ and $z=xy=n/a^2$. Write the relations as $f_0+f_1z+f_2x+f_3y=0$ and $g_0+g_1z+g_2x+g_3y=0$. For odd integer coefficients and an odd prime, take the half-minors $m_{ij}=(f_i g_j-f_j g_i)/2$. Define

$$
m=m_{23},\qquad X(z)=m_{30}+m_{31}z,\qquad Y(z)=m_{02}+m_{12}z.
$$

Eliminating $y$ in the first equation and $x$ in the second gives $mx=X(z)$ and $my=Y(z)$. When $m\ne0$, every root of $Q(z)=X(z)Y(z)-m^2z$ gives precisely one ordered solution, $(X(z)/m,Y(z)/m)$. If $Q$ is identically zero, the two rows share an entire coordinate line. An isolated witness pair excludes this case. When $m=0$, both $X(z)$ and $Y(z)$ vanish at every solution. Independence at an actual solution guarantees that at least one of these two linear polynomials has a nonzero coefficient. Choose $X$ if possible, otherwise $Y$. [Cramer's rule, degeneracies and selection](../PrimeFactors/BilinearProductProjection.lean)

Write the chosen constraint as $C_0+C_1z+C_2z^2=0$. The unknown ordinary first ending must satisfy

$$
 C_0a^4+C_1na^2+C_2n^2=0.
$$

Equivalently, $u=a^2/n$ satisfies $C_0u^2+C_1u+C_2=0$. In a linear case $C_2=0$, removing the nonzero factor $u$ leaves $C_0u+C_1=0$. The integer coefficients in the quadratic case have absolute values at most $R^4,3R^4,R^4$ when every row coefficient has absolute value at most $R$. For $R=25$ these bounds are $390{,}625$, $1{,}171{,}875$ and $390{,}625$. Each linear coefficient has absolute value at most $R^2$, which is $625$ at radius 25. Reduction modulo the public prime precedes the choice between the three formulas. [Integer heights and reduction](../PrimeFactors/ShortOddProductProjection.lean)

## The singular case needs a square test

Suppose $m=0$, $f_2f_3\ne0$ and $z\ne0$. Given a raw ending $a$ and product $n$, form $z=n/a^2$. The two relations have a solution at this product exactly when $X(z)=0$ and $(f_0+f_1z)^2-4f_2f_3z$ is a square in the field, including zero. Indeed $x$ must solve $f_2x^2+(f_0+f_1z)x+f_3z=0$, after which $y=z/x$. If all row coefficients are odd integers of height $R$ and the odd prime exceeds $R$, the hypothesis on $f_2,f_3$ follows automatically. [Exact feasibility test](../PrimeFactors/BilinearProductSlices.lean)

Over the field of 29 elements, take $n=1$. The rows $(1,-3,-3,-3)$ and $(1,-3,1,3)$ give $Q(z)=-6+27z-54z^2$. The two possible products are $28$ and $16$. **The four first endings are $7,12,17,22$**, so the quartic bound is sharp for a supplied pair of relations. In contrast, the rows $(1,3,1,1)$ and $(-3,-1,-1,-1)$ have $m=0$ and $X(z)=-1+z$. The putative endings $1,28$ both give $z=1$. The remaining discriminant is $12$, a nonsquare modulo 29, and neither ending is feasible. [Independent finite replay](../tests/test_bilinear_product_projection.py)

For every prime width above 1,250, an inequivalent rival matching the whole first-third word forces the true first ending onto at least one of these polynomials from the degree-25 frequency menu. The catalog depends only on the width. It discards polynomials whose coefficients all reduce to zero. There are $26^4=456{,}976$ signed input rows. The direct catalog construction considers $26^8=208{,}827{,}064{,}576$ ordered pairs before discarding duplicates. This is a finite description, and its size matters if one proposes to enumerate it. [First-third coverage and bounded catalog](../PrimeFactors/OddGridFirstThirdQuartics.lean)

For one supplied pair of rows, testing a given nonzero ending uses a bounded number of field operations and, in the singular case, one square decision. Listing the endings for a nonzero quadratic can use one quadratic solve in $z$ and up to two square-root solves for $a^2=n/z$. For a menu with $m$ rows one can form the equations for all $\binom m2$ pairs. A root certifies compatibility with the chosen algebraic relations under the stated tests. A collision of the actual parity readings would also have to satisfy the original reading equations. [Menu coverage](../PrimeFactors/BilinearProductProjection.lean) · [Full parity question](searching-the-balanced-interval.md)
