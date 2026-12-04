# Why a fixed rational formula can split only finitely many products through a second cubic root

A single rational expression can turn a supplied cubic root into a factor-revealing second root for only **finitely many** products of two distinct primes other than three. For example, $(17+3r)/(3+r)$ does this at $86{,}881=283\times307$. Every product where this expression produces a mixed second root must divide $307\times283$. The result concerns splitting through two roots of $X^2+X+1$ that agree at exactly one prime. [Finite-support proof](../PrimeFactors/CubicRationalFormulaSupport.lean)

## Two integers determined by the formula

Take $s=(a+br)/(c+dr)\pmod N$ with integer coefficients fixed in advance and $\gcd(c+dr,N)=1$. Write $Q(x,y)=x^2-xy+y^2$ and set
$$
E=Q(a+d,b-c+d),\qquad F=Q(a+c-d,b+c).
$$
At a root $r$, the numerator minus $r$ times the denominator reduces to $(a+d)+(b-c+d)r$. Subtracting $r^2$ times the denominator gives $(a+c-d)+(b+c)r$. If either linear expression vanishes at a prime, multiplying it by its conjugate gives a norm divisible by that prime. The conjugate substitutes $r^2$ for $r$. If the roots agree at one prime and differ at the other, one prime therefore divides $E$ and the other divides $F$.

Both norms must then be positive. The integer norm vanishes only at $(0,0)$. When $E=0$, the formula returns $r$ wherever its denominator is invertible. When $F=0$, it returns $r^2$. Neither equality allows the required change at just one prime. Thus every successfully split $N$ divides the **same positive integer $EF$**, independently of the supplied root. A nonunit denominator changes the argument. For example, at $N=91$, $r=9$, the denominator $r-2=7$ already gives a factor. The cleared equation $-1-3r=s(r-2)$ holds both for $s=9$ and for the mixed root $s=74$, even though $E=0$. [Divisibility and zero-norm identities](../PrimeFactors/CubicRationalFormulaSupport.lean) · [Independent integer controls](../tests/test_cubic_rational_formula_support.py)

## Allowing the product as a variable

Consider a fixed ratio of two integer polynomials in $N$ and $r$, evaluated modulo $N$ with an invertible denominator. In each polynomial every term containing a positive power of $N$ vanishes. In the remaining polynomial in $r$, group the coefficients into sums $C_0,C_1,C_2$ by exponent modulo three. Because $r^3=1$ and $r^2=-1-r$, its value reduces to $(C_0-C_2)+(C_1-C_2)r$. Applying this to numerator and denominator yields four coefficients fixed across all products. Variable exponents, square roots, floors, input-dependent sums such as Fourier transforms, and branches that generate new expressions require separate arguments. [Support theorem for polynomials in the product and root](../PrimeFactors/CubicProductFormula.lean) · [Reduction at a cubic root](../PrimeFactors/CubicRootPolynomialHeight.lean)

At $N=86{,}881$, take $r=80{,}416$. The example above gives $s=32{,}217$. Both satisfy the cubic-root equation and $\gcd(N,s-r)=307$, $\gcd(N,s-r^2)=283$. Its fixed norms are $E=307$ and $F=283$. Adding $N(1+r^4)$ to the numerator and $N^3r^2$ to the denominator preserves the result. Ordinary Fermat factorization needs just its first midpoint, $295$, since $295^2-N=12^2$. On a different product, $101{,}617=307\times331$, the same rational formula at $r=79{,}802$ gives $s=10{,}420$ and the direct gcd is 307. The residue $s^2+s+1\equiv59{,}865\pmod N$ shows why this one-sided gcd falls outside the second-root condition. [Example and boundary checks](../tests/test_cubic_rational_formula_support.py)

## A fixed menu at 2,048 bits

Take distinct 1,024-bit primes uniformly, conditional on their product having 2,048 bits. Suppose a menu of at most $10^{12}$ formulas is fixed in advance, with each positive norm of a potentially successful formula strictly below $2^{5115}$. Each norm can have at most four distinct prime divisors at least $2^{1023}$, since five would already have product at least $2^{5115}$. Choosing one from each norm gives at most 16 unordered prime pairs per formula. The eligible population exceeds $2^{2046}/21{,}000{,}000$, so the fraction covered by the entire menu is **less than one in $2^{1977}$**. The user of the menu can choose which entries to try based on $N$, and the supplied root may also vary. Every success must still occur in the union of the fixed support sets. This bounds coverage for the stated recipes and split condition. [Finite-menu population proof](../PrimeFactors/CubicFormulaMenuPopulation.lean) · [Eligible-pair denominator](../PrimeFactors/ChebyshevPrimeSample.lean)
