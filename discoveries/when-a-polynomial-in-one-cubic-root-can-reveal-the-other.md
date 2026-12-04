# When a polynomial in one cubic root can reveal the other

For the constructed product $121{,}477=331\times367$, the coefficients $a=21$ and $b=12$ give two integers whose gcds with the product recover both primes. The example was chosen with the two integers equal to the primes. Ordinary Fermat factorization also splits it on the **first midpoint**, since $349^2-121477=18^2$. [Independent control](../tests/test_affine_cubic_root_norms.py)

## What the coefficients contain

Let $N=pq$ for distinct primes other than three. Suppose $r$ and $s=a+br$ both solve $X^2+X+1=0\pmod N$. At each prime $s$ must equal either $r$ or $r^2$. Set $Q(x,y)=x^2-xy+y^2$ and form
$$
E=Q(a,b-1),\qquad F=Q(a+1,b+1)=E+3b.
$$
If $s=r$ at a prime, that prime divides $E$, because $(a+(b-1)r)(a+(b-1)r^2)=E$ there. If $s=r^2$, the prime divides $F$ by the same calculation with $s-r^2=(a+1)+(b+1)r$. When $\gcd(3b,N)=1$, the prime cannot divide both. Thus whenever the two primes give opposite choices, $\gcd(E,N)$ and $\gcd(F,N)$ return the two factors. Both computations use only $a,b,N$. Obtaining coefficients that give these opposite choices is the additional information the formula requires. [Affine norm classification](../PrimeFactors/AffineCubicRootNorms.lean) · [Local choice between the two roots](../PrimeFactors/CubicBaseAgreement.lean)

In the constructed example, $r=2285$ and $s=27441$ verify the root equations. They agree modulo 331, while $s=r^2$ modulo 367. The coefficient calculation gives $E=331$ and $F=367$, with $F-E=36=3b$.

A nonunit slope has two cases. If $1<\gcd(b,N)<N$, the slope itself gives a factor. If $N\mid b$, the output is constant modulo $N$ and both coefficient gcds equal $N$. Conversely, for $N$ coprime to three and a transformed output satisfying the root equation, two whole-product gcds imply $N\mid b$. For example, at $N=91$ and $r=9$, the formulas $1-2r$, $11+7r$, and the constant $-17$ all give 74 modulo 91. Their coefficient gcd pairs are $(13,7)$, $(91,7)$, and $(91,91)$. Directly comparing 74 with $r$ and $r^2$ gives $(13,7)$ in every case. [Branch proof](../PrimeFactors/AffineCubicRootNorms.lean) · [Controls](../tests/test_affine_cubic_root_norms.py)

## How large must a polynomial be?

For any integer polynomial $P(X)=\sum c_iX^i$, let $C_j$ be the sum of coefficients with $i\equiv j\pmod3$. Because $r^3=1$ and $r^2=-r-1$ modulo $N$, its exact reduction is
$$
P(r)\equiv a+br,\qquad a=C_0-C_2,\quad b=C_1-C_2\pmod N.
$$
Compute $H=\max(|a|,|b|)$ using these signed integer sums and let $L=\sum_i|c_i|$. If $\gcd(P(r)-r,N)$ is proper, then one prime divides the positive integer $E$, giving
$$
\min(p,q)\le E\le\min\bigl(3H^2+3H+1,\ (L+1)^2\bigr).
$$
This implication only requires the reference $r$ to solve the root equation. It also covers a polynomial output that happens to give a proper gcd without being another root. For two 1,024-bit primes the bound forces **$H>2^{510}$ and $L>2^{511}$**. These quantities measure coefficient magnitudes. A single coefficient $2^{512}$ has a 513-bit representation, and a monomial of arbitrarily high degree still has coefficient mass one. Runtime depends on how the polynomial is obtained and represented. [Polynomial reduction and size bounds](../PrimeFactors/CubicRootPolynomialHeight.lean) · [Independent high-degree and signed-coefficient checks](../tests/test_affine_cubic_root_norms.py)
