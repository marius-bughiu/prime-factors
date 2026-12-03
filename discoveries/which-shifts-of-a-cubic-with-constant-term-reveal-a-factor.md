# Which shifts of a cubic with constant term reveal a factor?

At the selected product **527**, one calculation gives **289** modulo 527, and their greatest common divisor is **17**. The calculation uses the coefficient of $X^{526}$ in $((X+1)^3+1)^{263}$. Replacing the shift 1 by 0 gives zero. Among the 31 possible shifts modulo 31, exactly 30 reveal 17. Each lifts to 17 distinct choices modulo 527. [Direct coefficient checks](../tests/test_cubic_hasse_sextic.py)

## What the public coefficient measures

For an odd input $n$, put $h=(n-1)/2$. For any integer polynomial $F$ of degree at most three, set

$$H_n(t)=[X^{2h}]F(X+t)^h.$$

At a prime $p$, its reduction is constant in $t$. This constant is the negative of $\sum_{x\bmod p}\chi_p(F(x))$ modulo $p$, where $\chi_p$ is the quadratic character. For a smooth cubic it is the Hasse invariant of $y^2=F(x)$. The sign convention makes it equal to the elliptic trace modulo $p$. At a product of distinct odd primes the integer values satisfy $H_{pq}(t)\equiv H_p(t)H_q(t)\pmod {pq}$. Thus at $q$ we see the product of its own constant and the other prime's translated coefficient evaluated in the field modulo $q$. [Prime and product identities](../PrimeFactors/CubicHasseCoefficient.lean) · [Character sum proof](../PrimeFactors/CubicHasseCharacter.lean) · [Harvey and Sutherland on Hasse–Witt coefficients](https://arxiv.org/abs/1402.3246)

There is also an identity before substituting a value for the shift. Over the field modulo $p$, the public polynomial satisfies $H_{pq}(T)=H_p(0)H_q(T)^p$. The $p$th power multiplies every exponent by $p$. Evaluating at an element of the prime field then recovers the preceding congruence. [Formal polynomial identity](../PrimeFactors/CubicHasseFrobenius.lean)

For $F(X)=X^3+b$ and $b$ coprime to the product, the constant at a prime above three vanishes exactly when the prime is 2 modulo 3. Suppose both primes are within a factor of two of each other. At shift zero the two primes always agree on divisibility, regardless of $b$. Now suppose $p\equiv2\pmod3$, $q\equiv1\pmod3$. Every shift has $p\mid H_{pq}(t)$. Modulo $q$, the first nonzero term of the **prime-index** translation polynomial $H_p(t)$ is quadratic. Its degree bounds how often it can vanish. At least one third of all public shifts modulo $pq$ give gcd exactly $p$, rising to at least two thirds if $p<q$. The input itself identifies this mixed case for products coprime to six by $N\equiv5\pmod6$. It does not identify which prime is 2 modulo 3. [Local coefficient and quadratic term](../PrimeFactors/CubicHasseSextic.lean) · [Gcd criterion](../PrimeFactors/CubicHasseSeparation.lean) · [Counts over public shifts](../PrimeFactors/CubicHasseSexticCounts.lean)

At $209=11\cdot19$ and $b=1$, the partner polynomial modulo 19 is $t^2(t^3+7)$. Four residues give zero. On the other 15 residues the public gcd is 11, for a total of 165 out of 209 shifts. At $t=1$ the remainder is 121. [Kernel-checked partner polynomial](../PrimeFactors/CubicHasseSexticCounts.lean) · [Worked examples](../tests/test_cubic_hasse_sextic.py)

## What it costs to acquire one reading

Expanding $((X+t)^3+b)^h$ first in $b$ and then in $X$ gives

$$H_N(t)=\sum_{k=\lceil2h/3\rceil}^{h}\binom hk\binom{3k}{2h}b^{h-k}t^{3k-2h}.$$

At $b=t=1$ each displayed summand is positive as an integer. For $N\equiv5\pmod6$ there are exactly $(N+1)/6$ of them. A 2,048-bit input therefore has more than $2^{2044}$ terms in this direct expansion. The success fraction measures how often an acquired value exposes the factor. A shortcut for obtaining the value would need its own cost analysis. The earlier calculation with $X^3-X$ uses different prime classes, modulo four. [Length bound](../PrimeFactors/CubicHasseSexticCounts.lean) · [Comparison with the translated $X^3-X$ family](which-translated-coefficients-reveal-a-prime.md)
