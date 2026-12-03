# How often does a random short curve separate two primes?

A curve that distinguishes the two primes exists for every product of distinct primes greater than three. For example, the nine rational complex multiplication (CM) fields all miss $269\cdot509$, yet $y^2=x^3+x+5$ distinguishes its primes. At full size, random selection is a poor way to find such a curve. For **each fixed 2,048-bit product of two 1,024-bit primes**, a uniformly chosen smooth coefficient pair has probability **less than $2^{-503}$** of distinguishing them. The probability is over the curve coefficients. The bound also applies when the public product belongs to the class all nine CM fields miss. [Nine-field control](which-rational-cm-curves-distinguish-two-primes.md) · [Full-width bound and its published premises](../PrimeFactors/CubicHasseRandomCurvesBounds.lean)

A second use of the same readings has a different success rate. At 91, taking their last nonzero difference reveals a prime on 6,480 of 6,552 curves, including many curves with ordinary reduction at both primes. [Comparison and full-width result](how-often-a-random-cubic-order-survives.md)

## What is sampled?

Write $N=pq$. Choose $a,b$ uniformly modulo $N$, conditioned on $\gcd(4a^3+27b^2,N)=1$. This is the smoothness condition for $y^2=x^3+ax+b$ at both primes. At a prime $p$, define $h=(p-1)/2$ and take the coefficient of $X^{p-1}$ in $(X^3+aX+b)^h$ modulo $p$. Vanishing of this Hasse invariant characterizes a supersingular curve. Let $s_p$ count the supersingular $j$-values **in the prime field**. The exact chance of vanishing at just one of the two primes is

$$
P=\frac{s_p(q-s_q)+(p-s_p)s_q}{pq}.
$$

Lean proves this identity using finite sets of raw coefficient pairs and the Chinese remainder theorem. The denominator before cancellation is $(p-1)(q-1)pq$. [Exact coefficient count and probability](../PrimeFactors/CubicHasseRandomCurvesPopulation.lean) · [Finotti, Theorem 2.1, on the Hasse criterion](https://luisfinotti.org/math/papers/sspol.pdf#page=3)

Every $j$-value occupies exactly $p-1$ pairs. For $z=j/1728$ different from 0 and 1, write $c=27z/(4(1-z))$. The pairs are precisely $(cu^2,cu^3)$ for $u\ne0$, recovered from the pair as $u=b/a$. At $j=0$ the pairs are $(0,u)$, and at $j=1728$ they are $(u,0)$. This also accounts for twists. Under the isomorphism action $(a,b)\mapsto(v^4a,v^6b)$, each generic label has two rational isomorphism classes. The special labels have $\gcd(6,p-1)$ and $\gcd(4,p-1)$ classes respectively. If there are $g$ classes at a label, each has $(p-1)/g$ coefficient pairs. The finite proof uses the complete fiber directly. [Explicit coordinates and invariance of vanishing](../PrimeFactors/CubicHasseRandomCurves.lean) · [Small-field twist checks](../tests/test_cubic_hasse_random_curves.py)

## Why existence and probability differ

Lean proves that there is an ordinary label for every $p>3$. On the representative $(u,u)$, expanding the central coefficient and dividing out $u^{\lceil h/3\rceil}$ gives a nonzero polynomial of degree $\lfloor h/2\rfloor-\lceil h/3\rceil$. Each nonspecial supersingular label gives a different root. Including both special labels gives an upper bound smaller than $p$. Deuring’s count also gives a supersingular label for every $p>3$. Combine a supersingular label at $p$ with an ordinary label at $q$ by CRT to get a distinguishing curve. The existence proof uses the two local fields. [Finite polynomial degree and ordinary existence](../PrimeFactors/CubicHasseRandomCurvesOrdinary.lean) · [CRT existence theorem](../PrimeFactors/CubicHasseRandomCurvesBounds.lean)

The total number of supersingular labels over the algebraic closure is about $p/12$, and all of them lie in $\mathbb F_{p^2}$. Sampling coefficients modulo $p$ reaches only labels in $\mathbb F_p$. Deuring's formula for this second count uses the field class number $H$ of $\mathbb Q(\sqrt{-p})$. [Kaneko–Zagier, §2, equation (7) and §10](https://www2.math.kyushu-u.ac.jp/~mkaneko/papers/17Atkin.pdf#page=6) · [Morton, prime-field count on p. 6](https://arxiv.org/pdf/2002.04134#page=6)

| Prime | Absolute field discriminant $d$ | $s_p$ |
| --- | ---: | ---: |
| $p\equiv1\bmod4$ | $4p$ | $H/2$ |
| $p\equiv3\bmod8$ | $p$ | $2H$ |
| $p\equiv7\bmod8$ | $p$ | $H$ |

For these fields the class-number formula is $\pi H=\sqrt d\,L(1,\chi_{-d})$. Johnston, Ramaré and Trudgian proved $L(1,\chi)\le(9/20)\log d$ for odd primitive quadratic characters of conductor $d\ge5\cdot10^{50}$. At a 1,024-bit prime this gives $s_p<210\sqrt p$. Writing $R=2^{512}$, $x=\sqrt p$, $y=\sqrt q$, full product width gives $xy\ge0.7R^2$ and $x,y\le R$. Expanding $(R-x)(R-y)\ge0$ yields $P<210/x+210/y\le510/R<2^{-503}$. The Lean theorem takes the three classical formulas as explicit premises and proves the finite-width arithmetic. The published estimate is unconditional. [Class-number formula, equation (10.1)](https://math.mit.edu/~drew/sutherland-phd.pdf#page=155) · [Published Theorem 2](https://link.springer.com/article/10.1007/s40993-023-00476-4#Sec1) · [Lean assumptions, constants and proof](../PrimeFactors/CubicHasseRandomCurvesBounds.lean)

For $m$ independent uniform good models, the chance of any success is $1-(1-P)^m$. Even $2^{64}$ such draws have success probability below $2^{-439}$. The same upper bound follows by the union bound whenever each draw has the specified uniform marginal. These bounds concern random selection. The nine CM choices, for example, deliberately exploit information in the product. [Repeated-draw bound](../PrimeFactors/CubicHasseRandomCurvesBounds.lean) · [Public CM selection](which-rational-cm-curves-distinguish-two-primes.md)

## A control and its acquisition cost

At $p=269,q=509$, a finite count gives $s_p=11,s_q=15$. Exactly $1,266,683,776$ of $18,640,972,624$ good pairs distinguish the primes, or $9304/136921$, about 6.80%. Direct point counting for $y^2=x^3+x+5$ gives Frobenius traces $0,10$. Lean checks the corresponding local coefficients directly and proves that the prescribed translated grid has gcd $269$, for every starting shift. The test independently checks both counts through quadratic characters, and compares the prime-field counts with reduced positive quadratic forms. [Checked example](../PrimeFactors/CubicHasseRandomCurvesControl.lean) · [Independent finite controls](../tests/test_cubic_hasse_random_curves.py)

For distinct primes within a factor of two, the public coefficient at a shift $c$ is $[X^{N-1}]((X+c)^3+a(X+c)+b)^{(N-1)/2}$. The proved grid takes consecutive shifts from a chosen start through start $+J$, where $J=\lfloor(\sqrt{48N+1}-5)/12\rfloor$. Its gcd with $N$ equals a proper factor exactly in the counted event. The example uses $J+1=214$ shifts in the grid definition. The proof certifies its value from the local coefficients. A literal acquisition uses about $\sqrt{N/3}$ shifts per curve, each involving an exponent near $N/2$. The random-curve bound holds even if those readings are supplied at zero cost. [Link to the exact grid](../PrimeFactors/CubicHasseRandomCurvesContent.lean) · [Original content and grid proof](which-primes-divide-every-translated-cubic-reading.md)

At $1,591=37\cdot43$, the rational supersingular counts are one and two. Exactly 113 of the 1,591 equally weighted pairs of local curve labels distinguish the factors. For $X^3+X+5$ the two Hasse residues are 0 and 7. [Independent point counts and coefficient checks](../tests/test_cubic_hasse_random_curves.py)
