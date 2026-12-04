# Reading a factor gap at one public frequency

One complex measurement can distinguish the exact gap between the primes of a balanced 2,048-bit product. An absolute error below $2^{-1033}$ suffices. The previous Gaussian-character reading at $s=1$ used the finer scale $8/N$, about $2^{-2045}$ at the upper end of this width. The open problem is obtaining the new measurement cheaply from the product. A direct calculation for $N=10{,}823$ uses 21,216 nonzero terms, while ordinary Fermat search reaches the factors in four steps. [Lean proof](../PrimeFactors/OppositeEulerBoundary.lean) · [Earlier Gaussian reading](what-the-gaussian-character-at-level-four-times-the-product-reveals.md)

## What the measurement contains

Write $N=pq$ with distinct odd primes and select a primitive real Dirichlet character $\chi$ of conductor $m$ with $\chi(N)=-1$. Label the prime with $\chi(p)=+1$ as $p$, irrespective of its size. Let $\eta$ be the character induced from $m$ to $mN$. Changing the level of its L-function introduces two Euler factors. Wherever the denominator is nonzero, the quotient is

$$
F(s)=\frac{L(s,\eta)}{L(s,\chi)}=(1-p^{-s})(1+q^{-s}).
$$

For $t=2\pi/\log N$, the two complex powers at $s=it$ are conjugates because their product is one. Set $x=(\log q-\log p)/2$. Then

$$
F(it)=2i\sin(tx),\qquad q-p=2\sqrt N\sinh x.
$$

The sign of the imaginary part identifies which side of $\sqrt N$ contains the plus-labeled prime on the balanced range. Lean proves the quotient identity and its nonzero denominator using Mathlib's classical functional equation and nonvanishing on the line of real part one. These steps hold unconditionally. [Pinned Mathlib change of level and functional equation](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean) · [Pinned nonvanishing theorem](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/LSeries/Nonvanishing.lean#L383-L398)

When the larger factor is at most twice the smaller, $|x|\le\log(2)/2$. For $0<t\le1$, Lean bounds the change in the absolute gap by $2\sqrt N/t$ times the change in the absolute imaginary reading. Thus two proposed even gaps cannot both fit a reading with absolute error below $t/(2\sqrt N)$. This threshold exceeds $2^{-1033}$ for every 2,048-bit $N$. Having the even gap $g$ gives the sum $\sqrt{g^2+4N}$ and hence both factors. Earlier work used a principal-character cosine at the fixed ordinate $t=1$. The opposite signs here give a sine at an ordinate which shrinks with input width. [Conditioning and full-width bound](../PrimeFactors/OppositeEulerBoundary.lean) · [Earlier boundary reading](reading-the-boundary.md)

The local slope of the signed imaginary part with respect to the signed arithmetic gap is $t\cos(tx)/(\sqrt N\cosh x)$. Even a large menu of frequencies in $|t|\le T$ has a related limitation. Keeping the local character labels fixed for each sample, moving from log half-gap $x$ to $y$ changes each complex sample by at most $2T|x-y|$. The coordinatewise midpoints are consistent with either gap under error $T|x-y|$. This bound concerns continuously varying gaps with the same labels and adversarial measurement error. It gives no counting bound on prime pairs that realize a given set of labels. [Simultaneous menu theorem](../PrimeFactors/OppositeEulerBoundary.lean)

## Choosing the character

When $N\equiv3\pmod4$, the standard odd character $\chi_4$ already has $\chi_4(N)=-1$. For $N\equiv1\pmod4$, take a prime $\ell$ with Jacobi symbol $(\ell/N)=-1$. Quadratic reciprocity gives $(N/\ell)=-1$ for odd $\ell$. Use the Legendre character modulo $\ell$ when $\ell\equiv3\pmod4$, and multiply it by $\chi_4$ when $\ell\equiv1\pmod4$. If $\ell=2$, the character of discriminant $-8$ suffices. Each choice gives an odd primitive character whose signs at the two factors are opposite. The choice can be checked using $N$ alone. [Project's earlier character selection](when-a-class-polynomial-has-repeated-roots.md)

Under Dirichlet GRH, Theorem 1.1(2) of Lamzouri, Li and Soundararajan bounds such a prime by $(\log N)^2$ for the project's full-width inputs. The finite transfer gives $\ell\le2{,}015{,}165$. Sutherland reports kernel checks of Dirichlet zero-location results in the pinned shorter GRH development. The local least-prime interface takes its finite analytic hypothesis explicitly. The bound controls the cost of choosing the character. It supplies neither an evaluated imprimitive L-value nor a precision guarantee for a numerical evaluation. [Least-prime theorem](https://arxiv.org/html/1309.3595v3#S1.SS1) · [Pinned shorter proof](https://github.com/lsernau/grh-lean/blob/72fead10/grh/GUIDE.md) · [Independent check of the shorter GRH proof](https://math.mit.edu/~drew/shortgrh/) · [Local finite transfer](../PrimeFactors/LeastPrimeBoundInterface.lean)

## What a direct evaluation costs

At zero the same Euler correction gives $F'(0)=2\log p$. For an odd primitive character the base value is nonzero, so $L'(0,\eta)=2L(0,\chi)\log p$. In the Gaussian case $L(0,\chi_4)=1/2$, and the derivative is exactly $\log p$. The Hurwitz decomposition of a Dirichlet L-function and the log-Gamma formula for the Hurwitz derivative at zero give the public expression

$$
L'(0,\eta)=\sum_{a=1}^{mN}\eta(a)\log\Gamma(a/(mN)).
$$

The constant from the Gamma formula drops out because the character sums to zero. The term from differentiating $(mN)^{-s}$ drops out because $L(0,\eta)=0$. This finite expression follows from the cited identities. Lean checks the Euler-factor derivative and its normalization. [Hurwitz decomposition](https://dlmf.nist.gov/25.15.E3) · [Special value at zero](https://dlmf.nist.gov/25.15.E10) · [Lerch's derivative formula](https://dlmf.nist.gov/25.11.E18)

The bounded experiment reads only $N$ to choose the character and to compute the quotient and the normalized derivative. It estimates the two L-values separately at $it$ using Euler–Maclaurin summation, and computes the derivative independently by summing log-Gamma values. On $N=10{,}823$ it checks the 43,291 positive indices below level 43,292. There are 21,216 nonzero induced terms. The measured imaginary part is $-0.370222020504$. Inverting the sine and rounding gives an even gap of 58. The normalized derivative is $4.91998092583$, agreeing with $\log137$. The actual primes are 79 and 137. Fermat checks the four midpoints from 105 through 108. This 14-bit measurement uses ordinary floating point and has independent expected values. [Reproducible experiment](../experiments/opposite_euler_boundary.py)

Run `python3 -m experiments.opposite_euler_boundary` to reproduce all six controls with Python's standard library. The direct evaluator walks a whole level $mN$, already more than $2^{2047}$ indices at full width. Even its very first index with a nontrivial gcd against $N$ yields a factor. The precision theorem concerns the quotient once measured. Efficient full-width evaluation from the public product remains open.
