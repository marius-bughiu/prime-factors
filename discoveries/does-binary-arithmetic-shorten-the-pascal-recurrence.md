# Does binary arithmetic shorten the Pascal recurrence?

Switching from rational to binary arithmetic can shorten the exact recurrence for the Pascal unit decisions by **at most one position**. For two equal-width distinct primes $p<q$ with product $N$, the binary order is exactly $N-p$. At $2041=13\cdot157$, where the primes have different widths, binary arithmetic gives order 2029, the same as the rational order. Arithmetic modulo 13 gives order 2028. An ordinary gcd with Pascal column 13 already finds 13 on this deliberately selected example. [Lean theorem](../PrimeFactors/PascalMaskCharacteristics.lean) · [Direct polynomial checks](../tests/test_pascal_mask_characteristics.py)

The input word is a period of $N$ entries. Each entry is 1 if $\binom{N-1}{k}$ is coprime to $N$, and 0 otherwise. Its shortest cyclic linear recurrence uses a fixed linear rule at every position, with arithmetic in a specified field. The order measures its longest delay. If the order $d$ is supplied, the two candidate values for the smaller factor are $N-d$ and $N+1-d$. With an odd input, precisely one is odd. Determining the order from the product alone remains the expensive step. [Rational order and interpretation](how-long-a-recurrence-the-pascal-unit-mask-needs.md)

Write $q-1$ in base $p$ with digits $d_i$ and put $M=\prod_i(d_i+1)$. In characteristic zero the order is $N-p+1$. In a field of prime characteristic $\ell$, it is

$$
\begin{cases}
N-p & \ell\mid M,\\
N-p+1 & \ell\nmid M.
\end{cases}
$$

This includes $\ell=p$ and $\ell=q$, where reducing the period polynomial can introduce repeated roots. In characteristic $q$ the order always takes the larger value since each $d_i+1\le p<q$. For $p<q<2p$, the two digits of $q-1$ give $M=2(q-p)$, so the binary order always takes the smaller value. [Orders over all fields](../PrimeFactors/PascalMaskCharacteristics.lean) · [Divisibility with repeated roots](../PrimeFactors/PascalFieldDenominator.lean)

## Why only one position can be saved

The entries occur in blocks of $p$. Let $P(Y)$ be the zero-one indicator polynomial of the live blocks. Lucas's theorem allows each digit of a surviving column index to vary independently from zero through $d_i$. With $G_m(Y)=1+Y+\cdots+Y^{m-1}$, this gives

$$
P(Y)=\prod_i G_{d_i+1}(Y^{p^i}),\qquad P(1)=M.
$$

Every factor on the right has an inverse modulo $\Phi_q(Y)$ even in **integer** polynomials. To see the arithmetic behind this identity, take $a$ coprime to $q$ and choose $u$ with $au\equiv1\pmod q$. Multiplying $G_a(Y)$ by $G_u(Y^a)$ gives $G_{au}(Y)$, which is 1 modulo $\Phi_q(Y)$. The same argument applies to the geometric factors at the powers of $Y$ in the digit product. [Lucas factorization](../PrimeFactors/PascalLucasBlockProduct.lean) · [Integral Bézout identity](../PrimeFactors/PascalCyclotomicUnits.lean)

After cancelling the common block factor $G_p(X)$ from the period polynomial and mask, the denominator is $(X-1)\Phi_q(X^p)$. The integral inverse prevents any part of $\Phi_q(X^p)$ from cancelling over any field. The remaining linear factor cancels exactly when $P(1)$ vanishes in that field. This property uses the actual Pascal blocks. A different seven-block binary word with live blocks $0,1,3$ and width three has order 19 modulo five and order 10 modulo two. [Proof and contrasting finite control](../tests/test_pascal_mask_characteristics.py)

At 2041 the digits of 156 in base 13 are 0 and 12, giving $M=13$. Independent tests constructed the mask from the actual binomial coefficients and computed the order by polynomial division. They also scanned all balanced pairs of distinct odd primes through 31 and checked fields whose characteristic divides the period itself. The recurrence spans more than $2^{2046}$ positions on the target 2,048-bit products. The theorem quantifies what changing coefficient arithmetic can save. [Independent tests](../tests/test_pascal_mask_characteristics.py)
