# How long a recurrence does the Pascal unit mask need?

Write down a 1 for each entry of Pascal row $N-1$ that is coprime to $N$, a 0 for each remaining entry, and repeat that row periodically. For **any two distinct primes** $p<q$ with $N=pq$, the shortest exact linear recurrence over the rationals for this sequence has order **$N-p+1$**. Knowing the order would give $p$ by subtraction. On $791=7\cdot113$, the order is 785. Directly testing entry seven already gives the divisor 7. [Lean proof](../PrimeFactors/PascalMaskDenominator.lean) · [Integer controls](../tests/test_pascal_mask_denominator.py)

The order measures the longest delay in a fixed linear rule that works at every cyclic position. It differs from the number of arithmetic operations. For example, copying the value one entire period earlier always works and requires just one previous value. The theorem excludes an exact rational rule with a short delay window that would advance this particular sequence.

## Why the block pattern determines the order

Lucas’s congruence makes each decision constant on blocks of $p$ consecutive columns. In block $j$, the decision equals 1 precisely when $p$ does not divide the entry at column $j$ in row $q-1$. There are $q$ blocks. Both values occur, including when the primes differ greatly in size. [Block structure and first nonunit](how-a-count-of-pascal-columns-reveals-a-prime.md)

Let $S$ contain the block indices carrying a 1, set $P(Y)=\sum_{j\in S}Y^j$, and let $A(X)$ be the polynomial whose coefficients encode one full period. If $G_p(X)=1+X+\cdots+X^{p-1}$, the block structure gives

$$
A(X)=G_p(X)P(X^p),\qquad X^N-1=G_p(X)(X-1)\Phi_q(X^p).
$$

The rational polynomial $\Phi_q(Y)=1+Y+\cdots+Y^{q-1}$ is irreducible. If it divided $P$, the degree bound would force every coefficient of $P$ to have the same value. The mask has both a 0 and a 1. A Bézout identity for $P$ and $\Phi_q$ stays valid after substituting $X^p$ for $Y$. Also $P(1)=|S|>0$. Accordingly the common monic divisor of greatest degree is exactly $G_p(X)$. [Coprimality and polynomial factorization](../PrimeFactors/PascalMaskDenominator.lean)

Multiplication of polynomials modulo $X^N-1$ adds coefficients at positions taken modulo $N$. A polynomial $V(X)=\sum v_iX^i$ therefore gives a fixed cyclic relation $\sum_i v_i a_{k-i}=0$ at every position precisely when $X^N-1$ divides $A(X)V(X)$. The proof shows that the possible $V$ are exactly the multiples of $(X-1)\Phi_q(X^p)$. Its constant coefficient is $-1$, so it gives a forward rule of order $p(q-1)+1$. Every other nonzero relation has at least that degree. The derivation uses the whole period and characteristic zero. [Exact divisibility and least degree](../PrimeFactors/PascalMaskDenominator.lean)

For 791 the nine selected blocks are $0,7,14,49,56,63,98,105,112$. They account for 63 unit entries. Independent integer polynomial division on the 791 actual binomial coefficients gives the common divisor $1+X+\cdots+X^6$. The tests also check every nonconstant binary word of prime length through seven with block widths two and three. For two 1,024-bit primes the recurrence order exceeds $2^{2046}$ on a 2,048-bit input. Constructing the full mask by scanning it would already encounter the smaller prime through an individual gcd. [Direct computations and a composite-length counterexample](../tests/test_pascal_mask_denominator.py)
