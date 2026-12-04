# How often can clipping the radix discriminant help?

Choose two distinct 1,024-bit primes uniformly and condition on their product having 2,048 bits. **Fewer than one pair in $2^{484}$ has a prime dividing the clipped candidate at any binary radix with positive high coefficient.** This includes trying every eligible radix on the same product. The count addresses negative discriminants, for which subtraction in the natural numbers gives zero inside the square root. [Population theorem](../PrimeFactors/ClippedRadixPopulation.lean) · [Clipping identity](../PrimeFactors/ClippedRadixCarry.lean)

Write $X=2^{1023}$, $B=2^k$, and $N=pq=A B^2+S B+L$, where $S,L<B$. A negative discriminant turns the candidate into $t=A B+\lfloor S/2\rfloor$. Suppose $p$ divides $t$. The positive high coefficient implies $B\le X\le p$. With $q=cB+d$, the pointwise theorem gives $t=pc$. Two facts then control the count.

1. The clipped candidate satisfies $tB\le pq<(t+B)B$. Substituting $t=pc$ gives $pd<B^2$. The odd prime $q$ has $d\ge1$, so $k\ge512$. The largest possible width is $k=1023$.
2. With $p,c,B$ fixed, the unknown high coefficient must be $A=\lfloor pc/B\rfloor$. The remaining inequalities are $pcB\le pd+AB^2<pcB+2B$. Because $p\ge B$, two feasible integer remainders can differ by at most one. Since $B$ is even and $q$ odd, at most **one** companion $q$ is possible.

For width $k$ there are at most $2^{1024-k}$ choices for $c$. Summing these over the widths costs fewer than $2^{513}$ choices. There are $X$ integers in the range from which $p$ is drawn. Allowing either prime to be the divisor therefore bounds the number of sorted eligible pairs by $2X\cdot2^{513}=2^{1537}$. The independently proved lower bound on the number of eligible pairs gives the stated probability. [Prime population bound](../PrimeFactors/ChebyshevPrimeSample.lean)

At 10 bits, the independent census finds seven successes among 1,718 eligible pairs. Three occur at $k=6$, three at $k=7$, and one at $k=8$. One example is $577\times983$ at $B=64$. The digits are $A=138,S=30,L=23$, and $t=8847=9\times983$. This example illustrates a successful clipped case on a small input. [Exhaustive control](../tests/test_clipped_radix_population.py)
