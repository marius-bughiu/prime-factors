# How many Jacobi terms survive the sum-bit mask?

At denominator 64, the four prefixes ending at 1, 7, 9 and 15 already illustrate the cost. Take the product $N=65=5\cdot13$. Adding the prefixes modulo two cancels every repeated index. The indices 2 through 7 and 10 through 15 survive, 12 in all. Selecting the sibling endpoints 1, 9, 17 and 25 leaves 16 indices. Lean checks both counts. [Verified examples and support theorem](../PrimeFactors/PlusGridMaskTermCost.lean)

The same issue arises when an affine combination of Jacobi-prefix parities represents the natural prime-sum bit on an entire public product class. The sibling theorem requires such a combination to use exactly one numerator from each sibling pair. At width $L=32K$, with $K>0$, **every mask with this property leaves at least $K\lfloor 6N/L\rfloor$ indexed terms** after cancelling repetitions. Its support size exceeds $3N/16-K$. At width 128 and $N\ge 2^{2047}$, this is more than $3\cdot 2^{2043}-4$ sites. [Application to the highest signed-sum bit](../PrimeFactors/NaturalSumLiteralSupport.lean) · [Expansion and rounding bound](../PrimeFactors/PlusGridMaskTermCost.lean)

## Where the surviving sites come from

A prefix with numerator $b$ includes the integers from 1 through $E(b)=\lfloor bN/L\rfloor$. The sibling of $b$ is $16K-b$. For each $k=0,\ldots,K-1$, put $u=8k+1$ and $v=8k+7$. Compare the two intervals

$$
(E(u), E(v)] \qquad\text{and}\qquad (E(16K-v), E(16K-u)].
$$

The parity of the number of selected prefixes covering an index stays constant within each interval. Moving from the first interval to its reflected partner crosses exactly one selected endpoint from the sibling pair for $v$. Each block closer to the center contributes two selected endpoints between the intervals. Every block farther from the center contributes zero. The two parities therefore differ by one. When one of the rounded intervals is empty, the coefficient formula continues to hold on each interval that contains sites. [Interval coefficient identity](../PrimeFactors/PlusGridMaskTermCost.lean)

Each interval has length at least $\lfloor 6N/L\rfloor$. Each block contributes its entire interval on whichever side has coefficient one. Intervals contributed by different blocks are disjoint. This proves the bound for any sequence of values modulo two, including the actual Jacobi symbols. [Direct support bound](../PrimeFactors/PlusGridMaskTermCost.lean)

## The exact minimum over sibling masks

Compute the lengths of both intervals in every block and sum the smaller lengths. This is the **exact minimum** over all one-per-sibling masks. To attain it, select the two endpoints of a shorter interval in every block. Its two prefixes cancel outside that interval, so the surviving indices are precisely the chosen intervals. For example $N=57=3\cdot19$ at width 128 gives length pairs $(3,3),(2,3),(3,2),(2,3)$. Choosing the shorter sides leaves 9 sites. Uniformly choosing the lower sides leaves 10, and uniformly choosing the reflected sides leaves 11. For $N=32Km+1$, choosing all lower sides gives exactly $6Km$, attaining the simpler floor bound as well. [Minimum, attaining masks and equality family](../PrimeFactors/PlusGridMaskTermCost.lean)

The minimum applies to the full class of sibling masks. A mask attaining it may fail the additional requirement of representing the prime-sum bit. A surviving index counts a coefficient equal to one, even when the Jacobi symbol at that index happens to be zero. The result measures the work in the literal term expansion. It leaves open the cost of evaluating the same parity using identities, grouping, precomputed data or a different observable. [Jacobi expansion and precise support definition](../PrimeFactors/PlusGridMaskTermCost.lean)
