# Six large primes in the error bound

The [previous calculation](one-seventh-of-the-folded-table-budget.md) treated each prime left out of a character sum as if its contribution were at least 128. Some of these contributions exceed 300. Using that extra information saves **4.12%** of the budget for two search lists. The count drops from about $2^{403.9612}$ to $2^{403.9005}$. Both are far beyond practical computation.

This comparison keeps the modulus $307\#/6$, primes 19 through 307, original ordering of the factors, 16 slices and smoothing denominator 12 fixed. Only a bound in the [exceptional-row count](counting-exceptional-tilted-rows.md) changes. It requires no additional clue or large character sum.

## The new inequality

Recall the step where we include as many small primes as possible subject to the error $x$ staying below the area estimate $z$. Take the case where the retained prefix includes every relevant prime below 128 and there are $s\ge1$ primes left out. Let $B$ be the full error product after replacing $p+1$ by 128 for the **six largest primes of the original modulus** whenever present. Other factors stay unchanged.

Let $g=(308/128)^{\max(0,7-s)}$. The omitted factors are ordered from smallest to largest. Among those six special primes, at most $\max(0,7-s)$ can precede or equal the first omitted one. Indeed, if any special prime precedes or equals it, all $s-1$ later ones are special too. Thus $g$ can pay for every such replacement up through the first omitted prime. Every later factor is still at least 128. Applying the same argument before the crossing and at the crossing gives

$$
128^s x\le Bg,\qquad 128^s z\le128Bg.
$$

Put $D=2^s(z+x)$. The [earlier interpolation](../PrimeFactors/TiltedPrefix.lean) gives $64D\le129(Bg z^6)^{1/7}$. For $s\ge7$ we have $g=1$. For $s\le3$ we have $D\le16z$. In the three remaining cases take $\rho=1-8/2^s$. Then $\rho^7 g\le1$ and $(1-\rho)D\le16z$. Hence in every case

$$
D\le16z+\frac{129}{64}(B z^6)^{1/7}.
$$

With no omitted primes the direct bound $2z$ also fits. The case where the small-prime prefix is already too costly continues to use the earlier square-root estimate. We have increased the first multiplier from 2 to 16 to reduce a larger term. The endpoint charge is unchanged. This trade can be unfavorable at other parameters.

## Checks

[Lean](../PrimeFactors/TiltedClipping.lean) checks the seventh-power inequality from the two product bounds, including the three discounts. The ordering argument and product aggregation above are paper deductions. [The calculation](../experiments/tilted_clipping.py) checks 3,712 endpoint instances and reruns the integer schedule optimizer on both budgets. It also checks a separate product-only replay at $3{,}237{,}574{,}400{,}297$, recovering 1,750,009 and 1,850,033 with 88 shared entries and 24 row records. The changed inequality has no effect on that small factor test.

Run `python3 -m experiments.tilted_clipping` to reproduce the comparison.
