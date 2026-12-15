# Which weights can the search actually return?

The [six-sided search](hexagonal-tilted-weights.md) picks a short pair of weights for each guess about a factor's remainder. Its cost estimate counted a few choices the search can never make. Removing those choices lowers the combined budget for the two tables by **5.08%**, to about $2^{403.26}$ entries. The search still has about $2^{402.56}$ starting rows. This is a tighter guarantee for an impractical search.

The two savings come from one fact. In the coordinates used to construct the weights, the two integers have no common divisor greater than one. This forces a particular remainder when the first weight is even. It also rules out certain digits exactly at the primes where the usual test fails.

## An example where both restrictions apply

Suppose we are given $N=2,605,804,809,702,109$ and the promise that both primes are below $2^{26}$. Use $m=385$. The search visits the candidate remainder $j=377$ without being told either factor. The public slope is $s=71$. The two weights happen to be equal, $a=t=66$. The integer that describes this choice is

$$
z=\frac{t-sa}{12m}=-1 .
$$

Since $a$ is even, $a+tN$ has to leave remainder 12 modulo 24. A multiple of 24 would be impossible. Both weights are divisible by 11, so the usual local test at 11 is unavailable. Dividing the weights by 11 leaves $u=v=6$. The map $x\mapsto 6x+6N/x\bmod 11$ on the ten nonzero digits ordinarily gives six different values. Only digits 2 and 9 are their own partners under $x\mapsto N/x$. Neither can occur with these weights. The remaining digits give just four different values, 3, 4, 7 and 8. The general upper bound in this case is five.

The product-only search found the row at index 279 and recovered both primes. They satisfy

$$
66(50,500,057+51,600,037)=5,746,091,604+24\cdot385^2\cdot279 .
$$

The small run visited 124 starting rows, used 30 distinct directions with 120 Gauss divisions, and merged the rows into 116 triples. It did 462 order checks and 47,460 direct pairwise gcds. Two overlapping blocks found the same index. Both gcds returned the whole product and triggered quadratic recovery. The standard benchmark separately certifies the factors and their product.

## Why the lattice coordinates are coprime

For the full-size count let $N=pq$ be a 2,048-bit product of two distinct 1,024-bit primes. Use $m=307\#/6$, a product of 61 distinct primes, and check $\gcd(N,12m)=1$. For a unit guess $j$ the public slope satisfies $sN\equiv j^2\bmod m$ and $sN\equiv-1\bmod12$. The lattice basis in the original weights is $(1,s),(0,12m)$. Thus the coordinates of $(a,t)$ are $(a,z)$ with $t=sa+12mz$.

Gauss reduction uses swaps and integer column additions. In these coordinates the determinant stays $1$ or $-1$. Each candidate is a basis vector, the sum of the two, or their difference, up to sign. In every case there is a second vector giving determinant $1$ after choosing its sign. Hence $\gcd(a,z)=1$, even when the weights $a,t$ themselves have large common factors. [Lean checks the determinant argument](../PrimeFactors/TiltedParity.lean). The four-vector selection procedure is described in the [geometry note](hexagonal-tilted-weights.md#four-candidates-suffice).

## At a prime where both weights vanish

Write $d=\gcd(a,m)=\gcd(t,m)$, $m=dw$, $a=du$ and $t=dv$. For a prime $r\mid d$, squarefreeness gives $r\nmid w$. Since $r\mid a$, we also know $r\nmid z$. Thus

$$
v-su=12wz\not\equiv0\pmod r,\qquad vN-uj^2\not\equiv0\pmod r .
$$

When $u,v$ are both units modulo $r$, the map $j\mapsto uj+vN/j$ has equal values on the two digits $j$ and $vN/(uj)$. The inequality excludes every fixed point. On the set of all nonfixed digits, the involution gives pairs of size two. It follows that the number of possible values is at most $(r-1)/2$. This uses the whole nonfixed set as an upper bound even when the search selects only part of it.

At a failed prime with $r\mid uv$ we keep the full allowance $r-1$. In the [divisor expansion](counting-exceptional-tilted-rows.md) use

$$
A_r=B_r=(r-1)/2,\qquad A_r+B_r([r\mid u]+[r\mid v]).
$$

[Lean checks the excluded digits, the local map and the product bound](../PrimeFactors/TiltedPrimitiveImages.lean). To apply the product bound, fix the two weights and the class modulo $24w^2$. Take each label in $[0,24m^2)$. It is divisible by $d$ and the remaining data are its quotient by $d$ modulo each prime in $d$. For the [ordering argument](one-ordering-and-a-smaller-shared-table.md), replacing $j$ by $-j$ leaves the slope, the chosen weights and $z$ unchanged. The excluded fixed points stay excluded.

## When the first weight is even

If $a$ is even then $z$ is odd. The identity

$$
a+tN=a(1+sN)+12mzN
$$

gives $a+tN\equiv12\bmod24$. In the divisor expansion let $a=dc_1x$ and $t=dc_2y$, with $c_1,c_2$ disjoint divisors of $d$. These divisors are units modulo 24. For odd $x$ keep the six odd classes modulo 12. For each there is one $y$ class modulo 12. For even $x$ the condition becomes $c_1x+c_2Ny\equiv12\bmod24$. Each of the twelve even classes has just one $y$ class modulo 24. Both variables are then even. Dividing both by two gives step-12 progressions with target 6 and multiplies the original character argument in the reduced variables by 4. Thus the [finite smoothing argument](smoothing-the-tilted-row-count.md) applies to all 18 rectangles per slice.

Use $K=24R$ and the same $b$ slices with decreasing scaled widths $s_i$ as in the [six-sided calculation](hexagonal-tilted-weights.md#charging-the-sloping-edges). At a given $x$, the width contribution in units of $1/48$ is weighted by four for odd $x$ and two for even $x$. The first $n$ weights sum to $3n+(n\bmod2)$. The excess is at most one for every prefix. Summing by parts charges the excess just once, at the widest slice. The resulting area and endpoint bounds are

$$
Q=\left\lceil\frac{KR\sum_i s_i}{16\cdot63b^2}\right\rceil,\qquad
\frac{Q}{d^2c_1c_2}+\frac K{dc_1}+\frac{R s_0}{48\cdot63b\,dc_2}.
$$

In the expansion, exchanging $c_1$ and $c_2$ preserves the multiplier, the failure count and the clean-prefix condition. After summing, the final term can therefore use $c_1$ in the denominator. Enlarge both the area and endpoint by $(1+1/h)^2$ for smoothing denominator $h$. The character error uses $18b(h+1)$ rather than $12b(h+1)$. The extra rectangles matter for the rarest rows.

## What the smaller bound covers

The [integer calculation](../experiments/tilted_primitive.py) uses the same public search for all bounds. These are base-two logarithms of the combined list sizes before rounding the groups.

| Counting argument | Logarithm |
| --- | ---: |
| Previous count with 28 slices and smoothing denominator 12 | 403.339498 |
| Even-weight restriction alone | 403.302604 |
| Exclude fixed points alone | 403.297612 |
| Both restrictions | 403.264862 |
| Best of three bounds at each failure threshold | 403.264341 |

For the last row, all three bounds exclude fixed points. With up to ten required failures the winning bound uses 26 slices and smoothing denominator 12 with the parity split. At eleven failures it uses eight slices and denominator six with the split. At twelve or more, it uses one slice, denominator three and the original 12 rectangles. These three bounds all count the same set of rows at each threshold. Their minimum is valid before choosing a single schedule.

[Lean checks the alternating weights, the area inequality, the divisor majorant and the arithmetic for 15 rounded groups](../PrimeFactors/TiltedPrimitive.lean). The rounded total has logarithm 403.264342, a factor of 11.42 below the [original folded budget](tilting-the-factor-sum.md). The paper arguments and integer evaluation connecting the local counts to the groups remain separate from the kernel checks. This changes the guaranteed table sizes. It leaves the [setup, order checks and cost of comparing the tables](hexagonal-tilted-weights.md#cost-of-the-two-tables) to be paid. No full-size tables were built.

Run **python3 -m experiments.tilted_primitive** to compare the four estimates, reconstruct the group inputs and reproduce the small search. [Tests](../tests/test_tilted_primitive.py) exercise the local restrictions, including zero coefficients and the alternating prefix bound.
