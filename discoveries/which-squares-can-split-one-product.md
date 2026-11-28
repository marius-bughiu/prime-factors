# Which Lehman squares can split one product?

For a fixed pair of distinct primes $p<q\le 2p$, **at most two coprime pairs of weights can produce a square anywhere in the search**. If both pairs succeed, there are exactly two successful squares. If only one pair succeeds, all the squares come from multiplying its weights by successive odd numbers up to an exact cutoff. These statements apply with $r=\lfloor\sqrt[3]{pq}\rfloor\ge5$. They classify the answers for a given pair of primes. Locating the weights using only the product remains the expensive step. [Lean proof of all square rows](../PrimeFactors/QuotientStripHitScaling.lean) · [How much a ratio clue tells us](how-precise-must-a-factor-ratio-be.md)

For example, $391=17\cdot23$ has two successes. The weights $1/1$ give the sum $40$ and gap $6$. The weights $3/2$ give the sum $97$ and gap $5$. $899=29\cdot31$ has one successful reduced pair, $1/1$. Its sum and gap are $60$ and $2$. Multiplying both weights by $3$ gives the other success, with sum $180$, gap $6$ and multiplier $9$. [Checked square lists](../benchmarks/quotient-strip-all-hits.json)

## Why there are at most two

For weights $a,b>0$, write $k=ab$, $z=ap+bq$ and $e=ap-bq$. The square is the identity $z^2-4kN=e^2$. If another allocation $u,v$ succeeds, write $w=up+vq$ and $f=up-vq$. Subtraction gives

$$ew-fz=2N(av-bu).$$

The Lehman height bound gives $|ew|<2N$ and $|fz|<2N$, even though each product uses the gap from one allocation and the sum from the other. Consequently the integer $av-bu$ has absolute value at most one. If the gaps have the same sign, the difference has absolute value strictly below $2N$, so $av=bu$. Two reduced fractions of equal slope are the same allocation. Distinct reduced successes must therefore lie on opposite sides of $q/p$ and have determinant $+1$ or $-1$. This argument even applies to fixed positive real factor coordinates. [Cross bounds, determinant and sign in Lean](../PrimeFactors/QuotientStripTwoHits.lean)

Writing an arbitrary weight pair as $c(a,b)$ with $a,b$ coprime gives multiplier $c^2ab$, sum $cz$ and gap $c|e|$. At an odd product, the congruence in the scan requires $c$ to be odd. It must also satisfy $c^2ab\le r$ and $c|e|\le R(c^2ab)$, where $R$ is the product's integer gap radius. These conditions are sufficient and are preserved when moving to a smaller positive odd scale. If a scale $c>1$ succeeds, the determinant against any different primitive slope would be a nonzero multiple of $c$. The determinant bound rules that out. [Exact scaling and singleton proof](../PrimeFactors/QuotientStripHitScaling.lean) · [The two values of the radius](one-square-root-per-multiplier.md)

## The first square can be named exactly once the ratio is known

Run Euclid on $q,p$. A row $a/b$ of the continued fraction of $q/p$ has multiplier $ab$ and absolute error $|ap-bq|$, an ordinary Euclidean remainder. Recall the two values $t,t+1$ of the radius and the last multiplier $K$ allowed the larger value. For $r\ge11$, take the first row with remainder at most $t+1$. If its remainder equals $t+1$ and its multiplier exceeds $K$, advance one row. **The selected row gives the first successful multiplier, its sum, its gap, and two proper divisors by gcd.** For a balanced 2,048-bit input its index is at most 491, counting from zero. [Euclidean rows](../PrimeFactors/QuotientStripEuclideanRows.lean) · [First-crossing rule](../PrimeFactors/QuotientStripFirstCrossing.lean) · [Unconditional existence and index bound](../PrimeFactors/QuotientStripMediantCover.lean)

Existence uses Lehman's classical dissection into neighboring fractions. Start with $1/1,2/1$ surrounding $q/p$. Insert the mediant $(a+u)/(b+v)$ of the current endpoints until its weight $M=(a+u)(b+v)$ exceeds $r$. The endpoint weights still fit. Writing $e=bq-ap\ge0$, $f=up-vq\ge0$ and $m=\min(e,f)$, determinant one gives $p=ve+bf$ and $q=ue+af$. Hence $(r+1)m^2\le M m^2\le pq$. At least one endpoint gives a genuine square with a proper gcd. The formal proof uses this existence result to discharge the premise in the crossing theorem. [Cover proof](../PrimeFactors/QuotientStripMediantCover.lean) · [Lehman, §§3–4](https://doi.org/10.1090/S0025-5718-1974-0340163-2)

## Independent checks

The reference scan took only $N$, tried every allowed sum through the cube-root cap, and checked each square and gcd. Only after that scan recovered the factors did the predictor receive $p,q$. The comparison required the entire ordered list of triples $(k,z,|e|)$ to match. [Replay implementation](../experiments/quotient_strip_all_hits.py) · [Counts, named controls and ordered-list digests](../benchmarks/quotient-strip-all-hits.json)

| Inputs | Products | One square | Two primitive pairs | One primitive pair with larger odd scales | Total squares |
|---|---:|---:|---:|---:|---:|
| Prespecified products, 24–46 bits | 98 | 60 | 22 | 16 | 150 |
| All balanced prime pairs with $17\le p<q\le127$ | 176 | 117 | 41 | 18 | 235 |
| All balanced prime pairs with $17\le p<q\le2047$ | 20,904 | 13,701 | 4,497 | 2,706 | 30,004 |

On the largest census 216 inputs needed the one-row advance. For $32,743=137\cdot239$, the public cutoff is 2. At weight $15$ the row $5/3$ has gap $32$, one too large. The next row $7/4$ gives the first square at weight $28$ with gap $3$. Reproduce the extended census with `python3 -m experiments.quotient_strip_all_hits --extended`. [Boundary examples](../benchmarks/quotient-strip-all-hits.json)
