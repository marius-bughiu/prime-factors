# When two divisions replace the next Fermat square root

To factor **33,221** by Fermat's method, start at 183 and check seven consecutive midpoints. The last one gives $189^2-33{,}221=50^2$, hence $139\times239$. We can do those checks with **one** discriminant square root, followed by six updates. Each update uses two divisions, a bound from the bit length, one multiplication and some additions and comparisons. Both searches also compute the initial square root of the product. [Experiment](../experiments/fermat_root_update.py) · [Lean update rule](../PrimeFactors/FermatRootUpdate.lean)

## Updating a failed test

At midpoint $a$, let $D=a^2-N$ and suppose we have its integer square root $r$ and the difference $D-r^2$. The next discriminant is $T=D+2a+1$. The [two-division cutoff](what-a-missed-square-test-removes-from-the-factor-interval.md) uses

$$
R=D-r^2+2a,\qquad
u=\min\left(2^{\lceil\operatorname{bitlength}(R)/2\rceil},
              \left\lfloor R/(2r+1)\right\rfloor\right),\qquad
k=\lfloor R/(2r+u)\rfloor .
$$

Set $x=r+k+1$. The previous bound gives $(x-1)^2\le T-1$. Compare $x^2$ with $T$ by computing $T-x^2=R+1-(x-r)(x+r)$.

* A negative difference puts the next root at $x-1$. Add $2x-1$ to the difference to get the new remainder above its square.
* A difference from zero through $2x$ puts the root at $x$. Zero means that the test found a square.
* A larger difference needs further work. The driver falls back to one integer square root.

The last check uses $(x+1)^2=x^2+2x+1$, so it needs no second multiplication. Lean proves the guarded step returns both the correct root and the exact square flag. A miss can carry its root and remainder into the next step. [All-input transition and square test](../PrimeFactors/FermatRootUpdate.lean)

## When can the fallback be ruled out?

Let $A=2r+1$. If $u\le A$ and $u^3\le A(2r+u)$ then $\lfloor\sqrt T\rfloor$ is either $x-1$ or $x$. The **same comparison** decides which root to carry forward and whether this midpoint splits the product. More generally, replacing the second bound by $u^3\le A B(2r+u)$ puts the root between $r+k$ and $r+k+B$.

To see why, put $d=\lfloor\sqrt{T}\rfloor-r$. Then $1\le d\le u$, $d(2r+d)\le R+1$ and $uA\le R$. Multiply the first product inequality by $A-d$ and the second by $d$. Together they give

$$
A d(2r+u)+d^2\le A(R+1)+u^3.
$$

Under the budget bound, the positive $d^2$ ensures $d(2r+u)\le R+B(2r+u)$ by integrality. Dividing and rounding down yields $d\le k+B$. [Integer error proof](../PrimeFactors/FermatJumpError.lean)

We also proved a condition that works for an entire range of midpoints. Write $s=\lfloor\sqrt N\rfloor$ and $a=s+j$. Then **$8\le j\le s$ and $j^5>64s$ suffice**. The square-root inequalities give $4js\le3r^2$, which implies $16s^3<r^5$ under the fifth-power condition. Since $R\le8s$, we have $ur\le4s$, hence $u^3<4r^2$. This gives the two required inequalities. For $N<2^{2048}$ the condition holds throughout $2^{206}\le j\le s$. This is a sufficient starting point. Individual transitions can work much earlier. [Threshold proof](../PrimeFactors/FermatJumpThreshold.lean)

## Matched counts

For all 204 pairs of primes $31<p<q\le251$ of common width $b$ with $N$ of width $2b$, ordinary Fermat took 444 discriminant square roots. The updated search took 204 initial roots and 41 fallbacks. Of its 240 updates, 95 returned $x-1$ and 104 returned $x$ directly. It still tested all 444 midpoints and paid for two divisions on each update. These counts give no wall-clock speed guarantee.

The synthetic 2,048-bit control illustrates the scale problem. A window starting at $j=1$ needed all 256 fallback roots. A separate window seeded **directly** at $j=2^{206}$ needed zero fallbacks in 256 updates. Neither window found a square. The second experiment leaves the intervening midpoints untested. Starting the shortcut that late by scanning from the beginning would be impractical.

Run `python3 -m experiments.fermat_root_update` to reproduce the comparisons. The driver independently recomputes every integer root for verification. The operation counts above cover the search itself. [Input fixture](../benchmarks/sparse-product-positions.json) · [Checked examples](../experiments/fermat_root_update.py)
