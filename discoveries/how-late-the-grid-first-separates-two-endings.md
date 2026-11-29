# How late the grid first separates two endings

At width 128, two different pairs of prime endings with public product remainder one agree at **every positive-square numerator below 49**. The small products $3713=47\cdot79$ and $86657=193\cdot449$ realize these two pairs. Their first difference on this grid is the parity of the Jacobi sum through $\lfloor49N/128\rfloor$. Including both odd residue lanes distinguishes this same pair at 19. Including even numerators distinguishes it at 2. The choice of allowed sites matters. [Genuine products and measurements](../benchmarks/delayed-grid-separation.json)

## Four different measurement menus

Write the denominator as $L=8D$, with $D>0$ divisible by 16. The cutoff associated with numerator $b$ is $\lfloor bN/L\rfloor$. The following bounds concern identifying the unordered factor endings up to simultaneous negation, using the stated raw prefix parities and the public product remainder. Each number in the last column is the first site distinguishing the indicated pair. All earlier allowed sites together give the same answers.

| Allowed $b$ in the first half of the denominator | Slopes compared | First distinguishing numerator |
|---|---|---:|
| $b\equiv1,7\bmod8$ | $(3,5)$ and $(4,4)$ | $3D+1$ |
| $b\equiv3,5\bmod8$ | $(1,7)$ and $(4,4)$ | $3D+3$ |
| All odd $b$ | $(2,6)$ and $(4,4)$ | $2D+1$ |
| All integer $b$ | $(1,7)$ and $(3,5)$ | $D+1$ |

A slope $a$ denotes the factor residue $1+aD$. The two slopes of each pair add to eight, and the product of its residues is $1+8D+a(8-a)D^2$. Each row thus has product one modulo $L$ and even shares the canonical product remainder $1+L$ modulo $2L$. The displayed lower bounds concern the factor endings. These particular canonical pairs all have the same ordinary sum $2+8D$. [Canonical residues, product and first-site theorems](../PrimeFactors/DelayedGridSeparation.lean)

## Where the thresholds come from

Let $r$ be the least residue of $ab$ modulo eight. For the pair of slopes $(a,8-a)$ and any integer $0\le b<4D$, the raw bit is given by

$$
\operatorname{bit}(a,b)=
\begin{cases}
1 & b<D\min(r,8-r),\\
0 & b\ge D\min(r,8-r).
\end{cases}
$$

The raw bit is the parity of $\lfloor bpq/L\rfloor+\lfloor bp/L\rfloor+\lfloor bq/L\rfloor$. Its product term has the parity of $b$ for every slope in the table. Dividing the other two terms leaves complementary remainders $r$ and $8-r$ when $r\ne0$. The sum of their two integer parts is $b-1$. The nearer remainder contributes one carry as soon as $b$ reaches $D\min(r,8-r)$. When $r=0$ the factor-floor sum has parity $b$, giving zero overall. [All-numerator formula](../PrimeFactors/DelayedGridSeparation.lean) · [Jacobi-prefix identity](../PrimeFactors/FiniteRationalPrefixAmbiguity.lean)

For example, the distance $\min(r,8-r)$ is three when $a=3$ and $b\equiv1,7\bmod8$. The first positive-square numerator past $3D$ is $3D+1$. For the comparison between slopes one and three, all even numerators agree. Among odd numerators the bits differ exactly in the interval $D\le b<3D$. That gives the first difference at $D+1$ even when every numerator is available. [Exact lane-by-lane proofs](../PrimeFactors/DelayedGridSeparation.lean)

## How close the lower bounds are to the full census

For every eligible public remainder the replay enumerates the oriented residue pairs, computes their complete raw words and finds the earliest cutoff at which all words are distinct. The table gives the maximum of these per-panel cutoffs. The receipt preserves a collision surviving all earlier sites for each maximum. [Independent finite census](../experiments/delayed_grid_separation.py) · [All 255 panels through width 1024](../benchmarks/delayed-grid-separation.json)

| $L$ | Positive-square sites | Negative-square sites | All odd sites | All integer sites |
|---:|---:|---:|---:|---:|
| 8 | 1 | 3 | 1 | 1 |
| 16 | 7 | 5 | 5 | 2 |
| 32 | 15 | 13 | 9 | 5 |
| 64 | 31 | 29 | 17 | 10 |
| 128 | 49 | 51 | 33 | 17 |
| 256 | 97 | 99 | 65 | 33 |
| 512 | 193 | 195 | 129 | 65 |
| 1024 | 385 | 387 | 257 | 129 |

For the four tested powers of two starting at 128, the witness bounds also sufficed to distinguish every state in every panel. **Universal sufficiency at those cutoffs remains a conjecture.** For example, at width 1024 some public remainders need only 47 on the positive-square menu, while the worst needs 385. The census computes 9,652,260 modeled raw bits across the eight widths. Separate direct Jacobi and coprimality counts check all 63 positive numerators below 64 on the four products 1921, 6913, 3713 and 86657. [Controls and costs](../benchmarks/delayed-grid-separation.json) · [Regression tests](../tests/test_delayed_grid_separation.py)

In a forward scan, the four witness cutoffs reach respectively about $3N/8$, $3N/8$, $N/4$ and $N/8$ positions as $D$ grows. Earlier measurements can share the same scan. In a prefix-query model the result is a lower bound on the largest numerator the method must sometimes request. The work used to return that parity depends on the acquisition method. [Single-cutoff computation](smoothing-one-jacobi-prefix-at-a-time.md)
