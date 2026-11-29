# Reading two quadratic moments from one Jacobi scan

At $N=1{,}769$ and modulus $U=512$, computing the two quadratic readings at seven even orders by direct progression sums visits 226,432 terms. An ordered scan reads 881 consecutive Jacobi symbols. A second identity cuts this to **442** by reconstructing the remaining prefixes from the first quarter of the Jacobi period. The streaming version keeps just one prefix. All fourteen residues match independent exact Bernoulli sums. The direct calculation already caches symmetrically paired symbols and makes 884 actual Jacobi calls. The quarter scan removes those repeated passes and halves the symbol work in this example. [Experiment](../experiments/ordered_jacobi_moment_rows.py) · [Recorded results](../benchmarks/ordered-jacobi-moment-rows.json)

## Which quantities are being compared?

Take a positive nonsquare $N\equiv1\pmod8$ and a power of two $U\ge8$. Write $J(s)=(s/N)$ for the Jacobi symbol and $S(x)=\sum_{0\le s<x}J(s)$. The two readings are the finite Bernoulli values at $-m$ of the characters $c_4J$ and $c_8J$ on periods $4N$ and $8N$, for nonnegative even $m$. On odd residues, $c_4$ has signs $+,-,+,-$ at $1,3,5,7\pmod8$, and $c_8$ has signs $+,+,-,-$. For squarefree $N$ these characters have fundamental discriminants $-4N$ and $-8N$. The example $153=3^2\cdot17$ exercises the imprimitive case with these same finite definitions. [Exact Bernoulli evaluation](../experiments/even_moment_pair_bounds.py)

The direct calculation forms a weighted progression sum $w(j)=\sum_{0\le t<N}tJ(j+Ut)$. Increasing $j$ by $U$ rotates the progression one place. Its total character sum vanishes, so $w(j+U)-w(j)=NJ(j)$. Also $w(0)=0$, $w$ has period $N$, and $J(U)=1$. Consequently, for each integer $0\le k<U$ the following row identity is exact,

$$
x_k=\lceil kN/U\rceil,\qquad j_k=Ux_k-kN,\qquad w(j_k)=N S(x_k).
$$

The labels $j_k$ permute the residues modulo $U$. Reflection pairs $j$ with $U-j$, whose weight has the opposite sign. The character sign changes as well, and even powers of the paired indices agree modulo $U$. For either $c=c_4$ or $c_8$, the resulting reading at $-m$ is

$$
2\sum_{\substack{1\le k<U/2\\ k\text{ odd}}}
c(k)(Nk)^m S(\lceil kN/U\rceil)\pmod U.
$$

For $N=33$, $U=8$ and $k=1,3$, the two endpoints are 5 and 13. Their prefixes are 3 and 1, and the row labels are 7 and 5. Thus at order zero the two signed combinations are $2(3-1)\equiv4$ and $2(3+1)\equiv0\pmod8$. [Ordered row transfer](../PrimeFactors/OrderedDyadicMomentReadings.lean) · [Progression weights](../PrimeFactors/JacobiProgressionWeights.lean)

## Why the first quarter suffices

Put $S_r=S(\lceil rN/U\rceil)$. For $U/4<r<U/2$ the reconstruction uses

$$
S_r=S_{U/2-r}-S_{U-2r}.
$$

The first index is below $U/4$. The second has more factors of two than $r$. Processing the upper indices in decreasing order of their power of two therefore supplies each value before it is needed. The quarter scan reads $J(1)$ through $J((N-1)/4)$ once, records $U/4$ boundary prefixes, and computes the other $U/4-1$ positive upper indices by subtraction.

To see why the ceilings work, let $M=(N-1)/2$, $x=\lceil rN/U\rceil$ and $y=M+1-x$. The complete Jacobi sum is zero and $J(N-s)=J(s)$, so $S(M+1)=0$. In the tail $x\le s\le M$, the integers $N-2s$ are exactly the positive odds below $2y$ and $J(N-2s)=J(s)$. Subtracting the even terms of the prefix at $2y$ gives $S(x)=S(y)-S(2y)$. The other two grid endpoints are either $(y,2y)$ or $(y+1,2y+1)$. In the latter case their increments $J(y)$ and $J(2y)$ agree because $J(2)=1$.

At $N=33$, $U=8$, $r=3$, the unrounded-tail indices are 4 and 8. The grid uses 5 and 9, adding one to each prefix. Both differences give $S(13)=1$. The replay checks both ceilings and the exact tail identity for every upper index, including 142 simultaneous one-step shifts across the six panels. In 122 cases those changes add a nonzero symbol to each term. [Endpoint tests](../tests/test_ordered_jacobi_moment_rows.py)

## What the operation counts measure

The direct and two tabulated-row formulas combine $U/4$ odd labels and update both readings at every requested order. The direct method first evaluates $J(y)$ for $1\le y\le(N-1)/2$, uses $J(N-y)=J(y)$ to look up the remaining symbols, and counts every weighted term visited. Its row loop visits exactly $NU/4$ terms. The ordered half scan maintains a single signed prefix as the endpoints increase. Its last positive symbol index is

$$
\left\lceil\frac{(U/2-1)N}{U}\right\rceil-1.
$$

It evaluates each positive index through this cutoff once, uses $J(0)=0$, and keeps a pair of residue accumulators per order. The quarter version that reconstructs each row stores $U/2$ signed prefix entries, including the zero entry and the inferred entries. An endpoint can reuse the preceding prefix when $U>N$. The exact native Bernoulli calculations and the storage of direct weights for cross-checking are separate validation costs. [Implementation and counters](../experiments/ordered_jacobi_moment_rows.py)

| $N$ | $U$ | Direct calls | Direct progression terms | Half-scan calls | Quarter-scan calls | Quarter boundaries advancing / visited | Inferred prefixes |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 33 | 8 | 16 | 66 | 12 | 8 | 2 / 2 | 1 |
| 33 | 256 | 16 | 2,112 | 16 | 8 | 8 / 64 | 63 |
| 161 | 64 | 80 | 2,576 | 77 | 40 | 16 / 16 | 15 |
| 697 | 256 | 348 | 44,608 | 345 | 174 | 64 / 64 | 63 |
| 1,769 | 512 | 884 | 226,432 | 881 | 442 | 128 / 128 | 127 |
| 153 | 64 | 76 | 2,448 | 74 | 38 | 16 / 16 | 15 |

## Computing the same sum with one stored prefix

The upper-prefix reconstruction is linear. To stream the answer, move its additions and subtractions into the coefficients of the lower prefixes. For either character and order $m$, the original odd coefficient at $r$ is $h(r)=2c(r)(Nr)^m$. An even index $r$ receives a negative coefficient from the unique upper index $(U-r)/2$. Follow these upper indices until an odd index $s$ is reached. Each step removes one factor of two and reverses the sign, giving $H(r)=(-1)^{v_2(r)}h(s)$. This also gives $H(r)=h(r)$ for an odd $r$.

For $1\le j<U/4$, the final coefficient of $S_j$ is $H(j)+H(U/2-j)$. At $j=U/4$ it is $H(j)$ alone. The extra term comes from the positive reflection of a strictly upper index. The evaluator now consumes each prefix and discards it as soon as its contribution is accumulated. At modulus $U=2^k$ it processes $U/2-1$ coefficient terms per order and visits exactly $U/2-k$ parent edges in total across the shared index calculation. This count follows from summing $v_2(r)$ over $1\le r<U/2$. The tradeoff is roughly twice as many coefficient terms as the version with a prefix table. For $N=1{,}769$, $U=512$, the streaming evaluator uses one live prefix, 255 coefficient terms per order and 247 parent steps. The Jacobi cost stays at 442 calls. [Streaming evaluator](../experiments/ordered_jacobi_moment_rows.py)

The finite replay compares the streamed results with both direct rows and exact Bernoulli sums on every panel. A separate test assigns synthetic signed values to the lower prefixes and isolates every original odd row in turn, for all power-of-two moduli from 8 to 512. This checks whether moving the coefficients reproduces that row even when the actual two character sums would hide a cancellation. [Coefficient tests](../tests/test_ordered_jacobi_moment_rows.py)

The intentionally small panel checks 290 exact progression weights in each of the two scans that reconstruct rows and 84 branch residues at orders $0,2,4,6,8,10,12$. For a 2,048-bit product, the quarter scan still needs at least $2^{2045}$ Jacobi calls. At 32-bit precision both quarter scans process $2^{30}$ endpoints. The streaming variant uses one prefix and $2^{31}-1$ coefficient terms per order. These are counts for this evaluator. Computing the moments this way remains impractical at the target size. Run `python3 -m experiments.ordered_jacobi_moment_rows --check` to reproduce the panel. [Exact receipt](../benchmarks/ordered-jacobi-moment-rows.json)
