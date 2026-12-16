# Let the product set the length of the search

The product already tells us how far either prime can be from its upper limit. If both are below $P$ and their product is $N$, each is at least $N/P$. The closer $N$ is to $P^2$, the less room the factors have to move. We can shorten **every** search interval using the exact difference $P^2-N$. When that difference is small, we can also use more nearly equal weights and start with fewer guesses.

For example, if the first three bits of the product are 111, then $N\ge7P^2/8$. The combined table bound drops by at least **48%** compared with the [second-digit schedule](tilted-lifted.md) that covers the whole size range. This comparison uses two distinct 1,024-bit primes, $P=2^{1024}$ and a 2,048-bit product. No information beyond the product and those bit lengths is required. The smaller tables are still enormous.

## What happens on small products?

Take $P=2^{26}$ and $N=4,032,004,321,001,147$. Keep the same small modulus $m=17\cdot11$ in all three runs. All recovered 63,000,037 and 64,000,031. The last run uses the fact that $8(P^2-N)\le P^2$. The winning row has equal weights and index 62,

$$
187(63,000,037+64,000,031)=23,696,978,844+24\cdot187^2\cdot62.
$$

| Method | Positions per row before padding | Shared entries | Row entries | Pairwise gcds | Order checks |
|:---|---:|---:|---:|---:|---:|
| Original interval | 989 | 922 | 80 | 73,760 | 1,309 |
| Same weights, shorter interval | 207 | 432 | 80 | 34,560 | 561 |
| Shorter interval and changed weights | 105 | 265 | 80 | 21,200 | 374 |

The last set of weights can be as large as this toy modulus. This checks recovery. The full-size counting argument below separately checks that the weight cap is strictly smaller than its modulus.

We also ran all three methods on the same 64 products. We took eight fixed starting points between 48 million and 66.8 million. For each, the first prime above the starting point was paired with each of the first eight primes more than 100,000 above that starting point. The search received only each product and the cap. Every order check passed and each method recovered all 64 pairs. No case was excluded.

| Work across the 64 products | Original | Shorter only | Shorter and reweighted |
|:---|---:|---:|---:|
| Gauss divisions | 9,506 | 9,506 | 10,441 |
| Order checks | 83,776 | 47,872 | 44,880 |
| Pairwise gcds | 5,332,848 | 3,096,640 | 2,970,528 |

This saves 44.30% of the pairwise gcds on the sample. On eight products reweighting used more pairs than shortening alone. Integer periods, the number of merged rows and the number of failed tests all matter. These are counts on a selected grid. They give no general speed ratio.

## A public rule for either order

Let $\Delta=P^2-N$. Choose an integer $k\ge1$ with $2k\Delta\le P^2$. The choice $k=1$ always works. For the [stationary lattice](hexagonal-tilted-weights.md#finding-weights-without-knowing-a-factor) use

$$
R=\left\lceil\sqrt{3km/16}\right\rceil,\qquad
a=c+d>0,\quad t=c-d,\quad k|d|\le2R,\quad |c|+8k|d|\le24R .
$$

Write $s$ for the odd public slope and $s=2h+1$. We need $hc+(h+1)d\equiv0\bmod 6m$. In the original half-hexagon label each point $(x,y)$ by the pair

$$
(y\bmod k,\quad hx+(h+1)\lfloor y/k\rfloor\bmod6m).
$$

There are $R(32R+2)>6km$ points. Two equal labels give a difference $(c,kd)$ with the required congruence and bounds. If $c+d=0$, then $12m\mid c-d$ while $|c-d|\le4R<12m$, contradicting distinctness. Choose the sign so the first weight is positive. No invertibility of $k$ modulo $12m$ is needed.

This argument proves existence. To find the pair, multiply the second coordinate of both old basis vectors by $k$, use Gauss reduction in the original norm on the resulting coordinates, and divide the final second coordinate by $k$. The [four-vector lemma](../PrimeFactors/TiltedHexagon.lean) applies unchanged to $(c,kd)$. The map is one-to-one onto this scaled lattice, so swaps, integer shears, sums and differences retain the [primitive coordinate property](which-weights-can-the-search-return.md#why-the-lattice-coordinates-are-coprime). Setup takes at most 827 nearest-integer divisions per distinct slope for the six plans below, from the initial squared norm bound $(1+64k^2)(6m)^2$. The number of slopes is at most $\varphi(m)/2^{60}$.

## Why the interval shrinks

For $N=pq$ and $0<p,q\le P$, put $u=k(P-p)$ and $v=k(P-q)$. Then $2u\le P$ and

$$
Pu+Pv-uv = k\Delta-k(k-1)(P-p)(P-q)\le P^2/2.
$$

Two bounds follow,

$$
703uv\le103P(u+v),\qquad 253uv\le3Pu+103Pv.
$$

To see this for $Auv\le BPu+CPv$, the case $Au\le CP$ is immediate. Otherwise substitute $2(P-u)v\le P^2-2Pu$. The remaining quadratics are $1200u^2-703Pu+103P^2$ and $500u^2-453Pu+103P^2$. Both are nonnegative by completing the square.

These give the two vertex bounds

$$
600k(P-p)(P-q)\le103\Delta,\qquad
25\left(8k(P-p)(P-q)+2(P-p)(P+q)\right)\le103\Delta.
$$

Interpolate with weights $2R-k|d|$ and $k|d|$. Apply the result in both orders, with $d$ negated when exchanging $p,q$. For the public upper endpoint $U=\max(aN+tP^2,aP^2+tN)$ this gives

$$
0\le U-P(ap+tq)\le\frac{103R\Delta}{25k}.
$$

With $L=24m^2$, take $W=\lfloor103R\Delta/(25kPL)\rfloor$ and $H=1+\lceil W/2\rceil$. The existing residue and centering rule puts the answer among $2H-1$ positions. At $k=1$ the continuous width bound is exactly $2\Delta/P^2$ times the [old width bound](hexagonal-tilted-weights.md#bounding-both-orders-at-once). It never increases the rounded length. For fixed $m$ the factor from increasing $k$ is approximately $1/\sqrt{k}$ on top of that. The following plans spend part of this saving on a smaller modulus.

## Paying for the changed weights

The six plans use the primes from 5 to 311 except 17 and the prime shown. Select those at least 19 for the [reflection sieve](let-each-row-choose-its-direction.md). Each line uses a fresh [four-family estimate with repeating patterns](tilted-phases.md). The old tail estimates cannot simply be copied to a new shape.

Use $b=18k$ equal slices of $0<a\le24R$ and smoothing denominator 15. The second weight differs from the first by at most $4R/k$, so each slice needs a vertical interval of length $Y=24R/b+8R/k$. With $X=24R$, the unsmoothed area allowance for family $g$ is $\lceil XY/(36g)\rceil$. The four prefix excesses are charged once at the common width $Y$, giving the same endpoint expression $4X/3+Y/9$ before smoothing. The other character multipliers and orientation rule are unchanged. We round outwards and recompute the entire schedule.

The table gives base-two logarithms of counts, followed by the reduction from the uniform [second-digit bound](tilted-lifted.md). Choose the last applicable line from the visible product alone. Each plan is priced at the lower endpoint of its range. Keeping its padded periods is safe if the exact interval is shorter. These plans use the simpler single-digit schedule. The second-digit savings have not been added a second time.

| Minimum $N/P^2$ | $k$ | Also omit | Starting rows | Both lists | Reduction |
|---:|---:|---:|---:|---:|---:|
| $3/4$ | 2 | 59 | 400.979 | 402.393 | 23.80% |
| $7/8$ | 4 | 83 | 400.480 | 401.838 | 48.14% |
| $15/16$ | 8 | 127 | 399.860 | 401.277 | 64.85% |
| $31/32$ | 16 | 163 | 399.497 | 400.712 | 76.23% |
| $63/64$ | 32 | 233 | 398.979 | 400.133 | 84.09% |
| $127/128$ | 64 | 307 | 398.580 | 399.575 | 89.20% |

Each padded range fits the same $2^{413}$ order check and uses 60 primes in $m$. The [order fallback](skip-half-the-starting-rows-again.md#paying-for-longer-intervals), grouping, sorting, power setup, polynomial operations, gcds and recovery still cost work. On inputs below the first threshold the existing universal schedule remains available. The conditional savings above do not apply to the whole input range.

[Lean proves the interval, lattice existence and slice inequalities](../PrimeFactors/TiltedExtent.lean) and [checks all six rounded schedules](../PrimeFactors/TiltedExtentPrice.lean). The conversion from rectangles to exceptional-row counts is a written argument with an [integer evaluation](../experiments/tilted_extent.py). [Tests](../tests/test_tilted_extent.py) check threshold boundaries, both orders, direction selection and direct row generation. Reproduce the budgets and the comparison grid with

~~~sh
python3 -m experiments.tilted_extent
~~~
