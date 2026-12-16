# Evaluate the collision polynomial with one series inverse

A small search for the factors of **11,433,005,050,000,273** used 537 candidate positions. Testing them against the search polynomial took **551 packed integer multiplications**, down from **3,100**. The answers agreed at all 537 positions. The new method also processed fewer coefficients and still shared the [repeated portions of the table](tilted-periods.md).

This saves work in one part of the search. It leaves the number of candidate positions and the number of factor guesses unchanged. The general 2,048-bit search remains impractical.

[Lean proof](../PrimeFactors/TiltedMoments.lean) · [Calculation](../experiments/tilted_moments.py) · [Tests](../tests/test_tilted_moments.py)

## What changes during evaluation

After handling exact matches, take $F$ to be the polynomial whose roots are the remaining distinct giant keys. We need $F(x_i)$ at each of the $B$ baby keys. The previous evaluator divides polynomials along the whole tree, using successive approximations to a reciprocal at every sufficiently large division. We now compute one reciprocal at the root and pass short sequences of coefficients to the children by multiplication.

This is a form of the classical scaled remainder tree. See [Bostan, Lecerf and Schost, *Tellegen’s Principle into Practice*](https://cs.uwaterloo.ca/~eschost/publications/p33-bostan.pdf) and the [FLINT overview of multipoint evaluation](https://flintlib.org/doc/algorithms/polynomials/subproduct-tree.html). The implementation uses the repository's [packed multiplication](../experiments/wide_modulus.py). We show how to reuse the same subtree when all its keys are multiplied by a common power. All the identities below work modulo a composite integer, including when points repeat.

Put $G=\deg F$ and $T=\max(G,B-1)$. Write

$$
P(t)=\prod_i(1-x_i t),\qquad F^*(t)=\sum_{j=0}^G F_j t^{T-j}.
$$

Since $P(0)=1$, start at $a=1$ and repeatedly replace $a$ by $a(2-Pa)$, truncating to the next precision. Each update squares the error $1-Pa$. If $T>G$, the numerator already contains $t^{T-G}$, so only $G+1$ reciprocal coefficients are needed. Form $H=aF^*$ through degree $T$.

A node with $d$ leaves receives the coefficients of degrees $T-d+1$ through $T$. To enter one child, multiply by the product of $(1-x_i t)$ for all leaves in its sibling. If the sibling has $e$ leaves, retain just the last $d-e$ needed coefficients, those at degrees $T-d+e+1$ through $T$. Coefficients below the parent window cannot contribute, since the sibling has degree at most $e$. In the local array this is the slice $[e,d)$ of the convolution. The code counts the entire packed multiplication, including discarded coefficients.

At a leaf $x$, the missing factors have multiplied back in. The coefficient we retained is

$$
[t^T]\frac{F^*(t)}{1-xt}=\sum_{j=0}^G F_j x^j=F(x).
$$

The formal proof uses finite coefficient identities throughout.

## Reusing a translated subtree

Suppose the stored subtree has keys $x_i$ and its actual occurrence uses $c x_i$. The coefficient of degree $i$ in each actual sibling polynomial is multiplied by $c^i$. Instead of changing every sibling, multiply the entry at degree $T-j$ of the incoming sequence by $c^j$ for $0\le j<d$.

Indeed, the term contributed by sibling coefficient $i$ uses the entry indexed by $j+i$. The multiplier there is $c^{j+i}=c^j c^i$, which produces exactly the required sibling multiplier and leaves the child normalized by $c^j$. Further translations multiply the scales. At the leaf $j=0$ the scale is one. This needs no division by $c$.

Lean checks the Newton error, the prepared coefficients under a truncated inverse identity, the sibling step, the shift law, and the final leaf identity. The Python traversal, precision choices, packed arithmetic and operation counts are checked separately.

## Replay and cost

Run `python3 -m experiments.tilted_moments`. Use the earlier [period replay](tilted-periods.md) with $P=2^{27}$, $m=385$, selected primes 11 and 7, and base 2. On the new product, 847 order gcds precede 112 distinct rows, 124 giant keys and 537 baby positions. The gcd at position 718 gives **111,000,007**. The complementary factor is **103,000,039**. The baseline comparisons are verification work.

| Evaluation work | Shared tree with division | Shared tree with sibling products |
| --- | ---: | ---: |
| Packed integer multiplications | 3,100 | 551 |
| Coefficients extracted from products | 28,331 | 15,322 |
| Bytes in the two packed inputs, summed over calls | 442,695 | 228,562 |
| Ordinary multiplications at leaves | 1,075 | 536 |
| Ordinary multiplications for translations | 1,328 | 1,378 |
| Gcds after evaluation | 537 | 537 |

With $B$ leaves the new evaluator has $B-1$ internal nodes. Each uses two packed products except that a pair of leaves uses two scalar multiplications. The root needs $2\lceil\log_2(G+1)\rceil+1$ packed products, counting both products in each Newton step and the final numerator product. For an internal split with $a$ and $b$ leaves using packed products, the two full convolutions output $3(a+b)$ coefficients together. These charges count every occurrence of a repeated subtree. The earlier product-tree construction cost remains separate.

For the comparison, a monic division of an input with $f$ coefficients by a polynomial of degree $d$ keeps exactly $\min(d,f)$ slots. For $f>d>1$ it needs $f-d$ reciprocal coefficients. At current precision $s$ and target precision $t=\min(2s,f-d)$ the two Newton products have input lengths $(\min(d+1,t),s)$ and $(s,t)$. There are two further products to extract the quotient and subtract the multiple. The reference counters use the actual multiplications in the bounded replay. The large calculation instead sums the sizes by tree level, including odd branches, and the tests compare these two counting methods.

For a larger arithmetic check use the [ten-width phase schedule](tilted-phases.md), before any extra digits. Let $A_j$ be the number of first-period residues with score $j$, $w_j$ their width, $c_j$ the number of blocks and $U_j$ the bound on rows with at least $j$ failed tests. The calculator takes the unrounded schedule from [the phase certificate](../experiments/tilted_phases.py) and sets

$$
 B=\sum_j A_j w_j,\qquad G=c_0 U_0+\sum_{j\ge1}(c_j-c_{j-1})U_j.
$$

This compares both algorithms at the same $B\approx 2^{401.365}$ and $G\approx 2^{402.212}$. Every figure below is a total divided by $B$. The actual giant polynomial can have lower degree because rows can merge or match globally.

Per baby, the earlier evaluator uses about 6.00 packed multiplications and extracts 4,125.325 coefficients. The new one uses about 1.00 packed multiplication and extracts 1,246.596 coefficients. Both use about 17.740 scalar multiplications per baby for shifts. These are size-dependent operation counts at the stated degree, with no full-size tables materialized. They do not predict a runtime ratio. For a small degree relative to the number of points, direct evaluation or the original remainder tree may be preferable.
