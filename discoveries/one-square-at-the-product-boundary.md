# One square test at the product boundary

A formula computed from a 2,048-bit product recovers both prime factors of a **deliberately constructed input** in one square test. An increasing search through the same 3:2 sums would reach the answer on its **819,200th** raw candidate. Ordinary Fermat search on that input would first succeed after about $3.027\times10^{306}$ midpoint tests. Lean verifies the two returned 1,024-bit numbers are prime and their product equals the independent decimal input. [Input and three reproducible results](../benchmarks/fixed-ratio-public-edge.json) · [Prime certificates, exact rank and Fermat count](../PrimeFactors/FixedRatioDyadicExample.lean)

## What the product tells us

Write $U=2^{1024}$, the strict upper bound for either prime, and let $N=pq$ with $p<q$. Consider the fixed interval of ratios of radius $15/2^{505}$ around $3/2$. Let $l=3/2-15/2^{505}$ be its lower endpoint. When the public product lies in the window
$$
 lN<U^2\le(l+2^{-524})N,
$$
there is at most one label worth checking for a square anywhere in that row. The label depends only on the product:
$$
 z=2U+\lfloor 3N/U\rfloor+1.
$$

Check whether $z^2-24N$ is a nonnegative integer square. On a row hit, let $d$ be its nonnegative square root. The smaller factor is $(z+d)/6$ and the larger is $(z-d)/4$. The proof establishes their order. A square outside the row can also yield an actual factorization, as one of the controls below illustrates. [One-label theorem](../PrimeFactors/FixedRatioPublicEdge.lean) · [Row membership, exact integer window and decoding contract](../PrimeFactors/FixedRatioPublicEdgeContract.lean)

The identity behind the formula compares the true sum with what it would be at the known endpoint $q=U$:
$$
 3p+2q-\left(2U+\frac{3N}{U}\right)=(U-q)\left(\frac{3p}{U}-2\right).
$$
For a genuine sum in the row, the public window places both factors close enough to their respective endpoints that the right-hand side is strictly between zero and one. There is only one possible integer in that gap. Over the whole window, whenever the row has a square, its original rank is either **819,200 or 819,201**. Above the upper product cutoff, no square occurs in this row. [Endpoint inequality](../PrimeFactors/FixedRatioPublicEdge.lean) · [Two ranks and product cutoff](../PrimeFactors/FixedRatioPublicEdgeBounds.lean)

## How rare is it?

Among all sorted pairs of distinct 1,024-bit primes with a 2,048-bit product, fewer than **one in $2^{1029}$** pass the public window and are correctly recovered by the displayed formula. This includes successful splits outside the row. To obtain the bound, the proof first shows that even the two integer divisions can return both correct factors only if the public label equals their genuine sum. That confines the larger prime to the last $13\cdot2^{497}$ integers below $U$. For each larger prime, a second short interval confines the smaller one. Counting candidates coprime to small primes gives the bound. The denominator is all eligible prime pairs, including those outside the window. The numerator and all-pairs frequency bound require no RH estimate. The formula has no guarantee of recovering a general balanced semiprime. [All correctly decoded pairs and denominator](../PrimeFactors/FixedRatioEdgeDecodeFrequency.lean)

A subsequent count asks how often the formula works among products that pass both cutoffs. Under the stated prime estimates, fewer than one in $2^{507}$ of those admitted pairs splits. [Conditional frequency and complete small comparison](how-often-the-public-boundary-predicts-a-square.md)

## Three full-size controls

All three inputs have two certified prime factors and pass both public cutoffs. For each, the replay reads the decimal product, forms the label above, tests a single discriminant, and checks any proposed split by multiplication. Expected factors are used only after that calculation. The independent Lean proofs also check primality. These cases were selected to distinguish three possible outcomes. [Product-only replay](../experiments/fixed_ratio_public_edge.py) · [Decimal inputs](../benchmarks/fixed-ratio-public-edge.json) · [All three certificate proofs](../PrimeFactors/FixedRatioDyadicExample.lean) · [Download the checked replay certificate](https://marius-bughiu.github.io/prime-factors/proofs/fixed-ratio-public-edge.lean)

| Selected input | One square test | What happens in the fixed row |
| --- | --- | --- |
| Both primes chosen near the boundary | Returns both prime factors | The public label is the unique square-producing label, at rank 819,200 |
| Same larger prime and a different smaller prime | Returns both prime factors | The successful label lies outside the row, and the row contains no square |
| Different larger prime and a new smaller prime | Nonsquare, product stays unresolved by this test | No square occurs in the row |

The positive construction chose primes on arithmetic progressions with enough known factors in each predecessor for an order-based primality proof. The miss uses a previously certified larger prime. These choices make the three mathematical outcomes checkable and provide no estimate of how often a randomly selected product will split.

## A worked example with smaller numbers

For $N=11{,}572{,}127{,}519$, use the analogous classroom window with $U=2^{17}$, radius $1/64$ and window parameter $1/4096$. The formula gives $z=527{,}009$. Its discriminant is $7{,}425{,}625=2{,}725^2$. The two divisions return **88,289** and **131,071**. This is rank 8 in the original sequence. The ordinary Fermat benchmark for the same product uses 2,107 checks. [Lean example](../PrimeFactors/FixedRatioPublicEdgeBounds.lean) · [Ordinary baseline](../benchmarks/cases.json)
