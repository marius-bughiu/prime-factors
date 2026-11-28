# Can a line predict the sum of two primes?

If we knew the sum $s=p+q$ as well as the product $N=pq$, we could find both primes from their difference, $\sqrt{s^2-4N}$. How often can a formula as simple as $s\approx\alpha N+\beta$ supply the sum? **Every fixed straight line, even with arbitrary real coefficients, comes within one of the true sum on fewer than one in $2^{985}$ eligible products.** Here an eligible product has exactly 2,048 bits and two distinct 1,024-bit prime factors. The count lists each product once, with $p<q$. A prediction within one also counts when it misses the exact integer. [All-product bound](../PrimeFactors/AffineProductCoverage.lean) · [Definition of the population](../PrimeFactors/MixedPrefixSample.lean)

## What three known products can tell us

Two products with known sums determine a line through both. A third asks whether that line predicts anything new. Plot the three points in order of increasing product and draw the line through the outer two. Measure the vertical distance from this line to the middle point. **Half that distance is the smallest possible worst error** over the three points. Shifting the line halfway toward the middle point attains this error on all three. [Sharp three-point formula](../PrimeFactors/AffineProductControls.lean)

We used three previously certified, deliberately constructed products from the public-boundary experiment. Two share their larger prime. The third uses a different pair. For their ordinary sums, the smallest possible worst error lies strictly between $2^{1017}$ and $2^{1018}$. For the weighted sum $3p+2q$, it lies strictly between $2^{1016}$ and $2^{1017}$. The certificate also allows each product to choose whichever of $3p+2q$, $2p+3q$, $6p+q$ or $p+6q$ makes the line look best. All $4^3=64$ choices still have worst error above $2^{1016}$. These four sums arise from splitting $6N$ into two integers whose factors reveal one of the original primes through a greatest common divisor. [Three-product certificate](../PrimeFactors/AffineProductControls.lean) · [Source products and selection](../benchmarks/fixed-ratio-public-edge.json) · [Prime certificates](../PrimeFactors/FixedRatioDyadicExample.lean)

## How the full-size count works

Imagine fixing $p$ and varying $q$. The error in predicting $ap+bq$ by $\alpha pq+\beta$ changes by $(b-\alpha p)(q_2-q_1)$ between two partners. If both errors have size at most $R$, they can differ by at most $2R$. So a single $p$ can fit many widely spaced partners only when $\alpha p$ is close to $b$. The proof counts how many values of $p$ can fit at least one partner, at least two, and so on. It even allows a different intercept at each $p$ in this counting step. The resulting integer bound covers every eligible prime product. [Partner counts and harmonic sum](../PrimeFactors/AffineProductPopulation.lean)

The following bounds hold for any one fixed line and any one fixed weighted sum $ap+bq$ with nonnegative integer $a$ and positive integer $b$. Each share uses the entire eligible population as its denominator. The bounds are unconditional. [Full-width fractions](../PrimeFactors/AffineProductCoverage.lean)

| Allowed absolute error | Share of products within that error |
| --- | --- |
| $1$ | Less than $2^{-985}$ |
| $2^{40}$ | Less than $2^{-945}$ |
| $2^{960}$ | Less than $2^{-25}$ |

A product may also choose among a fixed collection of lines. Even allowing $2^{40}$ lines, an error of $2^{40}$ around each, and any of the four useful sums for $6N$, fewer than one in $2^{903}$ eligible products succeed. This bound counts the union, so a product can choose its most favorable line and allocation. [Finite collections and proper splits](../PrimeFactors/AffineProductCoverage.lean)

The three controls came from a much narrower window with two public cutoffs on the product. Restricting the denominator to eligible pairs in that window gives a separate bound below $2^{-463}$ for one fixed line and weighted sum at unit error. This fraction assumes the repository’s two explicit prime-count estimates for the size of that smaller population. [Window fraction](../PrimeFactors/AffineProductCoverage.lean) · [Denominator and analytic assumptions](../PrimeFactors/FixedRatioEdgeDenominator.lean)

## How much can a smooth curve gain?

A curve can change slope. Write $U=2^{1024}$. Suppose the slope of a fixed function $F$ changes by at most $4|x-y|/U^3$ between any two product values $x,y$ in $[U^2/2,U^2]$. Split that interval into $2^{511}$ equal pieces. On each piece the tangent through the midpoint predicts $F$ to within one unit, including at both endpoints. Whenever $F$ predicts the true sum to within one, its tangent on that piece comes within two. Counting the tangents gives a share below $2^{-473}$ for any one fixed weighted sum, or below $2^{-471}$ when all four useful sums for $6N$ count. The familiar estimate $2\sqrt N$ meets this smoothness condition. [Midpoint approximation and full-width counts](../PrimeFactors/CurvedProductPrediction.lean)

Each further bisection doubles the number of lines and allows the slope to change four times as fast. After 450 bisections the allowed rate has grown by $2^{900}$. At unit error the corresponding shares are still below $2^{-23}$ for one fixed weighted sum and $2^{-21}$ for any of the four. A differentiable predictor reaching either corresponding share must change slope faster somewhere. Fast variation alone supplies no guarantee of an accurate sum. [Refined bounds and necessary variation](../PrimeFactors/CurvedProductPrediction.lean)

## A line that succeeds exactly

For products sharing a known prime $Q$, the line $N/Q+Q$ returns the ordinary sum exactly. With $Q=13$, it gives 20 for $91=7\cdot13$ and 24 for $143=11\cdot13$. The coefficient $1/Q$ supplies the shared factor. At full size, take $Q$ to be the largest 1,024-bit prime. Lean proves that this one line is exact precisely on eligible products having $Q$ as their larger factor. There are more than $2^{1011}$ such products, accounting for **more** than one in $2^{1013}$ eligible products. Thus a formula can have many exact successes while covering a small share. [Known-prime construction, exact criterion and population](../PrimeFactors/AffineProductExamples.lean)

## The best fit on every small product

For each width below, we enumerated every pair of distinct primes of that width whose product has twice that width. We used the known factors to fit the best line separately for each target and width. The entries give the largest counts attainable by any real line at absolute error at most one. [Census and fitted coefficients](../benchmarks/affine-product-census.json) · [Experiment](../experiments/affine_product_census.py)

| Prime bits | Product bits | Eligible products | Best for $p+q$ | Best for $3p+2q$ |
| --- | --- | ---: | ---: | ---: |
| 7 | 14 | 42 | 29 | 18 |
| 8 | 16 | 148 | 63 | 54 |
| 9 | 18 | 543 | 134 | 103 |

The sweep covers every real slope and intercept through a finite set of candidates. Translate a successful line upward until it touches the top of one point's allowed error interval. Keeping that contact, every other point restricts the slope to a closed interval. When at least two points fit, some lower endpoint retains all successes. The experiment sorts these endpoints with exact integer comparisons and rescores the winning line using rational arithmetic. Lean proves why the candidates suffice and why the comparisons preserve ties. The six reported counts come from the Python replay. [Completeness proof](../PrimeFactors/AffineProductFit.lean) · [Independent small-case tests](../tests/test_affine_product_census.py)

The saved lines were chosen with the answers available. For a transfer check, the experiment froze the 8-bit lines, halved their slopes and doubled their intercepts to account for the change in scale. On the 9-bit primes they came within one on **103 of 543** ordinary sums and **59 of 543** weighted sums. Refitting on the 9-bit labels gives the larger counts in the table. Replay the six exhaustive fits with `python3 -m experiments.affine_product_census --check`. [Transfer results and replay data](../benchmarks/affine-product-census.json)
