# How often does the product boundary predict a square?

A previous example split a deliberately chosen 2,048-bit product in one square test. The product itself passes two cutoffs that anyone can check. If we keep **only the products that pass**, how often will the same test work? Under two published prime-count estimates, **fewer than one in $2^{507}$** admitted prime pairs splits. This bound includes successful guesses outside the original interval of factor ratios. [Original one-square example](one-square-at-the-product-boundary.md) · [Lean count of admitted inputs and correct outputs](../PrimeFactors/FixedRatioEdgeDenominator.lean)

## Which inputs are counted?

Write $N=pq$ with distinct 1,024-bit primes $p<q$ and a 2,048-bit product. Put $U=2^{1024}$, $l=3/2-15/2^{505}$ and $\delta=2^{-524}$. The public window consists of products satisfying $lN<U^2\le(l+\delta)N$. Write $z_0=2U+\lfloor3N/U\rfloor$. The one-square formula tests $z_0+1$. On success, $d=\sqrt{(z_0+1)^2-24N}$ gives the two factors by exact division. Each distinct pair contributes once to the population. [Integer cutoff and decoding formula](../PrimeFactors/FixedRatioPublicEdgeContract.lean)

There are at most $(19\cdot2^{493})(21\cdot2^{491})$ correct ordered outputs in the window, by an elementary count. To divide by the number of admitted products, fix a smaller prime $p$ between $11U/16$ and $13U/16$. Look for larger partners in a short interval just above $U^2/((l+\delta)p)$. All such pairs pass the cutoffs. The reciprocal centers for different smaller primes are at least one unit apart. A mean-square bound for the error in counting primes therefore limits how many of these intervals can have few partners. More than $2^{1011}$ smaller primes each have at least $2^{489}$ qualifying partners. This gives more than $2^{1500}$ distinct admitted pairs. [Elementary numerator](../PrimeFactors/FixedRatioEdgeDecodeFrequency.lean) · [Denominator proof](../PrimeFactors/FixedRatioEdgeDenominator.lean)

Lean takes two explicit estimates as premises. The macroscopic count uses Broadbent, Kadiri, Lumley, Ng and Wilk's unconditional bounds for the Chebyshev theta function. The short-interval count uses Theorem 1 of Cully-Hugill and Dudek under RH, at $x=2^{1024}$ and relative interval width $2^{-525}$. The paper allows $x\ge10^8$ and $0<\eta\le10^{-8}$. These estimates count primes across many intervals. They leave the prime partners of a specified input unknown. [Table 14](https://arxiv.org/pdf/2002.11068v2#page=31) · [Theorem 1](https://arxiv.org/pdf/2206.00433#page=2) · [Zero-location statement studied by the RH project](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab/src/Statements.lean)

There is also a precise target for removing the RH-dependent input. Let $J$ be the integral from 1 to $U$ of $[\theta(t+\eta t)-\theta(t)-\eta t]^2$, where $\theta$ sums the logarithms of primes. The denominator and first-label frequency proofs need only $J<2^{1999}$ together with integrability and the macroscopic table. Equivalently, $J/(\eta^2 U^3)<2^{-23}$. Lean checks this weaker implication. An unconditional estimate meeting that numerical threshold at this exact width remains open here. [Finite estimate and its consequences](../PrimeFactors/FixedRatioEdgeDenominator.lean)

## What if we try nearby labels too?

On more than $2^{1500}$ admitted pairs, $3p+2q$ lies at least $U/560$ above $z_0$. This follows on the same group of smaller primes because $q<34U/35$ and $3p/U-2\ge1/16$. Multiplying gives the bound through the endpoint identity
$$
3p+2q-(2U+3N/U)=(U-q)(3p/U-2).
$$

We can also bound **every positive label** up to $z_0+B$, even if the search chooses labels after reading the product. The table gives rigorous upper bounds for the share of admitted prime pairs with any square in that range, under the same two estimates. [Offset population](../PrimeFactors/FixedRatioEdgeDenominator.lean) · [Square classification and wider-search bounds](../PrimeFactors/FixedRatioEdgeOffsetSearch.lean)

| Highest label tested | Upper bound on the share of admitted pairs |
| --- | --- |
| $z_0+2^{512}$ | Less than one in $2^{240}$ |
| $z_0+2^{960}$ | Less than one in 65,536 |

For these cutoffs $z^2<25N$ at every positive candidate label. A square in this range forces $z=3p+2q$. Since the product cutoffs imply $3pq\ge2U^2$, increasing the endpoint label by at most $B$ forces $2(U-q)^2\le Bq$. This confines the larger prime to a short terminal interval. Each possible larger prime then has a short interval of smaller partners. Counting both coordinates gives the table. The budget describes how far a label may lie above the public endpoint. An algorithm can test fewer labels or skip some by modular arithmetic. [All square allocations below the threshold](../PrimeFactors/FixedRatioSquareOccurrences.lean) · [Curvature inequality and counts](../PrimeFactors/FixedRatioEdgeOffsetSearch.lean)

## What if the guesses are far apart?

Allow a common list of $K$ integer offsets from the rounded endpoint. Choose their magnitudes, signs and spacing freely. For any single offset, its count of admitted pairs where the guessed label equals $3p+2q$ is at most $(19\cdot2^{493})(21\cdot2^{491})$. This is the same elementary absolute bound as for the original one-square guess. The rounding error must stay within a common interval of width one, which allows floor, ceiling and nearest rounding. At a genuine hit the product cutoffs give $3p>2q$ and the two exact divisions recover the primes. [Uniform bound and factor recovery](../PrimeFactors/WeightedEndpointSparseOffsets.lean)

To see why the offset's magnitude disappears, compare two candidate pairs whose true sums differ from their respective endpoints by amounts in the same unit interval. If their larger primes are $q\le q'$, then $q'-q\le13\cdot2^{497}q/U$. The range of smaller partners for a given $q$ scales as $1/q$ because of the product cutoffs. Multiplying the two counts cancels the dependence on $q$.

Under the same denominator estimates, even $2^{256}$ preselected offsets reach fewer than one in $2^{251}$ admitted pairs at their genuine sum. For $2^{500}$ offsets the share is below $1/128$. The product may select among lists. If at most $2^{256}$ lists exist and each contains at most $2^{120}$ offsets, their combined genuine-sum coverage is below one in $2^{131}$. These are limits on the shared collection of labels. Unrestricted per-product offsets could encode the true sum itself. Computing that offset cheaply is the outstanding problem. [Sparse lists and product-dependent selection](../PrimeFactors/WeightedEndpointSparseOffsets.lean)

A different allocation of the multiplier six can produce a useful square at a distant label. A proper factor obtained from splitting $6N$ corresponds to one of the four sums $3p+2q$, $2p+3q$, $6p+q$ or $p+6q$. For one fixed offset the three alternatives together contribute at most $9(2^{500}+1)$ pairs. Including them preserves the $2^{-251}$ and $1/128$ bounds for lists of sizes $2^{256}$ and $2^{500}$, respectively. These counts exclude a square that gives only 1 or $N$ as a gcd. [All four proper allocations](../PrimeFactors/WeightedEndpointOtherAllocations.lean)

Large positive offsets have a further restriction. At a fixed $q$, changing $p$ by one changes the true sum's deviation from the real endpoint by $3(U-q)/U$. Once that deviation reaches $2^{900}$, $q$ is at least $2^{900}$ below $U$. Only a short interval of smaller primes can then put the true sum at a given offset. For a floor-rounded endpoint and a preselected list of at most $2^{800}$ offsets, all at least $2^{900}+1$, fewer than one in $2^{76}$ admitted pairs yields a proper split, including the three alternate allocations. [Far-offset bound](../PrimeFactors/WeightedEndpointFarOffsets.lean)

## Two products with the same leading bits

Two previously certified 2,048-bit inputs both pass the cutoffs and have **exactly the same first 527 bits**. Apply the endpoint formula to the *entire* product in each case. The first needs a correction of 1 above $z_0$. The second needs a correction between $2^{1017}+1$ and $2^{1018}-1$. Any prediction of the correction based only on those 527 bits must miss at least one of them by $2^{1016}$ labels or more. These are two deliberately selected inputs. The argument applies to every predictor on the shared prefix and leaves open predictions using more of the product. [Prefix comparison and error proof](../PrimeFactors/FixedRatioEdgeOffsetControls.lean) · [Source products](../benchmarks/fixed-ratio-public-edge.json)

There is a smaller pair you can check directly. The products **11,573,389,697** and **11,573,389,699** differ in just one binary bit. Both pass the classroom cutoffs. Their factorizations are $90{,}073\times128{,}489$ and $106{,}877\times108{,}287$. Their weighted sums lie **160** and **10,168** labels above their respective public endpoints. [Integer and prime checks](../PrimeFactors/FixedRatioEdgeOffsetControls.lean)

## A complete small comparison

At $U=2^{17}$ the classroom version uses $l=95/64$ and $\delta=1/4096$. Of all **9,833,320** sorted distinct 17-bit prime pairs with a 34-bit product, **2,802** pass these scaled cutoffs. Two independent enumerations agree on every admitted product. The first public label splits five pairs. Only the original worked example also lies inside the specified ratio interval. The other 2,797 give nonsquares. [Enumeration and product-only readout](../experiments/fixed_ratio_edge_census.py) · [Exact product list for the five first-label splits](../tests/test_fixed_ratio_edge_census.py)

| Consecutive labels starting at $z_0+1$ | Admitted products split | Square roots with stopping at the first split |
| ---: | ---: | ---: |
| 1 | 5 | 2,802 |
| 2 | 11 | 5,599 |
| 4 | 12 | 11,181 |
| 8 | 27 | 22,326 |

Lean checks each of the 27 successful decimal inputs, both prime factors, their product and their exact decoding at the reported offset. The complete census and its measured work come from the bounded enumeration. Both the bit width and the window parameters differ from the full-size case. [Lean certificates](../PrimeFactors/FixedRatioEdgeCensus.lean) · [Reproduce with python3 -m experiments.fixed_ratio_edge_census --check](../experiments/fixed_ratio_edge_census.py)

## Dropping the product cutoffs

One might round $bU+aN/U$ for every eligible product, hoping to guess the weighted sum $ap+bq$. The exact error, multiplied by $U$, is $(U-q)(ap-bU)$. For any fixed positive integer $a$ and nonnegative integer $b$, fewer than one in $2^{990}$ eligible pairs has the true sum within one unit of that expression. For $(a,b)=(3,2)$ the cap is one in $2^{991}$, and choosing a nearest integer tightens it to **one in $2^{992}$**. These upper bounds count all eligible products and use elementary estimates. At a true label the root is $|ap-bq|$. Recovering the primes requires associating the resulting weighted factors with the correct weights. [All-product upper bounds and exact root identity](../PrimeFactors/WeightedEndpointAllProducts.lean)

There is a family where nearest rounding is guaranteed to succeed. Fix the already certified prime $q=U-26{,}096{,}496{,}244{,}809{,}999$. Take any prime $p$ within $7\cdot2^{964}$ of $\lfloor2U/3\rfloor$. The error is strictly less than one half, so every nearest-integer convention gives the genuine sum. A previously certified smaller prime supplies one example unconditionally. Under the repository's finite prime-count estimates from Schoenfeld under RH, this family has more than $2^{958}$ pairs, and the success share for nearest rounding on the whole population exceeds $2^{-1070}$. All the guaranteed pairs here share one public larger factor, which can also be tested by direct division. [Selected family and frequency interval](../PrimeFactors/WeightedEndpointKnownPrime.lean) · [Explicit prime-count premise](../PrimeFactors/InteriorBatchPopulation.lean) · [Schoenfeld, Corollary 1](https://doi.org/10.1090/S0025-5718-1976-0457374-X)
