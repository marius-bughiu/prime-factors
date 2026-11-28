# What does widening the 3:2 band buy?

For a product of two distinct 1,024-bit primes, write the smaller prime as $p$ and the larger as $q$. We try the same weights, 3 and 2, on every product. The closer $q/p$ is to $3/2$, the shorter the list of possible values of $3p+2q$. Widening the allowed interval gives a larger population that can be proved to fall inside. It also makes the list grow.

| Allowed distance of $q/p$ from $3/2$ | Eligible prime pairs guaranteed inside | Maximum number of integer sums with weights 3 and 2 |
| --- | --- | ---: |
| $5/2^{505}$ | At least two certified examples. More than $2^{1509}$ with the true sum first, using the RH mean-square estimate. | 204,800 |
| $15/2^{505}$ | The same two examples. More than $2^{1520}$ under the stated RH estimates. | 1,843,200 |
| $2^{-38}$ | More than $2^{1983}$ by a published unconditional estimate | $2^{947}$ |
| $2^{-33}$ | More than $2^{1990}$ by the same estimate | $2^{957}$ |

Each pair in the table has a 2,048-bit product, and each count refers to the same interval on every input. The two examples were constructed in earlier experiments. Lean checks their four primality certificates, the ratio inequalities and their distinctness. The analytic rows use the indicated published estimates as explicit premises in Lean. [Certified examples](../PrimeFactors/FixedRatioBandExamples.lean) · [RH interval calculations](../PrimeFactors/QuotientStripFixedRationalPrimeBand.lean) · [Unconditional interval calculations](../PrimeFactors/FixedRatioBandUnconditionalIntervals.lean)

At radius $2^{-38}$ the covered fraction is between one in $2^{43}$ and one in $2^{36}$ (roughly one in 8.8 trillion to one in 69 billion). At radius $2^{-33}$ it is between one in $2^{36}$ and one in $2^{31}$. These fractions use a uniform choice among all sorted pairs of distinct 1,024-bit primes with a 2,048-bit product. The same published estimate bounds the size of that population between $2^{2025}$ and $2^{2026}$. [Two-sided fraction and denominator](../PrimeFactors/FixedRatioBandPopulationShare.lean)

## Two actual products in the narrow band

On the first constructed input, $3p+2q$ is the very first integer in the interval. On the second it is the 30,528th. These are exact positions when listing every integer in increasing order. They follow from the fact that the lower endpoint is the first integer at least as large as $\sqrt{24N}$. The second fixture's earlier benchmark checked just the odd labels, giving 15,264 checks. A typical pair of randomly chosen primes has no known reason to land in this band. [Exact positions](../PrimeFactors/FixedRatioBandRanks.lean) · [First fixture](../benchmarks/guided-pairs.json) · [Second fixture](../benchmarks/interior-prime-family.json)

An estimate of how primes are distributed *on average* gives a stronger first-position result. The theorem of Cully-Hugill and Dudek under RH controls a mean-square error. Combined with the unconditional count for primes in a long interval, it puts the true sum at the very first integer for more than $2^{1509}$ **distinct** eligible products in the narrow band. Among all eligible prime pairs, the resulting lower fraction exceeds one in $2^{517}$. The elementary upper fraction is below one in $2^{487}$. This allows exceptional first primes with few partners. The pointwise short-interval theorem used in the earlier analysis instead guarantees a partner for each first prime in its specified range. [First-position population](../PrimeFactors/FixedRatioFirstLabelPopulation.lean) · [Cully-Hugill and Dudek](https://arxiv.org/abs/2206.00433)

The first few labels can be studied without enumerating them. Let $z=3p+2q$ and let $B$ be a budget between zero and $z$. Once the band contains the genuine label and the stationary point survives rounding, the sum occurs within the first $B$ integers exactly when $(3p-2q)^2+B^2<2Bz$. This is a statement about the hidden prime pair. Its value here is that a count of prime pairs in a given range of $|3p-2q|$ can be converted into a count of early successes. [Exact early-stop criterion](../PrimeFactors/FixedRatioBandRanks.lean)

A count across both sides of the center raises the first-position population in the narrow band above $2^{1511}$ using the same mean-square and prime-supply estimates. More than $2^{1517}$ covered products take between 51,201 and 84,261 unscreened labels. [Distribution of the stopping position](how-long-before-the-three-to-two-sum-appears.md)

## Could different weights make the wider band cheap?

At radius $2^{-38}$, **every nonzero choice of nonnegative integer weights leaves more than $2^{942}$ integer sums** on every 2,048-bit product. This includes weights chosen after reading the entire product. The estimate counts the full integer interval before any arithmetic tests. A particular input may still succeed near its start. [Width and weight comparison](../PrimeFactors/FixedRatioWeightSeparation.lean)

For the two narrower radii, $(3,2)$ is the unique coprime pair of weights giving the shortest list. For every different weight ratio, the count plus one exceeds $2^{493}$ times the matched count plus one. The reason is arithmetic. If $2a\ne 3b$, the distance from $a$ to $3b/2$ is at least a half. This makes the width for $ap+bq$ grow at least linearly in the interval radius. With the exact weights the growth is quadratic. This comparison concerns one interval using one pair of weights throughout. [Separation theorem](../PrimeFactors/FixedRatioWeightSeparation.lean)

## How the unconditional population count works

Broadbent, Kadiri, Lumley, Ng and Wilk give explicit errors for $\theta(x)$, the sum of $\log p$ over primes up to $x$. For each first prime in a fixed part of the 1,024-bit range, take the difference between the lower estimate at $p(3/2+r)$ and the upper estimate at $p(3/2-r)$. Dividing by an upper bound on the weight of each prime gives more than $2^{974}$ possible partners at radius $2^{-38}$. The same table supplies more than $2^{1009}$ choices for the first prime. At radius $2^{-39}$ the endpoint subtraction gives a negative lower bound. How many prime pairs actually occur there is a separate question. [Broadbent et al., Theorem 1 and Table 14](https://arxiv.org/pdf/2002.11068v2#page=31) · [Lean derivation and cutoff](../PrimeFactors/FixedRatioBandUnconditionalIntervals.lean)

## Can a different square rescue the narrow search?

For the radius $15/2^{505}$, every integer in the list whose square minus $24N$ is itself a square must equal the true sum $3p+2q$. For balanced primes the other ways to group the factors of $6pq$ give sums too large to lie in the interval. This lets us count *any square hit*, even when the actual ratio lies just outside the band. An elementary count puts the fraction below one in $2^{487}$ across eligible prime pairs. Applying the published Brun–Titchmarsh interval inequality improves the upper fraction to one in $2^{491}$. [Classification of every square](../PrimeFactors/FixedRatioSquareOccurrences.lean) · [Prime-partner upper bounds](../PrimeFactors/FixedRatioPrimePartnerCap.lean)
