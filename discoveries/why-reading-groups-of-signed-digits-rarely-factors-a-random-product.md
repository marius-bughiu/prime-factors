# Why reading groups of signed digits rarely factors a random product

On a uniformly chosen product of two distinct 1,024-bit primes, conditioned on the product having 2,048 bits, **fewer than one in $2^{152}$** can be split by summing consecutive groups of signed digits and taking a gcd. This bound includes **all positive strides, all start positions, every interval length, and incidental successes on primes with no digit pattern**. It allows choosing the stride and endpoints after seeing the product. The previously certified large examples split quickly because they were deliberately selected. [All-stride interval theorem](../PrimeFactors/SignedMaskPopulation.lean) · [Examples that do split](when-signed-digit-groups-reveal-a-prime.md)

## Which methods does the bound cover?

For $N=pq$, write each occupied binary position as a signed term $\pm2^i$, with no adjacent nonzero digits. A binary mask selects a subset of positions. Add those signed terms and compute the gcd with $N$. A result strictly between one and $N$ is a hit. For stride $d$, an individual group selects one residue class modulo $d$. A cyclic interval selects consecutive classes, possibly wrapping around residue zero. Its complement gives the same gcd.

| Choice available to the search | Upper bound on the share of eligible products that split |
| --- | ---: |
| Any one fixed binary mask | $<2^{-183}$ |
| One mask chosen as an arbitrary function of the upper signed word | $<2^{-183}$ |
| A family of $M$ fixed masks, selected or searched after seeing $N$ | $<M\cdot2^{-183}$ for $M>0$ |
| Every cyclic interval at every positive stride | $<2^{-152}$ |
| Every individual residue group at every stride $d\ge4$ | $<2^{-195}$ |

The single-group bound uses the limited number of signed integers supported on a stride. After dividing out the lowest binary power and choosing the sign of the units digit, stride four contributes at most $3^{512}$ candidates. Each nonzero candidate can have at most two prime divisors as large as $2^{1023}$. Summing the stride-four contribution and the smaller contributions from larger strides gives the stated frequency. The interval theorem covers strides two and three by a different argument. [Single-group theorem](../PrimeFactors/SignedSliceHitPopulation.lean) · [Mask and interval theorems](../PrimeFactors/SignedMaskPopulation.lean)

## Why one mask can split so few products

Choose the mask or its complement so that it retains at most 512 positions below position 1,024. Encode a successful product using the following information.

1. Keep the product's upper signed digits as one integer $H$, by dividing those terms by $2^{1024}$. It has at most $2^{1024}+1$ possible values. Its canonical signed expansion reconstructs the complete upper part of the word. The signed lower part has magnitude less than $2^{1024}$, so $N$ lies within $2^{1024}$ of $2^{1024}H$.
2. Keep the signs on the retained lower positions. Each is zero, positive, or negative, giving at most $3^{512}$ possibilities. Together with $H$ and the mask, they determine the complete selected sum $S$.
3. For a proper gcd, $S$ is nonzero and has magnitude below $2^{2049}$. This fixed integer admits at most two different 1,024-bit prime divisors. For either such prime $p$, the interval around $2^{1024}H$ contains at most four multiples of $p$.

There are therefore at most $8(2^{1024}+1)3^{512}$ successful products for one mask. Comparing that count with the certified lower bound on the number of eligible prime pairs gives the fixed-mask result. To cover cyclic intervals, complementary intervals share a gcd, and a stride exceeding the highest exponent gives an ordinary interval or its complement. At most $\binom{2052}{3}=1{,}437{,}956{,}100$ triples of truncated endpoints and stride suffice. A union bound covers every possible choice. [Canonical upper-word encoding](../PrimeFactors/SignedMaskEncoding.lean) · [Counting argument](../PrimeFactors/SignedMaskPopulation.lean)

The encoding also permits choosing a completely different mask for every upper word $H$. The decoder already knows $H$, so this costs nothing in the counting bound. If the choice also depends on $b$ bits computed from anywhere in the product, the bound is $2^{-(183-b)}$ for $0\le b\le183$. Here $H$ is the upper part of the canonical signed expansion. At toy cutoff eight, $37{,}627=191\cdot197$ has $H=147$ and an ordinary truncated upper part of 146. A fixed rule based on $H$ yields a gcd of 191; using 146 gives gcd one. The two encodings disagree even on small examples. [Adaptive theorem](../PrimeFactors/SignedAdaptiveMaskPopulation.lean) · [Bounded adaptive checks](../experiments/signed_mask_scope.py)

## What is special about a whole digit grid?

Before carrying, a group gives an automatic multiple of one factor $p$ when all of $p$'s digits lie on a grid. Lean also proves a converse for binary masks that work under **every monomial shift**. Let $g$ be the gcd of the chosen stride $d$ and all occupied exponents of $p$. Exactly $2^g$ of the $2^d$ masks give a multiple of $p$ under every shift. They are the masks that repeat with period $g$. If $g=1$, only the empty and full masks qualify. This result applies to odd positive $p$ and concerns divisibility before carrying. A particular companion or a carry correction can still give an incidental hit. [All-shift classification](../PrimeFactors/SignedDigitSubsetMask.lean)

The proof uses a property of the nonadjacent signed expansion. A nonempty proper subset of its digits cannot sum to a multiple of the whole positive integer. The side excluding the leading digit has magnitude smaller than the integer; distinct signed powers also prevent that side from summing to zero. A universally divisible mask must consequently select every factor digit together at each shift. Since an odd factor contains position zero, this forces every occupied exponent to be a period of the mask.

## Finite checks

In the width-ten census, **24** of 1,718 eligible prime pairs split with an individual group at some stride, **179** with a cyclic interval at some stride, and **339** with some arbitrary subset of occupied digits. These counts use all distinct ten-bit primes conditioned on an actual 20-bit product. They are direct counts at that width. The exponential bounds above are for 2,048-bit products. [Reproducible census](../experiments/signed_mask_scope.py)

A small example illustrates why the interval restriction matters. At $39{,}271=173\cdot227$, selecting signed positions 0, 3 and 9 gives $519=3\cdot173$. Exhausting every cyclic interval at every stride misses both primes. Across 441 small choices of odd factor and stride, the separate all-shift test checked 32,004 masks and found exactly the 1,528 predicted by the period formula. The population result for all cyclic intervals leaves arbitrary product-dependent subsets outside its scope. [Positive control and all-shift checks](../experiments/signed_mask_scope.py)
