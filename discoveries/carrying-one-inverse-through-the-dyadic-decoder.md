# Carrying one inverse through the dyadic decoder

For the chosen product **1,342,332,931 = 40,961 × 32,771**, the width-8,192 decoder previously used 85 modular inverse lift tests to choose ten Jacobi-prefix questions. Carrying the inverse forward reduces that count to **11**. It requests exactly the same ten bits in exactly the same order and returns the same factor endings, 1 and 3 up to swap and common sign. Lean checked the new run independently and proved agreement for every input and every oracle. [Cached decoder and controls](../PrimeFactors/CachedAdaptiveDyadicPair.lean) · [Original direct decoder and control](../PrimeFactors/DirectAdaptiveDyadicPair.lean)

## Why the inverse carries over

At width *h*, let *a* be the decoder’s canonical first ending and let *u* be its inverse, with both below *h*. To move to width 2h, test whether *au* is 1 modulo 2h. If so, retain *u*. Otherwise, use *u* + *h*. Adding *h* to the inverse toggles the new product bit because *a* is odd. This gives the unique inverse *v* of *a* modulo 2h.

The chosen reading leaves the first coordinate at *a* or changes it to *a* + *h*. In the former case the next cached inverse is *v*. In the latter it is (*v* + *h*) mod 2h, since (*a* + *h*)(*v* + *h*) ≡ *av* modulo 2h for odd *a* and *v* and even *h*. Both branches retain a canonical inverse for the following doubling. [Lift and cache invariant](../PrimeFactors/CachedAdaptiveDyadicPair.lean)

## What the counts include

For a width 2ᵉ with *e* ≥ 2, the new entry point performs exactly *e* − 2 inverse lift tests, one at each doubling starting from width four. It uses a fixed number of additional arithmetic operations per level. At width *h* the tested product is below *h*². The other selector arithmetic has the same bounds as before, including a product below the cube of the final width when predicting the answer at a proposed site. Beyond the already retained row and request history, the state holds one inverse smaller than the current width. The history contains at most *e* − 2 indices, each smaller than a quarter of the final width. [Cache, operand and query bounds](../PrimeFactors/CachedAdaptiveDyadicPair.lean) · [Selector arithmetic](../PrimeFactors/DirectAdaptiveDyadicPair.lean)

| Product and grid width | Requested numerators in chronological order | Recomputed inverse tests | Cached inverse tests |
| --- | --- | ---: | ---: |
| 35 at width 64 | 12, 14, 5 | 15 | 4 |
| 1,342,332,931 at width 8,192 | 1,536, 1,792, 1,408, 1,472, 1,376, 1,392, 1,368, 1,372, 1,366, 1,367 | 85 | 11 |
| Public remainder 3 at width 8 | No requests | 0 | 1 |

The last row shows the cost of maintaining the invariant on a short run that never needs an inverse for query selection. In the large control, the farthest requested sum still ends at integer position 293,635,328. The improvement reduces local arithmetic for choosing indices; the cost of acquiring the supplied prefix bits is the same. [Computed controls](../PrimeFactors/CachedAdaptiveDyadicPair.lean) · [Cost of the large prefix](how-to-choose-a-dyadic-prefix-without-scanning-the-grid.md)
