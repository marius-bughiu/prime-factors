# Choosing a dyadic prefix without scanning the grid

At width 8,192, two public candidate rows can agree at every numerator from 0 through 1,366. The previous selector checks all 1,368 positions through the first difference. A direct arithmetic rule selects numerator **1,367** after at most 13 modular inverse steps. Both methods then request the same single Jacobi-prefix parity. This example separates the work of **choosing the question** from the work of **answering it**. [Executable selector and checked control](../PrimeFactors/DyadicQuarterSeparator.lean)

## Choosing a numerator

Write the new width as *D* = 2h, where *h* = 2ᵏ and *k* ≥ 2. At the previous width, the pair of factor endings is known up to swapping and common negation. The public product bit at the new width leaves two candidate representatives, (A, B) and (A + h, B + h). Their three-floor expressions predict the answer at any numerator without querying the original product. If the predictions at 1 differ, the selector returns 1. [Two-lift theorem](../PrimeFactors/AllOddDyadicProfiles.lean) · [One-query decoder](../PrimeFactors/AdaptiveDyadicPair.lean)

Suppose the two predictions at 1 agree, and write *a* = A mod h and *b* = B mod h. For any odd numerator *j*, the predictions differ precisely when *ja* and *jb* lie in opposite halves modulo 2h. If *a* = *b* or *a* + *b* = *h*, all numerators give identical predictions. Otherwise there is a direct way to put the two products in opposite halves. [Shift identity and exhaustive cases](../PrimeFactors/DyadicQuarterSeparator.lean)

1. Compute *u* = *a*⁻¹ modulo 2h and *c* = *bu* mod 2h. If *c* ≥ *h*, the multiplier *u* already works. It sends *a* to 1 and *b* into the upper half.
2. Otherwise set *v* = min(*c*, *h* − *c*). In this branch, *v* is odd and satisfies 3 ≤ *v* < *h*/2. Take the smallest odd integer *t* strictly greater than ⌊h/v⌋. Then *t* < *h* and *h* < *tv* < 2h. Multiplying by *tu* sends *a* to *t* and *b* into the upper half, since *c* and *h* − *c* have the same half indicator at every odd multiplier.
3. Reduce the multiplier modulo *h* to *i* and take min(*i*, *h* − *i*). This preserves the difference of the two half indicators and gives a positive odd numerator strictly below *D*/4. [Constructive proof](../PrimeFactors/DyadicQuarterSeparator.lean)

## Running the full decoder

The forward decoder starts from the known product modulo four and applies this selector at each doubling. It records each request directly on the final grid. At width 64 and product 35 = 5 × 7, it asks for numerators **12, 14 and 5**, in that order. The earlier linear selector asks for **12, 6 and 5**. Both return (57, 59), which are −7 and −5 modulo 64. The direct computation executes 15 modular inverse lift tests across the four doublings. [End-to-end control](../PrimeFactors/DirectAdaptiveDyadicPair.lean)

At width 2ᵉ, for *e* ≥ 3, at most *e* − 2 supplied parities suffice; the bound is *e* − 3 for public products congruent to 3 or 5 modulo eight. Every recorded numerator is positive and strictly below the first quarter. The decoder carries the public width forward, prepends each requested index once, and uses a constant number of additional arithmetic operations per level outside its inverse computation. Its work counter satisfies **2 × inverse tests + 6 ≤ e(e + 1)**. The stored coordinates stay below the current width. Outside the initial reduction of the input, the local three-factor prediction uses a product below the cube of the final width. Agreement on just the requested parities fixes the returned coordinates, the trace and the work count. [Decoder, correctness and work bounds](../PrimeFactors/DirectAdaptiveDyadicPair.lean)

The chosen primes 40,961 and 32,771 multiply to 1,342,332,931. At width 8,192 the public remainder is 3. Ten requested parities, all zero, identify the endings 1 and 3 up to swap and common sign. The last request is the long first-difference example above. The decoder uses 85 inverse tests in total. Obtaining the readings by one increasing scan reaches position 293,635,328, while the ordinary midpoint search found these chosen factors in 229 square tests. [Certified decoder run](../PrimeFactors/DirectAdaptiveDyadicPair.lean)

## Costs and controls

The implemented inverse starts modulo one and lifts one binary digit at a time. At each step a single modular product test chooses between the old inverse and the old inverse plus the current modulus. For a fine width of 2ᵏ⁺¹ this requires exactly *k* + 1 such steps when the inverse branch runs. Each multiplication tested during inversion has product strictly below *D*². The other selection operations use a fixed number of multiplications, divisions, comparisons and remainders on integers with bit length proportional to log₂ *D*, after reducing the two supplied representatives. Across successive doublings to width 2ᵉ, recomputing each inverse from scratch takes at most 3 + 4 + ⋯ + *e* inverse steps. These are counts of local arithmetic operations; they exclude the cost of obtaining the requested parity. [Inverse implementation and operand bound](../PrimeFactors/DyadicQuarterSeparator.lean)

| Fine width | Candidate (A, B) | Direct selector | Checked comparison |
| --- | --- | --- | --- |
| 8,192 | (1, 3) | 1,367 | Every smaller numerator agrees. |
| 8,192 | (5, 7) | 819 | Numerator 587 would also distinguish the rows. |
| 8,192 | (5, 4,091) | No query | The two readings agree at every numerator. |

The second control shows a tradeoff. An earlier separating numerator can cost less to evaluate by summing Jacobi symbols from 1 through ⌊jN/D⌋. The direct rule guarantees a distinguishing site below the first quarter and may choose a later one. It reduces the local search cost while leaving the computation of the signed Jacobi-prefix parity as the outstanding expense. [Checked comparisons and one-step selection](../PrimeFactors/DyadicQuarterSeparator.lean)
