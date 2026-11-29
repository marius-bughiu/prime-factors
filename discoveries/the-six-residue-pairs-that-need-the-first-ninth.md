# Six residue pairs need the first point above one ninth

Let the grid width be `W = 64 × 2ᵏ`. Suppose two odd factors have product congruent to 1 modulo 8. The public information is their product modulo W and the parity of the Jacobi prefix at each requested grid position. Orient their sum by choosing its sign so that it equals 2 modulo 8, then take the result modulo 32.

Exactly six ordered pairs of residues modulo W can still have a rival with a different answer after *every* numerator strictly below W/9 has been read. The public product of all six is 9 modulo W. All six give zero at every earlier point. The first numerator above W/9 separates them. Here a minus sign denotes a negative residue modulo W. [All-width proof](../PrimeFactors/NinthPrefixExceptionalStates.lean)

| Ordered factor residues | Oriented sum modulo 32 | Parity at the first numerator above W/9 |
| --- | ---: | ---: |
| (1, 9), (9, 1), (−1, −9), (−9, −1) | 10 | 0 |
| (3, 3), (−3, −3) | 26 | 1 |

For example, at W = 128, all six give zeros through numerator 14. At numerator 15 the first group still reads zero, while the second reads the parity of ⌊9 × 15 / 128⌋ = 1. The entries describe residues of the two factors. Two distinct primes can both be 3 modulo 128. [Relation between the measured prefix and the residue calculation](../PrimeFactors/TripledDyadicPrefix.lean)

## Why no other pair can need the last point

At width 64, a checked finite table leaves just these two shapes when the answers differ. At each doubling, the public product and two extra early parities rule out every lift except the original small representatives. The new proof keeps track of which coordinates were swapped and whether both signs were reversed. It therefore recovers the original pair of residues at full width. This argument only uses the earlier sparse schedule. For every other pair, that schedule already fixes the answer. [Width-doubling argument](../PrimeFactors/NinthPrefixRefinement.lean) · [Original-coordinate classification](../PrimeFactors/NinthPrefixExceptionalStates.lean)

For the converse, the exact parity at any proper numerator j is zero on the four-pair group and ⌊9j/W⌋ modulo 2 on the two-pair group. These formulas agree below one ninth and differ at ⌊W/9⌋ + 1. Both groups have the same public product, so no earlier observation on this grid can distinguish their answers. [Exact profiles](../PrimeFactors/NinthPrefixExceptionalStates.lean)

## Frequency under uniform residue sampling

There are W/2 odd choices for the first coordinate. Given that choice, the second must have the same residue modulo 8 and has W/8 choices. Conditioning further on public product 9 leaves exactly one possible second coordinate for each odd first coordinate, since that coordinate is invertible modulo W. The exact proportions requiring the final point are therefore **96/W²** among eligible ordered pairs and **12/W** conditional on public product 9. [Population counts](../PrimeFactors/NinthPrefixExceptionalStates.lean)

| Grid width | Among eligible ordered pairs | Given public product 9 |
| ---: | ---: | ---: |
| 64 | 6/256 | 6/32 |
| 128 | 6/1,024 | 6/64 |
| 256 | 6/4,096 | 6/128 |

For a particular product N, the prefix parities still have to be evaluated. A direct scan reaching the last numerator J evaluates Jacobi symbols through ⌊JN/W⌋, with J/W just above 1/9. The fractions above use a uniform distribution on ordered residue pairs. Frequencies in finite intervals of actual primes require separate estimates. [Width-128 prime-population analysis](../PrimeFactors/NinthStoppingPrimeFrequency.lean)
