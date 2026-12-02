# How far can the odd grid be shortened if some ambiguity is allowed?

Take any positive integer H and any odd prime grid denominator d. Stop after **floor(d/H) sites**. For a fixed unit product and any observed sequence of Jacobi-prefix parities, **at most 480H² ordered first endings modulo d survive**. The second ending is fixed by the product and the first ending. The constant depends only on the chosen scan fraction. The last character inside any of the acquired prefixes is at most **floor(N/H)**, including integer rounding. [All-fractions theorem](../PrimeFactors/OddPrefixFejerResonance.lean) · [Physical endpoint](../PrimeFactors/OddPrefixFejerWindow.lean)

| Largest character index | Number of supplied prefix parities | Certified maximum surviving first endings |
| --- | ---: | ---: |
| floor(N/4) | floor(d/4) | 7,232 |
| floor(N/5) | floor(d/5) | 11,312 |
| floor(N/H) | floor(d/H) | 480H² |

The first two rows use slightly shorter Fourier windows than the general formula. For example, at d=65,537 there are 65,536 possible first endings before the readings. The fifth-grid bound leaves at most 11,312 after 13,107 readings. These are worst-case upper bounds for every attainable observation, and the factor endings of an individual input can remain ambiguous. [Numerical bounds](../PrimeFactors/OddPrefixFejerResonance.lean)

## Why the answer can stay bounded as d grows

The proof compares two candidate pairs. Their four sine values define a signal whose sign detects a disagreement of their prefix parities. To emphasize the early part of the grid, use a Fejér kernel, the squared absolute value of a sum of L consecutive unit complex phases. Its central Fourier coefficient is L. On the omitted part of the circle, the geometric sum and a lower bound on chord length give a kernel value at most H²/4, independently of L. Choosing L=6H² gives enough separation between these two quantities for the squared-signal estimate. [Sign identity](../PrimeFactors/OddPrefixSineSites.lean) · [Window proof](../PrimeFactors/OddPrefixFejerWindow.lean) · [Fejér’s original paper](https://geodesic.mathdoc.fr/item/MAN_1904__58_158116/)

If two rows survive the scan, a subset sum of their four endings must then land in a short explicit interval modulo d, or an even signed sum must reach a short list of even offsets. Once the first row and the public product are fixed, each condition on the competing row becomes an equation of degree at most two in its first ending. Counting their roots gives the bound. A separate count handles the rows for which a subset condition involves only the reference pair. [Resonance alternatives](../PrimeFactors/OddPrefixFejerResonance.lean) · [Uniform count over actual observation classes](../PrimeFactors/OddPrefixWindowCompetitors.lean)

Taking H large makes the maximum fraction as small as desired. Computing all the stipulated parities still costs work, and the theorem counts candidates without listing them from the product alone. For a different tradeoff, the specialized first-third result gives at most 192 ordered endings and at most 48 complete profiles. Whether the first third determines a unique complete profile for all product-matched rows remains open. [First-third result](how-many-odd-grid-rows-can-survive-the-first-third.md)
