# Which signed-digit square candidates survive from the product alone?

Fixing one group to be the units digit cuts the other group's search to a subset of the low half of the product. A different theorem quantifies what a small-modulus sieve saves even when all three digit assignments are allowed. Both use the product alone under the stated assumptions. [Two-group square certificate](when-a-square-from-two-digit-bands-certifies-a-factor.md)

## Fixing the units digit

Let $N=pq$ with distinct primes $5\le p<q$, both $h$ bits wide, $h\ge4$. For a singleton signed digit $S=\pm 2^i$, an exact square forces the two shifted roots to be $u p$ and $v q$ up to order, where $uv=S$. Thus both coefficients are signed powers of two whose exponents add to $i$. The residual is exactly $R=up+vq-2S$. Conversely, if one of these values is a valid residual for the selected groups, the square is exact. This formula uses the factors to explain why the test works. The following restriction uses only the public word. [Exact singleton theorem](../PrimeFactors/SignedBandSingleton.lean)

For $S=1$, the readout $z=R+2S$ is either $p+q$ or its negative. Exactly one residual digit must occupy position $h$ or $h+1$, and the public word can contain at most one of these adjacent positions. If both are empty, this case is impossible. All other residual digits lie below $h$. For $S=-1$, $z$ is the signed prime gap and all residual digits lie below $h$. The public size tests are $4N\le z^2$ and $2z^2<9N$ in the positive case, and $2z^2<N$ in the negative case. Nonadjacency leaves at most $\lfloor(h-1)/2\rfloor$ freely assignable low positions. For 1,024-bit factors this gives an upper bound of $2^{511}$ residual choices. It applies to this single-digit choice. The number of choices remains too large for arbitrary full-width inputs. [Height, interval and mask count](../PrimeFactors/SignedBandSingleton.lean)

On $542{,}077=547\cdot991$ the units digit is $+1$. The search found $R=1{,}536$ and hence $z=1{,}538$, the prime sum. It used two integer square roots after checking eight candidate masks. The unrestricted units search checked 63 masks and used 53 roots. Ordinary Fermat search took 33 consecutive midpoints. This example was selected for its favorable comparison. Across all 2,472 eligible products with prime widths four through ten, 286 admitted a units-digit witness. The restrictions cut 301,896 candidate masks and 290,080 roots to 14,657 candidate masks and 8,894 roots, preserving all 294 square witnesses. On the 286 successful inputs, exhaustive restricted enumeration used 1,810 roots while ordinary Fermat took 859 midpoint checks. Fermat also recovered the other products. [Bounded comparison](../experiments/signed_band_singleton.py)

## How many actual assignments pass a modular test?

For a fixed signed word with $h$ digits, let each digit go to $S$, $T$ or the remainder. For odd modulus $m$, let $C$ be the number of ordered pairs in the full $m$-by-$m$ residue grid whose discriminant is a square modulo $m$. Let $F$ be the fraction of this particular word's $3^h$ assignments passing the same test. Lean proves

$$\left|F-\frac{C}{m^2}\right|\le C\left(\frac{\sqrt{5+4\cos(2\pi/m)}}{3}\right)^h.$$

Each digit is invertible modulo an odd modulus. At a nonconstant Fourier frequency, at least two of the three possible phase differences are nonzero. This bounds the magnitude of the contribution of every digit, regardless of its position or sign. Multiplying the bounds and applying finite Fourier inversion gives the estimate. It counts all ordered assignments, including empty groups. [Fixed-word proof](../PrimeFactors/SignedBandResidueMixing.lean) · [Full-grid square count](../PrimeFactors/SignedBandResidueGrid.lean)

| Modulus and input | Minimum occupied digits | Fraction of actual assignments that pass |
| --- | ---: | ---: |
| 5, input coprime to 5 | 64 | Between 59% and 61% |
| 15, input coprime to 15 | 512 | Between 38.6% and 41.4% |
| 15, input coprime to 15 | 672 | Between 39.9% and 40.1% |

For example, the last row guarantees that more than 59.9% of assignments can be excluded before taking any integer square roots, while more than 39.9% survive this particular sieve. The proof holds for every qualifying fixed word. The numerical control compares 16 full histograms with explicit enumeration and computes exact counts for three synthetic 2,048-bit words. The full-width controls use prescribed digit patterns and make no primality claim. [Exact histograms](../experiments/signed_band_residue_mixing.py)
