# Six readings narrow the last nine bits of the prime sum

The products $905=5\cdot181$ and $1417=13\cdot109$ both leave remainder 393 modulo 512. All four primes are 5 modulo eight. Six measurements give the possible sum residues **186 or 326** for the first product and **122 or 390** for the second. The true sums are 186 and 122. The same formula applies whenever the product of two distinct odd primes is one modulo eight. Its computational cost lies in obtaining the measurements. [Lean theorem](../PrimeFactors/SixReadingsPrimeSum.lean) · [Independent arithmetic replay](../experiments/prime_grid_signature.py)

## What to measure

At each of the six orders $0,-2,-4,-6,-8,-10$, add the finite quadratic readings on periods $4N$ and $8N$. Keep the lowest 26 bits of each sum. Equivalent integer representatives give the same result. The classical generalized Bernoulli formula identifies the finite readings with the corresponding quadratic $L$-values. The finite recovery proof uses no zero-location hypothesis. [Definition and interpretation](which-bits-repeat-across-even-orders.md) · [Precision proof](../PrimeFactors/SixReadingsPrimeSum.lean)

From the six sums, a triangular integer calculation extracts six bits. At degree $r$ it applies the coefficients of $P_r(X)=\prod_{j<r}(X-1-16j)$ to the first $r+1$ samples. The resulting integer is divisible by $2^{2+4r+v_2(r!)}$. Keep the parity after that division. At $r=5$ the divisor is $2^{25}$, so the sixth bit can be read at the stated 26-bit precision. Three parity tests on the resulting six bits select a row from a table of eight. The public value $N\bmod64$ selects which three tests to use. [Polynomial and selector](../PrimeFactors/PrimeGridSignatureClasses.lean) · [Why the divided grid digits carry factor information](which-newton-digits-remember-the-prime-endings.md)

Each row contains the possible unordered pairs of prime residues modulo 64. Seven rows contain two pairs each. They differ by simultaneous negation. In the eighth row the two primes have the same ending, with four possible common endings. This enumeration allows two distinct primes to have the same residue. All eight labels occur among the odd residue pairs at each admissible product remainder. [Exact finite classification](../PrimeFactors/PrimeGridSignatureClasses.lean) · [Eight tables](../benchmarks/prime-grid-signature.json)

## Turning the row into a sum

Let $a$ be the table's odd reference residue. Compute

$$ R=(a^2+N)a^{-1}\pmod{512}. $$

Then $p+q$ is either $R$ or $-R$ modulo 512. For example, at 905 the table supplies $a=5$. Since $5^{-1}=205\pmod{512}$, the result is $R=186$. At 1417 the table supplies $a=13$ and the result is $122$. [Sum congruence and reference residues](../PrimeFactors/PrimeGridSignatureClasses.lean)

Considering odd residues alone, the public product permits **fourteen** different sums modulo 512, in seven opposite pairs, at every one of its 64 possible remainders equal to one modulo eight. The measured label leaves exactly two. If the common prime residue modulo four is separately known, it also supplies $(p+q)\bmod8=2(p\bmod4)$ and selects exactly one of the two. These are counts of modular possibilities. Each actual integer product has its own fixed prime factors. [Exact modular candidate census](../PrimeFactors/SixReadingSumPopulation.lean)

The divisibility comes from $(p-a)(q-a)=N-a(p+q)+a^2$. With the appropriate simultaneous sign, one factor difference is divisible by 64 and the other by eight. In the equal-ending case both can instead be divisible by 32. In either case 512 divides the product of the differences. An additional measurement at 35-bit precision distinguishes the two equal-ending possibilities up to simultaneous negation and gives a sum congruence modulo 4096 on that branch. [Proof of the signed alternatives](../PrimeFactors/SixReadingsPrimeSum.lean) · [Higher-precision diagonal case](which-extra-reading-separates-equal-prime-endings.md)

| Product | True primes | Table label | Possible unordered endings modulo 64 | Possible sums modulo 512 |
| ---: | --- | ---: | --- | --- |
| 33 | 3, 11 | 1 | (3,11), (53,61) | 14, 498 |
| 545 | 5, 109 | 3 | (5,45), (19,59) | 114, 398 |
| 905 | 5, 181 | 7 | (5,53), (11,59) | 186, 326 |
| 1417 | 13, 109 | 5 | (13,45), (19,51) | 122, 390 |
| 201 | 3, 67 | 1 | equal at 3, 29, 35 or 61 | 70, 442 |

The replay computes its readings from the product by direct finite Bernoulli sums. The decoder receives the product and the six truncated measurements. Expected prime factors enter the independent comparison. The measured inputs and outputs for all six controls are recorded in the receipt. At 2,048 bits the available theta-series method for acquiring the initial readings still schedules more than $2^{1029}$ odd positions at the larger conductor. Whether a cheaper measurement can yield a net saving on the factor search remains open. [Complete controls](../benchmarks/prime-grid-signature.json) · [Acquisition bound](rounding-seven-readings-with-the-odd-theta-series.md)

## What this says about the complete sequences

Fourteen leading digits of the earlier 235-bit word are fixed once the table label and public remainder are specified. The remaining coordinates take 221 bits. Thus an eight-way choice and 221 bits encode the complete pair of 32-bit sequences at a given product remainder modulo 64, for a total of **224 bits**. This upper bound uses the arithmetic of real prime products. The two independently weighted grids still have exactly $2^{235}$ transcripts in the unrestricted model. [Packing proof](../PrimeFactors/PrimeGridWordPacking.lean) · [Exact unrestricted model](why-the-two-free-grids-need-235-bits.md)

Across all product remainders, only 54 fourteen-bit patterns appear in the residue model. In each fixed common prime class there are at most 32. Under the published prime-count estimate used in the earlier population theorem, more than $2^{1768}$ balanced 2,048-bit products in each such class share both entire 32-bit sequences. Their true prime sums take more than $2^{748}$ values. These are existence bounds on a population of different inputs. [Strengthened population proof](../PrimeFactors/PrimeGridActualPopulation.lean) · [Prime-count assumptions](how-many-products-share-every-even-order-reading.md)
