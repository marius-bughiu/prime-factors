# How two product residues restrict sparse gaps

For equal-width odd factors $p$ and $q$, let $h$ be their bit width and $B=2^h$. Write the factors as $p=B-1-u$ and $q=B-1-v$. The ordinary gaps below $B$ are $1+u$ and $1+v$. Removing the low bit matters because it reduces the number of terms in their product. If each gap has four set bits, $uv$ has only nine raw bit pairs.

## A uniform division bound at every width

The first residue $N\bmod B$ restricts the individual bit positions of both gaps. If each gap has at most four set bits, the resulting search tests **at most 53,067 candidate divisors, at any factor width**. It finds a factor for every product satisfying this promise. The guarantee counts arbitrary-precision divisions. Their cost grows with input size, as does reading the input.

Let $c$ be the number of set bits in $N\bmod B$. For a trial gap of weight $w$ with $c\le4w$, put $D=4w-c$. The set bit at position zero is compulsory. Its own visible interval contributes no interior positions. The other $c-1$ visible intervals each allow at most $D+1$ positions. Only $\max(D-2,0)$ interior positions remain strictly close enough to the top cutoff, since the top bit of a gap is excluded. Thus the pool size is at most $(c-1)(D+1)+\max(D-2,0)$. Choose $w-1$ distinct positions from it. Summing over the four weights and maximizing over $c$ gives the bound.

At $c=8$ the three contributing pool sizes can simultaneously equal 7, 37 and 69. Their candidate counts are 7, 666 and 52,394. Lean exhibits a width-128 low word attaining that menu size. This proves sharpness for the size of the candidate list. A true divisor can occur much earlier. [Lean completeness and sharp bound](../PrimeFactors/SparseComplementDivisionBound.lean) · [First-residue derivation](what-the-low-product-bits-reveal-about-sparse-complements.md)

## A second residue restricts which positions can coexist

Modulo $B-1$, we have $N\equiv uv$. A pair of bits at positions $i,j$ contributes at $(i+j)\bmod h$, because $2^h\equiv1$. Two copies of a power merge into one at the next position, wrapping to zero when necessary. Each carry reduces the number of terms by one. If the initial number $T$ of terms is positive and less than $h$, the normalized set cannot fill every position and is the ordinary binary expansion of $R=N\bmod(B-1)$. If $R$ has $d$ set bits, every raw pair lies at most $T-d$ steps cyclically behind a set bit of $R$. At $T=h$ a positive sum can represent zero, as $15=3\times5$ illustrates at width four. The implementation uses the first-residue constraints alone when this strict condition fails. [Lean cyclic carry proof](../PrimeFactors/CyclicComplementCarryPositions.lean)

For each proposed bit of one gap, intersect the remaining possible positions of the other gap with those allowed by this pair rule. Once that intersection has fewer positions than the partner needs, discard the whole partial choice. When $T=d$, every pair sum must land on a visible bit. Distances between two candidate bits must then recur among visible positions at least once per bit of the partner. Several separately possible distances can still fail the common intersection test. [Lean partner and repeated-distance proofs](../PrimeFactors/CyclicComplementPartners.lean)

| Constructed input | Low-word divisions | Cyclic divisions | Prepared masks | Prefix checks | Partner-mask checks | Low-word / cyclic time |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| 198 bits | 41 | 7 | 40 | 32 | 64 | 0.042 / 0.087 ms |
| 2,048 bits, high exponents | 18,300 | 1 | 67 | 50 | 50 | 40.575 / 0.863 ms |
| 2,048 bits, mixed exponents | 9,314 | 1 | 55 | 33 | 33 | 20.293 / 0.918 ms |
| 2,048 bits, hidden position 557 | 13,328 | 1 | 57 | 40 | 40 | 29.366 / 0.935 ms |
| 2,048 bits, cyclic carry at 421 | 14,861 | 12 | 63 | 1,046 | 1,046 | 31.357 / 1.446 ms |

The measurements used CPython 3.9.6 on one arm64 machine, with one warmup and the median of seven groups of five searches. They exclude primality certification. On the first three full-width products there are exactly two surviving candidates over all four weights, the two primes. The fifth product is coprime to all previous inputs. Its two raw terms at cyclic position 421 move to position 422, leaving eight visible positions for nine original terms. Here 28 possible divisors survive and the first hit is number 12. Its two simpler sum formulas both miss. A guess restricted to visible positions of the *low* word can split this particular example. [All inputs, counts and factors](../benchmarks/sparse-complement-positions.json) · [Earlier sum-formula comparisons](when-dense-prime-factors-have-sparse-gaps.md)

## Does one division usually suffice?

A complete small census tested every pair of distinct equal-width primes of widths 8 through 12 for which the product has twice the width and both gaps have at most four set bits. The search found all **2,219**. Of these, 218 split on the first division, the median was 16, and the maximum was 157. For the 861 pairs requiring zero cyclic carries at their actual weights, the median was 3 and the maximum was 54. For the other 1,358 pairs, the median was 33 and the maximum was 157.

For instance, $2{,}839{,}169=1511\times1879$ needs zero cyclic carries, but the two primes occur at trials 54 and 56 among 84 candidates. Ordinary Fermat search takes 11 midpoints. The census measures a finite small-width population. The full-width examples deliberately use the sparse-gap structure, which holds for fewer than one in $2^{1967}$ of eligible random 2,048-bit semiprimes. [Reproducible census](../experiments/cyclic_complement_census.py) · [Full-width rarity proof](../PrimeFactors/SparseComplementPopulation.lean)
