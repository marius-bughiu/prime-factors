# Why trailing zeros in the binomial can conceal the bit needed for factoring

At the public column $k=2\lfloor\sqrt N\rfloor$, the low bits of $\binom{N-1}{k}\bmod N$ encode bits of the larger prime. The order of operations is essential. For any requested number $w$ of digits, Lean proves there are two arbitrarily large balanced semiprimes whose binomials both end in at least $w$ binary zeros, with the same product residue modulo $2^{w+7}$. After division by their respective products, the two remainders have opposite parity. [Collision theorem](../PrimeFactors/PascalRawSignature.lean) · [What the canonical bits reveal](what-either-half-of-one-pascal-remainder-reveals.md)

The theorem covers two public indices simultaneously. The other index is the largest odd integer at most $\lfloor\sqrt N\rfloor$. There the unreduced entries also vanish modulo $2^w$, while the canonical remainders differ modulo four. All four primes can be chosen distinct, above any specified bound. The statement concerns the displayed measurements. The complete input products are available to a factoring algorithm and differ.

## Why the ambiguity persists at arbitrary width

The proof selects two opposite odd residue classes modulo a power of two whose squares are 17 at the requested precision. In each class there are arbitrarily large pairs of primes sharing the same integer square root. Otherwise the reciprocal-prime sum in that class would eventually be bounded by a tail of the convergent sum of inverse squares. The reciprocal-prime sum in a reduced progression diverges. Inside one square-root cell the two primes are sufficiently close that the ceil of the square root of their product is exactly their Fermat midpoint. This makes the indices predictable modulo the chosen power of two. Kummer's carry formula then forces the unreduced binomials to have many trailing zeros. The residue class of the larger prime makes the reduced bits different. [Progression argument, carry bound and reduced bits](../PrimeFactors/PascalRawSignature.lean)

## Two products with the same full square root

A separate finite example goes further. These two constructed 124-bit products share the same **integer** square root and the exact binary valuations of both unreduced entries.

| Measurement | 21,267,647,932,519,968,321,758,370,852,052,664,323 | 21,267,647,932,519,968,321,774,626,031,404,056,579 |
| --- | ---: | ---: |
| Product modulo $2^{24}$ | 3 | 3 |
| Floor of the square root | 4,611,686,018,423,193,597 | 4,611,686,018,423,193,597 |
| Trailing zeros at the even index | 60 | 60 |
| Trailing zeros at the earlier odd index | 61 | 61 |
| Reduced even-index entry modulo 2 | 1 | 0 |
| Reduced odd-index entry modulo 4 | 0 | 2 |

The primes were placed symmetrically around a common midpoint, so ordinary Fermat search also splits both examples at its first trial. The controls demonstrate a failure of these particular observations even when the exact integer root and both carry counts are supplied. Their construction makes no assertion about the prevalence of such collisions in random prime pairs. Running the control with the verification option checks both prime factorizations, the two exact valuations and the reduced bits in Lean. [Reproducible certificate generation](../experiments/pascal_raw_collision.py)

Two 54-bit ordinary benchmark inputs give the same collision with default primality-witness settings. For 18,014,395,979,150,401 and 18,014,396,079,813,697 the common square root is 134,217,718, the common product residue modulo $2^{24}$ is 3,028,033 and both unreduced valuations are 27. The reduced bits differ in the same directions as in the table. Ordinary Fermat takes 531 and one midpoint trials respectively. [Benchmark inputs](../benchmarks/cases.json)
