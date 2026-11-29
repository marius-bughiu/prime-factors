# Choosing the grid from the product moves the five-bit cutoff to 3/32

For a product N of two distinct odd primes with N ≡ 1 modulo 8, prefix parities through **⌊3N/32⌋** suffice to determine the oriented factor sum modulo 32. The orientation chooses the sign of the sum that equals 2 modulo 8. The denominator of the readings depends only on N. [Lean proof](../PrimeFactors/ProductDependentNinthPrefix.lean)

Start at width W = 64. While N modulo W is 9, double W. At the first width with a different remainder, use the sparse early schedule at that width. The six residue pairs that can give different answers on that schedule all have public product 9 modulo W. The chosen remainder rules them out. Each inherited reading keeps its original fraction, and the largest scheduled fraction is exactly 6/64 = 3/32 at every width. [Six-pair classification](the-six-residue-pairs-that-need-the-first-ninth.md) · [Width-selection and endpoint proofs](../PrimeFactors/ProductDependentNinthPrefix.lean)

The search always ends because a product of distinct primes cannot equal 9. For W = 64 × 2ᵏ, the first successful k is at most max(⌊log₂ N⌋ − 5, 0). At that cap W already exceeds N. The schedule has at most 5 + 2k positions. For a 2,048-bit product this gives at most 4,089 parities. If only the input size is known, the single fixed width 2²⁰⁴⁸ also works for every eligible product of that size. A direct cumulative evaluation still visits every integer through ⌊3N/32⌋ and evaluates its Jacobi symbol. The output is a five-bit residue of the oriented sum. [Precision and work bounds](../PrimeFactors/ProductDependentNinthPrefix.lean)

## An example where width 64 is genuinely ambiguous

Take N = 26,441 = 137 × 193. Its factors are 9 and 1 modulo 64 and its product is 9 modulo 64. All five early readings are zero. The width-64 state also admits the different answer 26 from factors ending in 3 and 3. [Exceptional states at width 64](../PrimeFactors/NinthPrefixExceptionalStates.lean)

At width 128 the public product is 73. The early schedule uses numerators 1, 2, 4, 8, 9, 10 and 12. Only the reading at numerator 9 is odd. This fixes the oriented sum as 10, in agreement with 137 + 193 = 330. The largest prefix ends at integer 2,478. The first point above one ninth on the original width-64 grid would end at 3,305. Lean checks the primality, the width choice, both reading lists and both integer endpoints. [Checked control](../PrimeFactors/ProductDependentNinthPrefix.lean)

The earlier one-ninth obstruction fixes a finite menu before constructing inputs that it cannot distinguish. Here each product chooses its own finite menu, and the union of those menus across unrestricted input sizes can be infinite. [Fixed-menu obstruction](../PrimeFactors/ShortPrefixFifthBit.lean)
