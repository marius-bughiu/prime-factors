# Which factor bits can disappear in binary carries?

On a deliberately constructed 2,048-bit product, the binary digits of the product reduce the search for a factor with four set bits from **521,731 candidates to 171**. The first exact divisor appears at trial 135. The search assumes both factors are odd and 1,024 bits wide, one has exactly four set bits, and the other has at most five. Even the unfiltered 521,731 divisions form a feasible search under that promise. [Checked example](../benchmarks/sparse-product-positions.json) · [Independent count](../tests/test_sparse_product_positions.py)

## Reading the positions from the product

Write each factor as a sum of powers of two. Ordinary multiplication initially produces one power for each pair of set bits, at most $4\times5=20$ terms here. A binary carry replaces two copies of $2^a$ by one copy of $2^{a+1}$, decreasing the term count by exactly one. Follow one original term until it reaches an occupied product bit at position $b$. Each position it advances costs a carry. If the product has $s$ set bits and there were at most $T$ partial products, the original position must lie between $b-(T-s)$ and $b$, inclusive. Multiplication by the other factor's low bit at position zero makes every factor bit one of these original positions. [Carry lemma](../PrimeFactors/BinaryCarryLocalization.lean) · [Factor coverage and candidate count](../PrimeFactors/SparseProductPositions.lean)

For the selected product, the set-bit positions, numbered from zero, are

```text
0, 489, 548, 877, 1023, 1024, 1037, 1425,
1511, 1512, 1570, 1571, 1899, 1900, 2044, 2047
```

This gives $s=16$ and at most four carries. The target's bits at 0 and 1,023 are fixed. Intersecting the four-step intervals below the displayed positions with the possible interior positions $1,\ldots,1022$ leaves four ranges, 485–489, 544–548, 873–877, and 1019–1022. These contain 19 positions in total. Choosing two gives $\binom{19}{2}=171$ distinct integers, compared with $\binom{1022}{2}=521{,}731$ using width and weight alone.

The search tests pairs of interior positions in ascending lexicographic order, first by the lower position, then by the higher one. Pair 135 is $(548,1022)$. Dividing the input by that candidate gives the factors
$$
p=2^{1023}+2^{1022}+2^{548}+1,\qquad
q=2^{1023}+2^{1022}+2^{877}+2^{489}+1.
$$
Both factors contain bit 1,022, yet the product does not. Its two contributions at position 1,022 carry up to 1,023. The exhaustive control finds exactly one exact divisor and exactly one proper gcd among all 171 candidates. The experiment passes its discovered divisor to the repository's certificate generator. Lean checks the primality of both returned factors and their product, while the general support theorem explains why a factor with the promised shape is covered by the search. [Search and certificate generation](../experiments/sparse_product_positions.py) · [Fixture and expected work](../benchmarks/sparse-product-positions.json)

## Other readings of this same input

Plain Fermat factorization would need a **728-bit number of midpoint tests**, including the successful midpoint. The raw radix gcd gives no proper divisor at any binary width. The existing rounded-radix finder, with both carry budgets zero, visits 512 widths and makes 313 square tests without an exact square. [Rounded-radix comparison](../benchmarks/radix-carries.json) · [Independent arithmetic checks](../tests/test_sparse_product_positions.py)

Another property of these chosen factors makes the product easy by a different calculation. The largest power of two dividing $N-1$ is publicly computable, $B=2^{489}$. Both factors happen to be one modulo $B$, so $(p-1)(q-1)$ is a multiple of $B^2$ and $p+q\equiv N+1\pmod{B^2}$. The first integer at least $\lceil\sqrt{4N}\rceil$ in that residue class yields a square discriminant and recovers both factors. On this input the distance from that lower bound to $p+q$ has 729 bits, while the stride is $2^{978}$. Inferring that both primes are individually one modulo $B$ needs a separate argument in general. [Common-remainder calculation](../PrimeFactors/ResidueAlignedSumWindow.lean) · [Product-only comparison](../tests/test_sparse_product_positions.py)

A second constructed 2,048-bit product shares neither prime with the first. Its factors have four and eight set bits, and its product has 24. Allowing eight carries leaves 44 interior positions and 946 candidates. The only divisor appears at trial **916**. Here $B=2^{492}$, and the true sum lies **52,371,107,912 strides** beyond the first common-remainder lift. The rounded-radix finder tests 512 widths and finds no square in 325 tests. The sparse search supplies the divisor for its certificate, `proofs/sparse-product-separated-2048.lean`. [Second certified fixture](../benchmarks/sparse-product-positions.json) · [Independent comparison](../tests/test_sparse_product_positions.py)

A product's weight alone cannot certify the sparsity assumption. For example, $2{,}320{,}997{,}729$ also has 16 set bits. Its two 16-bit prime factors, 48,017 and 48,337, each have nine, and the four-bit search finds no divisor. [Counterexample](../tests/test_sparse_product_positions.py)

The same fixed rule also splits both examples using only the product. It takes the factor width as $\lceil\operatorname{bitlength}(N)/2\rceil$, tries weights $a=2,3,4$ in order, and caps the partner weight at $\lfloor(s+8)/a\rfloor$, where $s$ counts the product's set bits. The first example takes **495 divisions** ($1+35+459$) and the second **951** ($1+34+916$). Coverage requires a factor of the inferred width and one of those weights, with at most eight carries in the multiplication. [Lean completeness and cost of the fixed rule](../PrimeFactors/PublicSparseCarryMenu.lean) · [Independent fixed-rule check](../tests/test_sparse_product_positions.py)

Among pairs of distinct uniformly selected 1,024-bit primes conditioned on a 2,048-bit product, fewer than one in $2^{1975}$ meet the four-and-at-most-five promise, and fewer than one in $2^{1952}$ meet the four-and-at-most-eight promise. For the first class, the fixed end bits leave 521,731 weight-four words and $\sum_{j=0}^3\binom{1022}{j}=177{,}911{,}294$ possible partners. Their product, 92,821,837,329,914, already bounds the class before excluding composite words. The eligible population exceeds $2^{2046}/21{,}000{,}000$. These bounds describe the two chosen factor classes. The fixed rule can also succeed outside them. [Proof of both population bounds](../PrimeFactors/SparseFactorWeightPopulation.lean) · [Integer comparison](../tests/test_sparse_product_positions.py)

Even allowing **every carry budget**, fewer than one in $2^{980}$ eligible prime pairs admits any proper divisor in this menu of weights through four. A directly tested integer that divides such a semiprime properly must equal one of the primes. All candidates the menu actually tests have at most four set bits. This bound therefore covers accidental successes as well. [Actual direct-divisor population theorem](../PrimeFactors/SparseFactorWeightPopulation.lean)
