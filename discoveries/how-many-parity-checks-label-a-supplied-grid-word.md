# How many parity checks label a supplied grid word?

At modulus 1024, a fixed public product remainder permits 129 unordered pairs of factor endings up to simultaneous negation. **Eight parity checks can label all 129 possibilities**, and seven binary answers cannot. Obtaining the inputs to those eight checks is a separate cost. In the bounded replay, the eight checks for a particular natural labeling use 124 to 128 distinct raw prefix parities, depending on the public remainder. [Binary interpolation theorem](../PrimeFactors/AffineWordInterpolation.lean) · [Measured supports and costs](../benchmarks/positive-grid-affine-rank.json)

For a general modulus $L=8D$, where $D=2^d$, fix a product residue $n$ equal to one modulo eight. A state is an unordered residue pair with product $n$, with simultaneous negation identified. Choose the common sign that puts both entries in $1\bmod 4$. Each state has a word of $D$ raw bits, one for each $b<L/2$ equal to 1 or 7 modulo eight. The affine-rank statement says that the differences from one anchor word span the full binary vector space of dimension $D$. The $D+1$ admissible words are therefore an affine basis. [State count](../PrimeFactors/PlusGridOrbitCapacity.lean) · [Affine span of the grid](../PrimeFactors/PlusGridAffineSpan.lean)

## Choosing labels

Choose any label for each of the $D+1$ words. For one label bit, write the check as an offset plus a weighted sum of the raw bits, modulo two. This gives $D+1$ unknown binary coefficients. Requiring the correct answer on the $D+1$ basis words gives a square system with a unique solution. Each additional label bit has its own such solution. This proves that $d+1$ checks suffice for any prescribed assignment of distinct labels of that length. The affine extension to words outside the basis is also unique. [Existence, uniqueness and the output-length bound](../PrimeFactors/AffineWordInterpolation.lean)

The replay lists the oriented pairs in increasing lexicographic order and labels them $0,1,\dots,D$. The first state is $(1,n)$, where $n$ is the least nonnegative product residue. Its raw word is zero because the product term and the second factor term are both $\lfloor bn/L\rfloor$. Its label is zero as well, so these particular checks use zero offsets. Different label assignments can produce different coefficient masks. [Offset at the origin](../PrimeFactors/AffineWordInterpolation.lean) · [Reproducible label construction](../experiments/positive_grid_affine_rank.py)

## What the bounded replay measures

The replay checked all 255 public panels at widths 8 through 1024, covering 22,100 admissible words. It computes affine rank by eliminating differences from the anchor. A second elimination solves the augmented interpolation systems. Every constructed check is evaluated on every state to verify its label. The raw-bit indices in the receipt follow **increasing numerator**. The recursive ordering in the span proof permutes these same positions. [Full receipt](../benchmarks/positive-grid-affine-rank.json) · [Independent brute-force uniqueness test](../tests/test_positive_grid_affine_rank.py)

| Width $L$ | Raw bits $D$ | States per public remainder | Output checks | Distinct raw bits used by these checks |
|---:|---:|---:|---:|---:|
| 8 | 1 | 2 | 1 | 1 |
| 16 | 2 | 3 | 2 | 2 |
| 32 | 4 | 5 | 3 | 4 |
| 64 | 8 | 9 | 4 | 6–8 |
| 128 | 16 | 17 | 5 | 14–16 |
| 256 | 32 | 33 | 6 | 30–32 |
| 512 | 64 | 65 | 7 | 62–64 |
| 1024 | 128 | 129 | 8 | 124–128 |

Across the 128 panels at width 1024, coefficient construction used 32,768 modular inverses to enumerate possible partners, and 2,113,536 modeled raw bits, each evaluated from three floor terms. The interpolation elimination performed 1,038,413 packed row XORs on rows of up to 137 bits. These counts exclude separate rank and answer verification. Once the weights are supplied, the eight checks contain 479 to 559 nonzero coefficient occurrences per panel. Repeated sites can share their measured input bit. Those supports describe the stated labeling. [Width-by-width work counts](../benchmarks/positive-grid-affine-rank.json)

For a direct acquisition example, $1529=11\cdot139$ and $9593=53\cdot181$ both leave remainder 121 modulo 128. Their five identical check masks collectively use 14 prefix sites, with largest numerator 63. A single forward scan for each product visits respectively $\lfloor63\cdot1529/128\rfloor=752$ and $\lfloor63\cdot9593/128\rfloor=4721$ positions. Independent Jacobi-symbol and coprimality counters produced labels 16 and 12, corresponding to oriented endings $(117,117)$ and $(53,53)$. This verifies the compression once the raw observations are supplied and charges the direct scan that supplied them. [Measured example masks and sites](../benchmarks/positive-grid-affine-rank.json)
