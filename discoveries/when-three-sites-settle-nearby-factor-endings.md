# When do three sites settle nearby factor endings?

For a prime grid width d > 3, compare two possible ordered pairs (a,b) and (c,e) with the same nonzero public product modulo d. Suppose the ordinary least residues of a and c differ by at most three, and likewise for b and e. **Three normalized parity readings suffice** to distinguish the pairs unless they agree up to swapping and simultaneous negation. The sites are 1, ⌊d/3⌋ and ⌈d/3⌉. For d = 37, the pairs (1,26) and (4,25) agree at sites 1 and 13, while site 12 separates them. [Three-site comparison and control](../PrimeFactors/OddPrefixTernarySeparation.lean)

This is a test between two supplied candidate rows. The coordinate-distance assumption uses the chosen representatives in [1,d−1]. Acquiring the three exact Jacobi-prefix parities of an unknown product is a separate expense. The result gives a partial answer to the ceiling first-third uniqueness question. [Conversion of actual readings](../PrimeFactors/EarlyOddGridPopulation.lean) · [First-third question](when-the-first-third-detects-a-flat-parity-grid.md)

## Why the rounded thirds help

For a residue u, let x be the smaller positive representative of u and −u. Add the modular parity columns of u and 3u at one site j. Writing z for the least representative of ju, the sum is one precisely when z lies in the middle third of the grid. Reflecting z preserves that bit. At the two sites around d/3, the bits encode x modulo three exactly.

| x modulo 3 | Bit at ⌊d/3⌋ | Bit at ⌈d/3⌉ |
| ---: | ---: | ---: |
| 0 | 0 | 0 |
| 1 | 0 | 1 |
| 2 | 1 | 0 |

For folded x, multiplying x by three times the lower site and dividing by d has floor x−1. At the upper site the floor is x. Reducing each floor modulo three and taking its parity gives the table. [Folded ternary signature](../PrimeFactors/OddPrefixTernarySeparation.lean)

The first reading forces the two signed coordinate changes to have the same parity. Equal nonzero magnitudes, together with the common product, force the two pairs to be equivalent. If both changes are at most three, the only other positive magnitudes are one and three. The product identity then makes the partner endings ±3c and ±3a, with the same sign. The table shows that agreement would force the adjacent first endings to have folded values equal modulo three. Folding two adjacent residues changes their distance by at most one, so equality modulo three forces them to agree after a sign. [Product and adjacency proof](../PrimeFactors/OddPrefixTernarySeparation.lean)

## Why four is different

For every odd d > 36, the pairs **(5,14)** and **(7,10)** have product 70. Their first and second coordinates shift by two and four. Both normalized words take one at site 1 and zero at site 2, and the pairs agree at both rounded third sites. Their earliest difference is at **⌈d/14⌉**. There the 14 term first wraps, while the other three terms stay below d. Thus the same three-site guarantee fails at radius four, even though an earlier site separates these two candidate pairs. [Uniform radius-four example](../PrimeFactors/OddPrefixTernarySeparation.lean)
