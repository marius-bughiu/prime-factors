# How long can two changing prime-grid words agree?

For **every prime grid width d > 24**, two genuinely different unordered factor pairs can agree through the first quarter of the grid, even though their common normalized word already contains both zeros and ones. Their first unequal reading occurs at **⌊d/4⌋ + 2** when d ≡ 1 modulo 4 and **⌊d/4⌋ + 1** when d ≡ 3 modulo 4. Both pairs have the same public product residue. [Quarter collision and exact first difference](../PrimeFactors/OddPrefixQuarterCollision.lean)

Choose t with 3t = 1 modulo d. The pairs are (1, 4t) and (4, t). Both have product 4t. At site j, let z be the least residue of jt. Then 3z is one of j, j+d and j+2d. The residue of 4jt is therefore the residue of z+j. If 4j < d, then 3(z+j) ≤ 2d+4j < 3d, and both z+j and 4j are ordinary nonnegative integers below d. The first pair's normalized bit reduces to the parity of j+(z+j), which is the parity of z. The second pair gives the parity of 4j+z, also the parity of z. Sites 3 and 6 give one and zero, respectively.

When j passes d/4, 4j wraps. At either of the next two sites the two bits still match exactly when j ≡ d modulo 3, since that is the case 3z = j+2d where z+j also wraps. This gives the stated first difference. Existing observations for a product N are raw Jacobi-prefix parities at ⌊jN/d⌋. Two public floor terms convert them to the normalized columns used in this argument. Both candidate pairs have the same correction at every site. [Column identity](../PrimeFactors/EarlyOddGridPopulation.lean)

At d = 37 the explicit prime products **1,663,139 = 1,259 × 1,321** and **6,875,773 = 2,557 × 2,689** both equal 63 modulo 74. Their respective ordered endings modulo 37 are (1,26) and (4,25). Their first ten raw readings agree and their eleventh readings differ. Lean checks the primality and the actual inclusive parities using four floor terms. Direct prefix acquisition is still required on an input with unknown factors. [Checked control](../PrimeFactors/OddPrefixQuarterCollision.lean)

## A condition that settles the ceiling-third comparison

Suppose two proposed pairs (a,b) and (c,e) have the same supplied product and the same normalized first ⌈d/3⌉ readings. If the individual floors ⌊ja/d⌋ and ⌊jc/d⌋ agree throughout that window, the two full pairs are equivalent up to swap and simultaneous sign. The row can be nonconstant. For example, this covers comparisons with a and c both in {1,2} at d > 6, since all their individual floors are zero on the window. The condition refers to candidate residues and can be evaluated from those residues. [Shared-floor theorem](../PrimeFactors/OddPrefixThirdSharedFloors.lean)

Site 1 fixes the parity of the sum of the two endings. The remaining equalities then transfer the parity of every floor for b to the corresponding floor for e. Each floor increases by zero or one per step, so the two sequences agree as integers. A rational separation theorem shows that two distinct unit slopes whose floors agree through ⌈d/3⌉ differ by at most one as ordinary residue representatives. Thus both paired coordinate changes are zero or one in magnitude. Inserting those changes into ab = ce modulo d leaves only swaps and simultaneous sign changes. The case where no coordinate pairing shares its floor vector remains open. [Rational separation lemma](../PrimeFactors/ThirdGridFlatProfiles.lean)

## What happens across all product residues in a bounded panel?

The following counts use all ordered pairs of nonzero residues with equal weight. The first five numeric columns refer to the first ⌊d/5⌋ sites. A row is ambiguous if its supplied product and prefix allow at least two factor pairs after swaps and simultaneous sign changes. The final column measures the longest common prefix over distinct pairs in the same product class whose **full** normalized words are both nonconstant.

| Width d | Sites | Ordered rows | Ambiguous rows | Of these on constant prefixes | Product classes with ambiguity | Longest nonconstant match |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 37 | 7 | 1,296 | 100 | 12 | 12 | 10 |
| 101 | 20 | 10,000 | 72 | 24 | 10 | 26 |
| 257 | 51 | 65,536 | 72 | 24 | 10 | 65 |
| 509 | 101 | 258,064 | 72 | 24 | 10 | 128 |
| 1,009 | 201 | 1,016,064 | 108 | 60 | 16 | 253 |
| 2,017 | 403 | 4,064,256 | 72 | 24 | 10 | 505 |

The quarter family attains the last column at each listed width. The general upper bound for nonconstant matches remains open. In particular these quarter examples finish before the ceiling first-third site. The floor-third ambiguity of constant words has a separate exact population theorem. [First-third question](when-the-first-third-detects-a-flat-parity-grid.md) · [Constant-word population](how-often-a-constant-early-word-leaves-two-factor-pairs.md)

To reproduce the table, run `python3 experiments/odd_prefix_collision_population.py 37 101 257 509 1009 2017 --fraction 5`. The opt-in census supports odd prime widths up to 4,093 and integer fraction denominators of at least two. It precomputes the first ⌊d/2⌋ column bits for every ending, then enumerates product classes and counts each orbit with its actual size. It also reports the sum of squared ordered fiber sizes, the numerator for the expected number of surviving ordered endings when a row is sampled uniformly. An independent test enumerates every ordered pair and directly compares bit tuples at six small widths, including tied, empty and full-half prefixes. [Census](../experiments/odd_prefix_collision_population.py) · [Independent test](../tests/test_odd_prefix_collision_population.py)
