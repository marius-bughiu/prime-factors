# When does the first wrap distinguish two factor rows?

On the prime grid of width 101, the proposed factor endings **(1,10)** and **(2,5)** have the same product. Their first ten normalized parity readings agree. The first difference is at site 11, where 11 × 10 first reaches 101 while the other three products stay below it. Given the two candidate rows, we can compute 11 directly and ask for that one reading. [Executable selector and checked controls](../PrimeFactors/OddPrefixFirstWrap.lean)

More generally let d > 3 be an odd prime. The input consists of two candidate pairs of nonzero residues with the same public product modulo d. A normalized reading for (a,b) is the parity of the sum of the least residues of ja and jb modulo d. The public corrections needed to compare these readings with actual rational Jacobi-prefix observations are recorded separately. Acquiring one such observation for a large input still costs work. [Actual prefix conversion](../PrimeFactors/EarlyOddGridPopulation.lean)

## A test using the two largest remaining magnitudes

1. Compare the candidate predictions at sites 1 and 2. If they differ, take the earliest difference.
2. Replace each of the four residues x by its folded magnitude min(x,d−x). Cancel equal magnitudes in pairs. If none remain, the two candidate pairs agree up to swapping and simultaneous negation.
3. Otherwise let M be the largest remaining magnitude and L the second largest, using zero if needed. Set J = ⌈d/M⌉. If **J L < d**, then **J is the earliest distinguishing site**, and J ≤ ⌈d/3⌉.

To see why, folding each residue contributes a sign bit, a term linear in j modulo two, and ⌊jx/d⌋ for its folded magnitude x. At sites 1 and 2 the floors all vanish, so agreement there eliminates the sign and linear terms from the comparison. Each pair of equal folded magnitudes also cancels. Before J all remaining floors are zero. At J only the largest changes, from zero to one. The first two readings also force M ≥ 3 whenever anything remains. The selector uses a four-entry list, two initial candidate comparisons, and one integer division for J. It never has to visit the earlier sites to locate J. [First-difference and cutoff proofs](../PrimeFactors/OddPrefixFirstWrap.lean)

The test can succeed when **M² > d**. At d = 101 the two pairs (1,1) and (7,29) both have product 1 modulo 101. The two 1s cancel, leaving M = 29 and L = 7. The test returns 4 since 4 × 7 < 101 ≤ 4 × 29. If the gap test fails, its empty answer alone leaves the comparison open. [Kernel-checked example](../PrimeFactors/OddPrefixFirstWrap.lean)

## An exact criterion within the square-root range

When **M² ≤ d**, the gap test always succeeds for a nonempty list. Indeed J ≥ M and JM < d + M, so J(M−1) < d. This gives a growing family of candidate pairs determined up to swapping and simultaneous negation by the first ⌈d/3⌉ sites. Only uncancelled magnitudes enter the bound. Equal entries elsewhere in the two pairs may be arbitrarily large up to the usual folding limit. [Identification theorem](../PrimeFactors/OddPrefixFirstWrap.lean)

The same proof describes every reciprocal cutoff in this range. For an integer H > 0 with ⌊d/H⌋ ≥ 2, the entire prefix through ⌊d/H⌋ agrees **exactly when** sites 1 and 2 agree and M ≤ H. Take M = 0 for an empty list. When M > H, the first distinguishing site J lies within that prefix. This last comparison theorem also holds for pairs with different products when comparing their normalized words. [Reciprocal cutoff theorem](../PrimeFactors/OddPrefixFirstWrap.lean)
