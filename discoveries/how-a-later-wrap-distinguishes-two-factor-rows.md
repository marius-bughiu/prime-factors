# How a later wrap distinguishes two factor rows

For every odd prime grid width d > 3, the first ⌈d/3⌉ normalized readings distinguish two proposed factor pairs with the same nonzero product whenever **each uncancelled folded magnitude is at most d/1024**. As usual, swapping the two endings or negating both gives the same row. This extends the square-root criterion to a fixed fraction of the grid as d grows. The ceiling-third question for unrestricted magnitudes remains open. [Identification theorem](../PrimeFactors/OddPrefixIsolatedWrap.lean) · [Earlier square-root criterion](when-the-first-wrap-distinguishes-two-factor-rows.md)

Given two proposed rows, fold each ending x to min(x,d−x) and cancel equal entries in pairs. Write M for the largest remaining magnitude. When M² ≤ d, the earlier first-wrap test suffices. For larger M, there are at most three remaining magnitudes below M. An explicit finite selection rule finds one separating position. In the case where the first two sites agree and 1024 ≤ M ≤ d/1024, **a uniformly chosen trial succeeds with probability at least 16/55**. Testing a choice uses only arithmetic on the supplied candidates. An actual prefix reading at the chosen site settles which of the two predicted bits is correct. [Selection rule and success fraction](../PrimeFactors/OddPrefixIsolatedWrap.lean)

## Two neighboring sites

At site j the normalized reading for (a,b) is the parity of the sum of the least residues of ja and jb modulo d. Once the two rows agree at sites 1 and 2, the entire comparison reduces to the parity of the sum of ⌊jx/d⌋ over the uncancelled folded magnitudes x. [Folded-row formula](../PrimeFactors/OddPrefixFirstWrap.lean)

Consider the k-th multiple of d reached by M. Put t = ⌈kd/M⌉−1. The M term increases by exactly one between t and t+1. If another magnitude n crosses height h at the same time, both kd/M and hd/n lie in (t,t+1]. Subtracting these fractions gives the strict inequality

    d |kn − hM| < Mn.

When no smaller n meets that condition, exactly one term increases. Thus at least one of the two sites distinguishes the rows. Checking both candidate predictions tells us which one to request. For 3k ≤ M, both positions are in the first ⌈d/3⌉ sites. [Crossing inequality, adjacent-site result and candidate soundness](../PrimeFactors/OddPrefixIsolatedWrap.lean)

## How many choices work?

Put B = ⌊M/90⌋ and T = ⌊M/1024⌋. Try k = 6i+1 for 0 ≤ i < 5B. Each k fits before the rounded third. A smaller slope n can spoil at most one exact coincidence in each consecutive group of five choices. Indeed, M/gcd(M,n) would have to divide both choices, whose difference is 6, 12, 18 or 24, while each choice is coprime to six. For nonzero determinants the width condition gives 0 < |kn−hM| ≤ T. Over a complete period of k, at most 2T choices can satisfy this: dividing out gcd(M,n) reduces the number of possible determinants by the same factor as the multiplicity of each residue. [Finite counting proof](../PrimeFactors/OddPrefixIsolatedMultipleCount.lean)

With at most three rivals, at least **2B−6T** of the 5B choices work. Their neighboring pairs are disjoint, giving at least that many distinct separating sites in the first third. Since B ≥ 11T, the fraction of successful trial indices is at least 16/55. Independent uniform draws with replacement therefore need at most 55/16 trials on average. A deterministic scan visits at most 5B choices. Each trial uses one division for the site, then compares up to two parities per candidate pair using products and remainders modulo d. Intermediate products are below d². Only the chosen final site needs a measured parity. The cost of supplying that Jacobi-prefix parity for a large unknown product remains separate. [Distinct-site and trial-fraction theorems](../PrimeFactors/OddPrefixIsolatedWrap.lean) · [Actual prefix conversion](../PrimeFactors/EarlyOddGridPopulation.lean)

## A case where the first crossing fails

At the prime width **1,068,101**, the two candidate rows **(1039,1)** and **(1038,1030)** have the same product modulo the width. Here 1039² > d and 1024 × 1039 ≤ d. At the first crossing, site 1029, both 1039 and 1038 wrap. The first-wrap selector returns no decision.

The second crossing is site 2057. Both rows predict zero there, while at **2056** the first row predicts one and the second predicts zero. The usable position is the neighbor just before the crossing. This arithmetic control checks the actual pair predictions. The proof makes no assumption that 2056 is the earliest distinguishing site. [Kernel-checked control](../PrimeFactors/OddPrefixIsolatedWrap.lean)

Two chosen prime products realize those rows. The products 1,026,789,096,333,139 and 78,911,325,329,090,393 both have remainder 1039 modulo twice the width. At site 2056 their actual inclusive Jacobi-prefix parities are zero and one. At 2057 both are zero. A direct scan to 2056 would reach 1,976,478,237,601 and 151,897,325,137,425 positions respectively. The four-floor identity verifies the readings with the known primes. Each chosen product has a close pair of factors and took one ordinary midpoint test. [Measured parities and endpoints](../PrimeFactors/OddPrefixIsolatedWrapControls.lean)
