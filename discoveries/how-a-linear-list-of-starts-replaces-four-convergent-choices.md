# How a linear list of starts replaces four convergent choices

To test the rational box or gap criteria on **two supplied candidate pairs**, at most **4B candidate scales** suffice, where B = 2⌊log₂ d⌋+4 for prime grid width d. The previous complete menu combined four continued-fraction lists independently and admitted B⁴ tuples. The new selector can find the smallest successful scale under either criterion. [Native selector and completeness proof](../PrimeFactors/OddPrefixRationalScaleSweep.lean) · [Four-list result](how-to-find-a-rational-scale-from-four-proposed-endings.md)

For a proposed ending x, take a denominator v from the ordinary convergents of x/d and compute u, the smaller unsigned residue of vx modulo d. When u and v are positive and coprime, store the integer interval

    v ≤ z ≤ ⌊(d−1)/(2u)⌋.

A scale s that produces the reduced label u/v must be a multiple of v. Under the shortness condition 2su < d, s lies in this interval. Intervals need only track magnitude at the first step, so the common start z need not be a multiple of v.

**At one ending, overlapping intervals always have the same denominator.** Suppose u/v and n/w both cover z. The modular identities for vx and wx imply uw ≡ ±nv modulo d. Yet uw+nv ≤ z(u+n) < d. This forces uw = nv, and reducedness forces v = w. A repeated denominator can give a duplicate record without affecting the selection. [Disjointness theorem](../PrimeFactors/OddPrefixRationalScaleSweep.lean)

For a successful scale s, let z be the largest of the four reduced denominators. Each denominator is at most z, and z ≤ s, so all four intervals still cover z. The selector only needs to try every left endpoint on the four lists. At such a start it reads the covering denominator for each ending, then computes their least common multiple t. At the start belonging to s, t divides s and yields the same four rational labels. A start can miss a list, or its computed multiple can exceed an interval. Check the original conditions on the retained candidate scales. [End-to-end membership theorem](../PrimeFactors/OddPrefixRationalScaleSweep.lean)

## What the bound counts

The executable entry point prepares the four Euclidean tables once. Each table needs at most B quotient/remainder updates and B interval constructions. A construction reduces the rational row and checks coprimality of the unsigned remainder and denominator. These take at most two gcds per record. The stored record contains only v and its upper endpoint. The implementation pads a terminated table to B records and can retain duplicates.

The returned list has exactly 4B entries before filtering. The implementation scans the four cached tables at each start, for a combined upper bound of **16B² interval visits**. Each visit uses at most two integer comparisons. Each start performs three binary LCMs, giving at most **12B LCM calls**. The Euclidean rows have coordinates at most d and the selected scale is at most z⁴ ≤ d⁴. For d < 2ᵇ, a Euclidean gcd on such a positive modulus has at most 8b+1 levels after the first remainder. These are bounds on integer operations. The cost of the final candidate-specific width tests and of obtaining a distinguishing Jacobi-prefix parity is separate. [Preparation, lookup costs and operand bounds](../PrimeFactors/OddPrefixRationalScaleSweep.lean)

## An example where the start and selected scale differ

At width **1,000,003**, with endings (500008, 666669) and (666673, 500002), the ordinary Euclidean computations use **6, 4, 7 and 4** updates. After folding the short remainders, removing duplicate and empty intervals, and omitting starts with 6z ≥ d, the five distinct starts are 1, 2, 3, 76,923 and 76,924. Only starts 1 and 3 give least common multiples that remain in all four chosen intervals. At **start 3** the four lookup results are 2, 3, 3 and 2. They take exactly **12 record visits** in total. Their least common multiple is **6**, and the rational gap test succeeds there. [Kernel-checked control](../PrimeFactors/OddPrefixRationalScaleSweep.lean) · [Independent count of the distinct starts](../tests/test_odd_prefix_scale_sweep.py)

The arithmetic replay also checks 6,076 qualifying same-product comparisons at five smaller widths. In 28 comparisons the selected scale differs from the start. The results constrain the search for a suitable scale once four factor-ending candidates have been supplied. [Reproducible small-width census](../tests/test_odd_prefix_scale_sweep.py)
