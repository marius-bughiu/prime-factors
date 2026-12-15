# One ordering and a smaller shared table

**We can now skip nearly half the starting guesses.** If the smaller prime has remainder $j$, the product determines the other remainder. A single calculation can cover both assignments. The chosen remainder can belong to the larger prime, so each calculation needs a wider search. Even after paying for that increase, the two lists together fit below **one tenth of the original folded budget**.

This is still about $2^{403.41}$ entries. The saving is about 31.6% against the [previous sevenfold result](one-seventh-of-the-folded-table-budget.md). These are bounds on two list sizes in one family of searches. They do not measure time, memory in bytes or the difficulty of factoring by other methods.

## A case where the first comparison ties

Start with $N=9{,}346{,}999{,}600{,}093$ and an upper limit $P=2^{22}$ on each prime. Use $m=385$. The search visits 120 representatives and merges them into 108 distinct calculations. After shifting the indices, it tests 116 giant records against 117 shared entries. One of the 13,572 pair gcds returns **3,190,001**. Division gives **2,930,093**. The replay uses 154 preliminary order gcds.

We can now check which guess worked. The two primes have remainder triples $(1,3,1)$ and $(1,5,3)$ at 11, 7 and 5. The first digits tie. The second keeps the larger factor. Its remainder modulo 385 is 276. Weights 83 and 61 give the exact sum
$$
83\cdot3{,}190{,}001+61\cdot2{,}930{,}093
=390{,}144{,}756+24\cdot385^2\cdot15.
$$
Only the product and public settings entered the search. [Replay](../experiments/tilted_orientation.py) · [Lean checks](../PrimeFactors/TiltedOrientation.lean)

## Why the difficult rows also get cheaper

Take the 61 primes from 5 through 307, of product $m=307\#/6$. We use the [direct generator](tilted-orbits.md) with the largest prime first, retaining $j$ if its digit list is lexicographically at most that of $k=N/j\bmod m$. This visits at most $(\varphi(m)+2^{61})/2$ remainders. For each, the [two-sided bound](letting-either-factor-come-first.md) with slope $39/40$ and $K=\lceil\sqrt{160m/3}\rceil$ covers either factor order. In the [rectangle count](counting-exceptional-tilted-rows.md) the slope is still at most one, so the same width bound per slice applies. We use 11 slices, [finite smoothing](smoothing-the-tilted-row-count.md) with denominator 12 and [the six adjusted factors](six-large-primes-in-the-error-bound.md).

Halving the starting count alone would leave an expensive allowance for rare rows. To improve it, consider a prefix of $h$ comparison primes with product $B$. Fix the weights $a,t$ and write $C$ for the label modulo $24m^2$. There are three cases.

1. **A prefix prime divides $a$.** Charge every possible merged record from these weights.
2. **All prefix comparisons tie.** Then $j^2\equiv N\bmod B$. Charge at most $2^h\varphi(m/B)$ original guesses, even if some were counted already.
3. **The comparison is strict and $a$ is a unit on the prefix.** At any prefix prime $r$, stationarity gives $C\equiv2aj\bmod r$. The opposite label $-C$ therefore requires digits $-j,-k$ there. Negating the two nonzero digits reverses their order at the first difference. The two labels cannot both be retained.

The last step counts the larger population of **possible** records in the bound, before the algorithm chooses weights. The opposite record is present in that population. Negating $j$ preserves the stationary equation, negates the label modulo $m^2$ and preserves the required class modulo 24 because $12\mid a+tN$. The sign map is injective on the merged labels. Thus the strict part costs at most half of its original allowance. This argument needs no assumption that the algorithm actually chose the same weights in the opposite row.

## How to reproduce the count

For each of the four polynomial products in the row estimate, use the same upward-rounded local factors in two expansions. In the second, zero out the choice that puts a prefix prime into the common divisor. Call the first expansion $F$ and the second $C_0$. Their difference is exactly the sum of the excluded terms of that **same** expansion. For each tail of degrees, use $F-C_0/2$ and add the tie bound, rounding outward. Subtracting unrelated numerical upper bounds would be invalid.

The comparison order never changes. We can use the best proof for each tail separately, trying prefix lengths one through eight and the full charge with no sign saving. The [shared table](shorter-prefixes-for-rare-rows.md) has 6,284,644 periods for the 56 sieve primes from 19 to 307. The following table compares sufficient record counts. Logarithms are rounded for display.

| Method | Base-two logarithm of both lists |
| --- | ---: |
| [Original folded lists](tilting-the-factor-sum.md) | 406.778185 |
| [Sevenfold result](one-seventh-of-the-folded-table-budget.md) | 403.961195 |
| One ordering and adjusted factors, charging rare rows in full | 403.536588 |
| With two comparison primes available in the proof | 403.426629 |
| With up to eight | 403.412874 |
| Twenty groups rounded up for the Lean certificate | 403.412875 |

[Lean](../PrimeFactors/TiltedOrientation.lean) checks the local sign implication, strict reversal, disjoint count, tie bound, period count and arithmetic on the supplied 20 groups. The [integer driver](../experiments/tilted_trace_sieve_counts.py) computes the bounds. The derivation from all potential weights to the polynomial products remains a paper argument. The [tests](../tests/test_tilted_orientation.py) exhaust the sign comparison for each prefix on five small inputs, including squares. Run `python3 -m experiments.tilted_orientation` to regenerate the group inputs, compare them to Lean and run the small search.

## Costs outside the lists

The initial traversal still has about $2^{402.56}$ outputs, at most 1.004 digit choices per output over the full traversal and two accumulator additions per digit choice. Precompute 8,516 digit inverses and 61 CRT coefficients. Caching by the square of the remainder needs at most $\varphi(m)/2^{61}$ continued-fraction computations. Building and merging triples still requires indexing or sorting. Up to 56 local tests and CRT shifts are needed per retained record. The baby table can be generated by [visiting each residue once](shorter-prefixes-for-rare-rows.md#what-setup-still-costs) and emitting only its stored prefix.

The wider order test uses $7\cdot2^{409}$ as its limit. Over 450 bases this takes fewer than $2^{216}$ power positions, fewer than $2^{215}$ trial-divisor positions and at most 241,650 order-stripping probes. The alternative joint-order branch checks at most $2^{397}$ sums. Power generation, polynomial evaluation, handling collisions and checking candidate divisors still cost work. The calculation does not build the enormous lists or claim a practical factoring method.
