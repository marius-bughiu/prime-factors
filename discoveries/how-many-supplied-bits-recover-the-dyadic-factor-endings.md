# How many supplied parities determine the two factor endings?

At width 128, the full first quarter contains 31 positive prefix parities. By choosing the next numerator after seeing earlier answers, at most **five** of those bits determine the two factor remainders up to swapping them and changing both signs together. For products congruent to 3 or 5 modulo 8, **four** suffice. The same result holds at every power-of-two width, for every pair of distinct odd primes. [Executable decoder and checked bounds](../PrimeFactors/AdaptiveDyadicPair.lean) · [Meaning of the ending class](which-endings-the-complete-dyadic-profile-determines.md)

At width *D* = 2ᵉ, the input consists of the product *N* modulo *D* and a way to ask for the parity of the signed Jacobi sum from 1 through ⌊jN/D⌋, inclusive. For *e* ≥ 3 the decoder asks at most *e* − 2 questions if *N* is 1 or 7 modulo 8, and at most *e* − 3 if it is 3 or 5. Width four costs zero queries. Every requested numerator is positive and strictly below *D*/4. Two oracles giving the same answers at the requested sites lead to the same later requests and final pair. [Correctness from the observed transcript](../PrimeFactors/AdaptiveDyadicPair.lean)

## How one new answer suffices

At width four the known product fixes the ending class; (1, *N* mod 4) represents it. Suppose the decoder has obtained a pair (a, b) at width *h*. To move to width 2h, it first compares *ab* with the public product modulo 2h. If the remainders differ, it adds *h* to the second coordinate. The new representative (A, B) now has the correct fine product. The two possible classes at width 2h are represented by (A, B) and (A + h, B + h). [Two-lift theorem](../PrimeFactors/AllOddDyadicProfiles.lean)

The decoder compares the predicted bits of those two public rows at numerators below the first quarter of the new width. The predictions use three integer divisions per row. If two predictions differ, one supplied answer picks the class. If all predictions agree, the classes coincide, so the decoder skips the query. A coarse numerator *j* refers to the same physical endpoint as numerator 2j at double the width. This is how all requests stay on one grid as the width increases. [Quarter-profile equivalence](../PrimeFactors/AllOddDyadicProfiles.lean) · [Executable selection and trace](../PrimeFactors/AdaptiveDyadicPair.lean)

## Two checked traces

The table gives the actual chronological order of requests on the width-128 grid. Each is a parity, so an answer of zero is a valid observation.

| Product | Numerators requested in order | Answers | Returned representative modulo 128 |
| --- | --- | --- | --- |
| 35 = 5 × 7 | 24, 12, 10, 11 | 1, 1, 0, 1 | (121, 123), the negatives of (7, 5) |
| 3,007 = 31 × 97 | 16, 8, 4, 2, 1 | 0, 0, 0, 1, 1 | (97, 31) |

The two rows are kernel-checked at the decoder's normal entry point using the floor formula for the true bits. The theorem for distinct primes connects each of those bits to the corresponding signed Jacobi sum. [Finite controls and prime interpretation](../PrimeFactors/AdaptiveDyadicPair.lean)

## Why those worst-case counts are exact

At width 128, each public product residue has either 16 or 17 distinguishable ending classes. There are 17 if the product is 1 or 7 modulo 8, and 16 if it is 3 or 5. Four Boolean answers allow at most 16 terminal outcomes even when each question depends on earlier answers and some inputs stop early. Hence some genuine prime product in each 17-class fiber requires five answers. Each 16-class fiber requires four in the worst case. [Exact count of ending classes](../PrimeFactors/DyadicSignedOrbitCount.lean) · [Decision-tree lower bound](../PrimeFactors/DyadicPairQueryLower.lean)

More generally, at width 2ᵉ with *e* ≥ 3 the class count is the grid width divided by eight, plus one in the two exceptional product residues modulo 8. At width eight this gives one class and zero required readings for residues 3 and 5, and two classes and one required reading for 1 and 7. Every class contains products of distinct primes above any chosen lower bound, by Dirichlet’s theorem on primes in arithmetic progressions. The proof gives no common prescribed bit width for those primes. The lower bound concerns a procedure that sees the public product **remainder** and receives one Boolean answer per query. It gives no lower bound for a computation that can additionally inspect the full integer *N*. [Prime realizations and query model](../PrimeFactors/DyadicPairQueryLower.lean)

## Cost of requesting and computing a bit

The query bound counts supplied parities. The implemented local search tests at most *D*/2 − 2 public numerator positions in total across all levels, counting zero and allowing each search to exhaust its list. This bound counts candidates; integer divisions and list allocation also take time. In particular, the local search itself can grow exponentially with the number of requested bits. [Public search capacity](../PrimeFactors/AdaptiveDyadicPair.lean)

A direct computation of a requested parity can still run through ⌊jN/D⌋ Jacobi symbols. Accumulating all prefix values through the largest possible endpoint takes almost *N*/4 terms when *D* is large. The result gives no fast method for evaluating those supplied observations on arbitrary large products. [Jacobi prefix definition](../PrimeFactors/JacobiEighthParity.lean)
