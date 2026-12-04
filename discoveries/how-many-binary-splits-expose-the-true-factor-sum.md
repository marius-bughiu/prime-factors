# How many binary splits expose the true factor sum?

Every composite has a certificate in the two-group square test if ordinary binary digits can be split: replace one $2^i$ by two copies of $2^{i-1}$. Lean gives the exact minimum number of splits needed with one reserved unit. Two splits exposed the factors of 600,709, where exhaustive searches of the ordinary and signed unsplit words both failed. The minimum can be large, and searching in this order was slower in aggregate on small balanced prime pairs. [Completeness, minimum cost and uniqueness](../PrimeFactors/BinarySplitSquare.lean)

## The certificate and its exact cost

Reserve $S=1$. From $N=pq$ define $R=p+q-2$ and $T=(p-1)(q-1)$. Now $R+T=N-1$, the discriminant $R^2-4T=(p-q)^2$ is a square, and the shifted roots are exactly $p,q$. For a semiprime, any nonnegative residual and positive second group producing a square with this unit have the same residual. Finding it is equivalent to finding the true Fermat midpoint. This argument allows arbitrary factors greater than one for existence. Uniqueness uses two prime factors.

Start with the ordinary binary powers of $N-1$. The minimum number of splits for a proposed residual $r$ and its complement $t=N-1-r$ is

$$\operatorname{popcount}(r)+\operatorname{popcount}(t)-\operatorname{popcount}(N-1)
   =v_2\binom{N-1}{r}.$$

Here popcount counts ones in ordinary binary notation. Each split adds one power to the list. The ordinary expansions of $r$ and $t$ minimize the length of each group. Conversely, merging equal powers in their combined expansion returns the original binary word and realizes the bound in reverse. Kummer's theorem gives the binomial valuation. This cost can be computed without constructing the binomial: count the boundaries $i\ge1$ where $r\bmod 2^i>(N-1)\bmod 2^i$. Once a public low block of $N-1$ is large enough to pay for all of $r$, no higher boundary can borrow. [Minimum and public borrow test](../PrimeFactors/BinarySplitSquare.lean)

The general square guarantee extends beyond signed binary digits. For arbitrary nonzero integer guesses $S,T$ at any $N>3$, an exact square always splits $N$ when $3(|S|+|T|+|R|)\le5N$. The constant is sharp, even on odd composites. At $N=3m+1$, choosing $S=4m+2$ and $T=-m$ gives a square whose gcds are $1,N$ and whose total magnitude is just $4/3$ above $5N/3$. Taking $m=10k+8$ makes $N=5(6k+5)$ an odd composite. Every partition of positive digits meets the bound, as do certain signed radix expansions. Ordinary ternary digits recover $133=7\cdot19$ and ordinary binary digits recover $511=7\cdot73$. Both miss in every canonical signed-binary partition. [Sharp threshold, radix theorem and controls](../PrimeFactors/SignedBandSharpBudget.lean)

## Counting and skipping candidates

For odd $p<q<2p$, the public window satisfies $2\lceil\sqrt N\rceil\le r+2$ and $2(r+2)^2<9N$. Since $4\mid(p-1)(q-1)$, every candidate also satisfies $r\equiv N-1\pmod4$. A digit table counts candidates in this window within the chosen borrow budget. It tracks the remaining bits, the outgoing borrow, the unused budget and whether the candidate is still at either interval endpoint. A zero count skips the whole corresponding range. The matched Fermat baseline uses the same interval and congruence. [Search and controls](../experiments/binary_split_square.py)

For $600{,}709=593\cdot1{,}013$, the public range is 1,552 through 1,640 in steps of four. Budgets zero and one admit no candidates. Budget two leaves precisely 1,600 and 1,604. The latter gives midpoint 803 and half-gap 210. The two splits are at $2^{11}$ and $2^7$. At budget two, the table required 38 states and 38 transitions. Exhaustively testing the 3,025 unordered partitions in each original representation gave no square. The matched Fermat baseline used 14 candidate square roots. The repository's ordinary benchmark does consecutive midpoints and used 28.

We replayed two previously constructed 2,048-bit fixtures using only the public product for discovery. The first was built from sparse signed trinomials. Budget zero left one candidate and it was correct, after 2,357 table states, 2,049 prefix visits and two roots to set the interval. The second fixture was built for a separate experiment on primes near a prescribed linear relation. Trying budgets zero, one and two gave 0, 0 and 256 candidates. The last candidate split the product. Across the three budgets the search used 4,237 table states, 4,242 transitions, 135,395 prefix visits, 135,682 prefix edges, 256 candidate roots and two endpoint roots. Consecutive trials in the matched window would require a 1,018-bit count on this second fixture. We selected both fixtures after examining the project's existing cases. Lean independently rechecked the recovered factorizations. [Trinomial fixture](../benchmarks/signed-trinomial-products.json) · [Displaced-prime fixture](../benchmarks/equal-six-budget.json) · [Earlier construction](factoring-more-products-at-the-same-budget.md)

## Coverage and comparison on unselected inputs

Among all 2,472 eligible products of four- through ten-bit primes, the minimum ranged from zero to 15 splits. Matched Fermat found every pair in 9,247 candidate square roots. Each run also used two endpoint roots per input.

| Initial split budget | Products recovered | Candidate roots before recovery or exhaustion | Candidate roots after completing all inputs with Fermat |
| --- | ---: | ---: | ---: |
| 0 | 152 | 1,618 | 10,126 |
| 1 | 314 | 2,900 | 10,729 |
| 2 | 591 | 5,367 | 11,833 |

The completion column reuses every earlier square test. It excludes the additional table and unranking work. The budget-two run alone built 86,943 table states and visited 128,108 unranking edges. Low split cost changes the order in which the factor sums are tried. A failed trial with a small budget does not exclude candidates at a larger budget. [Matched census](../experiments/binary_split_square.py)

For uniformly sampled distinct 1,024-bit primes conditioned on a 2,048-bit product, Lean bounds the *actual* chance that a small split budget can expose the two true groups. The bounds are below one in $2^{185}$ at zero splits, $2^{149}$ at 16, $2^{97}$ at 64, $2^{54}$ at 128 and 32 at 256. They allow every splitting schedule. The proof counts the patterns of carries across the low 1,024 positions and bounds how many prime pairs could map to each pair of sum and product residues. This explains why completeness with unlimited splits and quick recovery on specially constructed inputs coexist with a hard general search. [Full-width population proof](../PrimeFactors/BinarySplitSquarePopulation.lean)
