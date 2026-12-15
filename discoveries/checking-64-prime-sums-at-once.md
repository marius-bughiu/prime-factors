# Checking 64 possible prime sums with one table entry

On each of two 2,048-bit products we covered **301,989,888 consecutive Fermat midpoints**. Only one candidate on Fresh and three on Crossed reached the expensive test of whether a large integer is a perfect square. None passed. Both products remain unresolved.

This method uses the product and fixed small primes. It can skip blocks because it tracks **where each block starts**. It uses different information from the [256 signs on individual factors](how-many-composites-pass-all-256-tests.md). It does not generate the survivors of those signs.

| Work on the same prefix | Fresh | Crossed |
| --- | ---: | ---: |
| Exact discriminant roots in the earlier stride-72 search | 16,777,216 | 16,777,216 |
| Groups of 64 positions in the new search | 262,144 | 262,144 |
| Table lookups, including each lookup that emptied a group | 1,843,470 | 1,994,719 |
| Exact discriminant roots in the new search | 1 | 3 |
| Bits in the count of larger-factor integers still possible after the cutoff | 1,021 | 1,022 |

The first input reached offset 42,370,083 from the floor square root. The second reached offsets 182,673,219, 216,209,563 and 297,385,203. The [existing cutoff rule](how-far-six-square-tests-can-move-the-factor-cutoff.md) removed a 527-bit count of integers from each larger-factor interval. That is a tiny fraction of the full search.

## How whole groups disappear

Suppose $N=pq$ for odd primes. The true midpoint $h=(p+q)/2$ obeys $h^2-N=((q-p)/2)^2$. Equivalently its sum $z=2h$ satisfies $z^2-4N=(q-p)^2$. First use the [modulo 16 and 9 sieve](../PrimeFactors/FermatGeometry.lean), which leaves four or six streams of midpoints, each advancing by 72. Within one stream the sums advance by 144. Both large examples have four streams.

For each of the 23 primes $r$ from 5 through 97, build a table with one 64-bit entry per possible starting sum modulo $r$. Entry $a$ sets bit $i$ exactly when

$$
(a+144i)^2-4N\quad\text{is a square modulo }r,\qquad 0\le i<64.
$$

Zero is a square. Start with all 64 bits set. Look up the current starting sum in each prime's table and combine the entries with bitwise AND. As soon as the word becomes zero, all 64 candidates have failed. Otherwise extract only the set bits after the last prime. This batch of 64 entries in each of the four or six streams covers 4,608 ordinary midpoints. Sort surviving offsets within the batch before testing them, to preserve the original search order.

Each table needs just one initial 64-bit entry. To advance the starting sum by 144, shift the word right once and add the incoming bit at position 63. This visits every phase because 144 is coprime to every table prime. The [Lean proof](../PrimeFactors/PackedFermatStreams.lean) checks the rolling update, the bitwise intersections, the word width and preservation of every genuine sum.

## What the proof guarantees

Assume $N$ is coprime to all table primes. For a stream of $B$ complete words, the algorithm needs at most $23B$ lookups and $24B$ exact discriminant roots, even for one word. The root bound already follows from the first two primes. At most 12 of every 35 positions pass both. For the measured length of 65,536 words per stream, the first six primes alone give an upper bound of **136,080** roots among 4,194,304 positions, for any starting point. The much smaller observed totals in the table are experimental results.

For the first $j$ primes let $M_j$ be their product and $A_j$ the product of $(r+1)/2$ over these primes. Quadratic residues and the Chinese remainder theorem give at most $A_j$ allowed sums per period. Because the stride is invertible, a passing index is determined by the quotient on division by $M_j$ and its sum residue. Thus at most

$$
\left(\left\lfloor\frac{64B}{M_j}\right\rfloor+1\right)A_j
$$

positions pass this stage. A nonempty word contains at least one passing position. Bounding the number of such words by the smaller of $B$ and the position bound, then summing over the stages **before** each lookup, charges every failed lookup too. For $B\ge2^{119}$, Lean proves fewer than $9B$ lookups and at most $20B/10^6$ exact roots. The latter is at most one exact root per 3.2 million incoming positions, averaged over such a long stream. No statistical independence assumption enters the bounds.

## Costs and reproduction

One setup per product takes a gcd against six times the product of the 23 primes, a floor square root, 17 small residue checks and at most six combinations to set up the streams. For the masks, the driver computes 1,055 square residues and 1,055 allowed starting residues, then reads 1,472 initial bits and performs 1,032 rolling updates. It reduces $4N$ modulo each prime and computes one starting phase per stream and prime. The 1,055 words occupy **8,440 bytes** in packed form. Temporary storage, phase counters, the input, working integers and Python object overhead are extra.

Each lookup also takes an index calculation, a bitwise AND and a zero test. Set bits cost extraction and ordering. The two large cutoff calculations use one additional square root each. These operation counts do not guarantee an elapsed-time speedup. Even with many empty words, the number of words grows with the length of the interval.

For $161,235,729,029$, the search made 160 lookups over three batches and tested just one discriminant, at offset 10,974. It split the product into **318,001 × 507,029**. Ordinary consecutive Fermat would test 10,974 discriminants. The separate benchmark certifies the factorization in Lean.

Run `python3 -m experiments.packed_fermat_streams` on the [published products](../benchmarks/reciprocal-anchors.json). The [driver](../experiments/packed_fermat_streams.py) checks every table entry separately and recomputes all surviving positions in the measured prefixes by doubling whole periods of the midpoint test in large integers. This independent replay is excluded from the search costs.
