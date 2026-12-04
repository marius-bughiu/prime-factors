# Evaluating an adjacent Pascal parity with a trial product

For $N=34{,}717$, four gcds of ordinary integer products reproduce four adjacent-lane parity answers and return the factor **149**. Their products contain 25 distinct candidates. Reading the same answers by visiting the two Pascal lanes at each width takes 8,138 column visits. Low-to-high odd trial division finds 149 in nine divisions, and Fermat’s method needs five square tests. These measures price different operations. [Lean evaluator and certificate](../PrimeFactors/PascalLaneEqualityBatch.lean) · [Independent integer controls](../tests/test_pascal_lane_equality_batch.py)

Suppose $N=pq$ with distinct odd primes $p<q<2p$. For an odd proposed square residue $r$ modulo $M=2^w$, $w\ge1$, the parity from the **two adjacent lanes** $r-1,r$ is one precisely when $p^2\equiv r\pmod M$. Choose $1\le L\le p\le U\le\lfloor\sqrt N\rfloor$. The product itself supplies $L=\lfloor\sqrt{N/2}\rfloor+1$ and $U=\lfloor\sqrt N\rfloor$. Form

$$g=\gcd\!\left(N,\prod_{\substack{L\le u\le U\\u^2\equiv r\, (\mathrm{mod}\ M)}}u\right).$$

Then $g=p$ for a positive parity answer and $g=1$ for a negative one. The empty product is one. Every tested integer is positive and below both $q$ and $2p$, so only the candidate $p$ itself can contribute a prime factor of $N$. The product can be accumulated modulo $N$. The fixed-width bisection instead measures parity in one lane at a time; each such answer describes a folded interval. The equality test proved here applies to the two-lane observation. [Adjacent-lane proof](reading-a-factor-square-from-adjacent-pascal-lanes.md) · [Single-lane observation](reading-a-factor-square-at-one-pascal-lane-width.md)

To construct the batch, start from residue zero modulo one. When the current modulus is $m$, each surviving square root $a$ has two potential children, $a$ and $a+m$. Keep the children whose squares give $r$ modulo $2m$. An odd ending has at most four roots at any width, so at most eight children need testing per lift. Visit just the resulting arithmetic progressions in $[L,U]$. The product contains at most $4\lceil(U-L+1)/M\rceil$ terms. A negative query discards one child of the previous ending, and the two children partition the old candidate set. [Root lifting, progression count and partition](../PrimeFactors/PascalLaneEqualityBatch.lean)

For the example, the public interval is $[132,186]$. Begin with the known odd-square residue 1 modulo 8, and at each new width query the child that keeps the old residue.

| Modulus | Proposed residue | Candidate terms | Gcd | Columns in the two Pascal lanes |
|---:|---:|---:|---:|---:|
| 16 | 1 | 14 | 1 | 4,340 |
| 32 | 9 | 6 | 1 | 2,170 |
| 64 | 25 | 3 | 1 | 1,086 |
| 128 | 57 | 2 | 149 | 542 |

The last product is $149\cdot171$. Its gcd with $N$ yields the full factor immediately. If the correct eight-bit ending 185 is supplied in advance, the interval contains just one compatible candidate, 149. That one-candidate price assumes the ending is available. Starting only with the product, the first query modulo 16 already visits four progressions, about one quarter of the public interval. On a 2,048-bit input that interval has width approximately $(1-1/\sqrt2)\sqrt N$. The large first batch explains why the cheap lookup with a supplied ending gives no comparable product-only runtime. [Direct replay and matched baselines](../tests/test_pascal_lane_equality_batch.py)
