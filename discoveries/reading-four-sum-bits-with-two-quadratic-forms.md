# Reading four bits of the prime sum with two quadratic forms

For $N=568759$, the identity $2\cdot542^2-137^2=N$ tells us that the sum of its two primes ends in binary **1000**. The scan finds that identity using only $N$. For $830903$, exhausting 52 candidates gives **0000**. These products have the same remainder modulo $2^{18}$. At 2,048 bits the shorter of the two scans studied here still takes about $0.057884\sqrt N$ candidate square roots on a miss. [Matched inputs and sum residues](../PrimeFactors/DyadicSquareDecisionControls.lean) · [Checked scan](../PrimeFactors/PositiveTwoNormScan.lean)

## From a square decision to a sum

Suppose $N=pq$ for distinct odd primes. When $N\equiv3\pmod 8$, ask whether $-2$ is a square modulo $N$. When $N\equiv7\pmod 8$, ask the same question about $+2$. In **both** cases a yes gives $p+q\equiv N+1\pmod{16}$ and a no gives $p+q\equiv N+9\pmod{16}$. The two possibilities already agree modulo eight. Finding a representation, or ruling out every representation, determines the fourth bit. [Sum theorem](../PrimeFactors/SingleSquareSumModSixteen.lean) · [Earlier square-decision table](what-one-square-decision-tells-us-about-the-prime-sum.md)

**For $N\equiv3\pmod 8$**, the test searches for $N=a^2+2b^2$ in nonnegative integers. For every positive $N$, a modular square root of $-2$ implies such a representation. For squarefree $N$, the converse holds as well. Set $h=\lfloor\sqrt{N/3}\rfloor$. Every representation either has $a>h$, has $b>h$, or is the single corner $(h,h)$. The scan tests that corner once, then scans the two allowed $a$ classes modulo eight above $h$ through $\sqrt N$, and odd $b$ above $h$ through $\sqrt{N/2}$. Each trial computes the missing coordinate by an integer square root and checks its square. For a 2,048-bit input, the full schedule uses between 17.053% and 17.055% of $\lfloor\sqrt N\rfloor$ in candidate roots. The original scan over $a$ alone uses about 25%. The two-coordinate scan takes three setup roots. The original scan takes one. [Negative-two equivalence](../PrimeFactors/NegativeTwoNormDecision.lean) · [Disjoint ranges and work bounds](../PrimeFactors/NegativeTwoChartBudget.lean)

**For $N\equiv7\pmod 8$**, a modular square root of $+2$ implies $N=2y^2-x^2$ with $0\le x<y\le\sqrt N$. If $2x\le y$, search even $y$ in $(\sqrt{N/2},\sqrt{4N/7}]$. Otherwise set $u=2y-x$, $v=y-x$. Then $u^2-2v^2=N$. Search $u$ in $(\sqrt N,\sqrt{9N/7}]$ with $u^2\equiv N+2\pmod{16}$, two residue classes modulo eight. For squarefree $N$ either type of witness proves that $+2$ is a square modulo $N$, and exhausting both ranges proves a no. The full schedule uses between 5.788% and 5.789% of $\sqrt N$ at 2,048 bits, versus 14.644% to 14.645% for scanning all eligible even $y$. Three setup roots suffice. The upper endpoints are $\lfloor g/3\rfloor$ and $\lfloor g/2\rfloor$ for $g=\lfloor\sqrt{36N/7}\rfloor$. The even-only baseline uses two setup roots. [Two-form equivalence](../PrimeFactors/PositiveTwoNormDecision.lean) · [Exact counts and shared root](../PrimeFactors/PositiveTwoChartBudget.lean)

## Four matched controls

The roots column gives candidate checks through the first witness, followed by the number scheduled for a full pass. Each row also requires three setup roots. The displayed factors independently check the answer. [Control receipt](../benchmarks/two-norm-sum-readings.json)

| Product | Factors | Square decision | Witness | Roots used / scheduled | Sum mod 16 |
|---:|---|---|---|---:|---:|
| 2,419 | 41 × 59 | $-2$ yes | $49^2+2\cdot3^2$ | 1 / 9 | 4 |
| 2,867 | 47 × 61 | $-2$ no | Both ranges exhausted | 10 / 10 | 12 |
| 568,759 | 607 × 937 | $+2$ yes | $2\cdot542^2-137^2$ | 5 / 45 | 8 |
| 830,903 | 883 × 941 | $+2$ no | Both ranges exhausted | 52 / 52 | 0 |

## Comparison with balanced trial division

The replay enumerated all unordered pairs of distinct 9-bit primes giving an 18-bit product and all such 10-bit pairs giving a 20-bit product. Of 543 and 1,718 full-width products respectively, 277 and 871 fell in the two branches above. An independent check enumerated squares modulo each known prime. Every decision agreed with that check, and every sum reading agreed with the actual prime sum. The table reports first-hit or exhaustive-miss counts, including setup roots in each scan. [Reproducible experiment](../experiments/two_norm_sum_readings.py) · [Counts by branch and answer](../benchmarks/two-norm-sum-readings.json)

| Factor bits | Decision | Products | Two-coordinate roots | Original roots | Modulo-3 comparator roots | Trial prime remainders |
|---:|---|---:|---:|---:|---:|---:|
| 9 | $-2$ | 141 | 7,277 | 9,842 | 4,325 | 906 |
| 9 | $+2$ | 136 | 2,446 | 4,921 | — | 858 |
| 10 | $-2$ | 436 | 42,940 | 59,857 | 26,040 | 4,946 |
| 10 | $+2$ | 435 | 14,924 | 32,638 | — | 4,885 |

For the extra $-2$ comparison, reducing $N=a^2+2b^2$ modulo three forces $3\mid b$ when $N\equiv1$ and $3\mid a$ when $N\equiv2$. The replay scans the corresponding single coordinate. It used the fewest roots in both measured $-2$ populations. Trial division recovered both primes after fewer remainder tests in every row. It used a shared 1,024-byte prime sieve, then one setup root, a ceiling division, two binary searches and a final cofactor division per product. The negative two-coordinate scan also tests its corner once per product. Both scans use integer arithmetic and square comparisons. Roots and remainders are different operation counts, and the receipt records no timing comparison. [Schedules, sieve costs and validation](../benchmarks/two-norm-sum-readings.json)

The form $a^2+2b^2$ and its modular criteria are classical. Cornacchia’s algorithm can recover a primitive positive-form representation from a suitable supplied modular root. Here the scan starts with the product alone and returns the sum modulo 16. For comparison, Harvey and Hittmeir prove a deterministic algorithm for complete factorization in $O(N^{1/5}\log^{16/5}N/(\log\log N)^{3/5})$ bit operations. A square-root-length scan for one sum bit still leaves general balanced 2,048-bit factorization open for this approach. [Soundararajan’s notes](https://math.stanford.edu/~ksound/Math152A10/Solution6.pdf) · [Cornacchia’s algorithm](https://www.lix.polytechnique.fr/Labo/Francois.Morain/Articles/cornac.pdf) · [Harvey and Hittmeir](https://arxiv.org/abs/2105.11105)
