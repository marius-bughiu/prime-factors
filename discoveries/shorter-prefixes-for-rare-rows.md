# Shorter prefixes for rare rows

The weighted search uses two lists. A **baby** records one candidate exponent. A **giant** records a possible remainder of the smaller factor and the part of the exponent interval being searched. Most remainders can use the same short list of exponents. A few remainders need many more candidates. We can serve those rows by storing a short prefix of the extra candidates and reusing it several times.

For a 2,048-bit product of two distinct 1,024-bit primes, the resulting bound on the two lists together is **15.81% of the previous folded budget**. This includes the [bound on repeated rows](counting-exceptional-tilted-rows.md) and its explicit character-sum input. The counts come from integer arithmetic on small coefficient arrays. This search still budgets about $2^{404}$ records. No such table has been built.

| Search | Baby records, $\log_2$ | Giant records, $\log_2$ | Combined, $\log_2$ |
| --- | ---: | ---: | ---: |
| [Previous folded budget](tilting-the-factor-sum.md) | 405.459432 | 406.039100 | 406.778185 |
| New schedule, charging every row | 403.921904 | 404.154931 | 405.043117 |
| New schedule, merging identical rows | 402.032440 | 403.728916 | 404.116872 |

Each entry describes a sufficient budget. The comparison changes the modulus, the index representation and the schedule. It does not imply a corresponding speedup in elapsed time. All original unit remainders still need processing before any merging. The setup and order search are counted separately below.

## One table for all failure counts

Take $N=pq$ with $p<q$, $P=2^{1024}$, and use the squarefree modulus $m=307\#/6$, the product of the 61 primes from 5 through 307. Set $L=24m^2$ and $K=\lfloor\sqrt{36000m/293}\rfloor$. Use the [tilted bound](tilting-the-factor-sum.md) with $D=P-\lfloor707P/1000\rfloor$, $E=\lfloor12mP/(K+1)\rfloor$,
$$
W=\left\lfloor\frac{(KD+E)^2}{4KPL}\right\rfloor,\qquad H=1+\lceil W/2\rceil.
$$
Write $C$ for the **bottom** of a row's interval, obtained by subtracting $L(H-1)$ from its center. The true weighted sum is $ap+tq=C+Li$ with $0\le i<2H-1$. We pay for the full signed interval here. Folding indices of opposite signs could destroy the local conditions.

Use the 56 primes $\ell$ from 19 through 307, of product $M$. A CRT shift $0\le z<M$ for the row puts $x=i+z$ in a fixed allowed set at each selected prime where the leading coefficient is nonzero. These are the [local image and shift conditions](../PrimeFactors/TiltedResidues.lean). If $d$ coefficients vanish, then at most $d$ tests can fail. The position $x$ lies in the first
$$
T=\left\lceil\frac{2H+M-2}{M}\right\rceil=2{,}410{,}320
$$
complete periods. In particular $0\le x<TM$ even at the last possible shift.

Choose nondecreasing positive chunk counts $c_0,\ldots,c_{56}$ and put $w_j=\lceil T/c_j\rceil$. For a residue $a$ modulo $M$ failing exactly $j$ tests, store the labels $a+Mk$ for $0\le k<w_j$. Each stored label gives one power of $v=u^L\bmod N$, where $u$ is the selected base. For a row with $d$ degeneracies, make $c_d$ giants at offsets $bMw_d$ for $0\le b<c_d$. The first few choices in the merged calculation are

| Degeneracies $d$ | Chunks per row $c_d$ | Periods per chunk $w_d$ |
| ---: | ---: | ---: |
| 0 through 5 | 1 | 2,410,320 |
| 6 | 5 | 482,064 |
| 7 | 28 | 86,083 |
| 8 | 165 | 14,608 |
| 9 | 968 | 2,490 |

To see why this works, divide $x$ by $Mw_d$. The quotient $b$ is below $c_d$. The remainder $y$ has the same local tests as $x$, since the offset is a multiple of $M$. If $j$ tests fail, then $j\le d$ and $w_j\ge w_d$. Consequently $y$ is in the shared table.

The giant at this offset is $u^{a+tN-C+L(z-bMw_d)}$, where $a,t$ now denote the row weights. It matches $v^y$ modulo $p$ on the correct row by the [original weighted identity](../PrimeFactors/TiltedTraceBand.lean). A whole-product equality calls for the exact quadratic test with $C+L(bMw_d+y-z)$ after checking the decoded range. The [polynomial search](skipping-the-full-weighted-table-scan.md) can process the remaining differences. There is only one possible whole-product match on the correct giant because the stored powers are distinct modulo each prime. The order check below ensures that property.

## How to price and choose the lengths

At $\ell$, [Stănică's translated union](https://arxiv.org/html/2611.06580v1#S3) of the two quadratic images excludes $f_\ell=(\ell-\chi_\ell(-1))/4$ residues. The number $A_j$ failing exactly $j$ tests in one period is the coefficient of $X^j$ in
$$
\prod_{\ell\mid M} ((\ell-f_\ell)+f_\ell X).
$$
Use $G_0=\varphi(m)$ and let $G_j$ bound the number of records with **at least** $j$ degenerate positions. Then the two list sizes are bounded by
$$
B=\sum_{j=0}^{56} A_jw_j,\qquad
R=G_0c_0+\sum_{j=1}^{56}G_j(c_j-c_{j-1}).
$$
The second formula charges every increase only to rows reaching that threshold. Subtracting two upper bounds would be unsafe as a count of rows with exactly $j$ degeneracies. Algebraically the same budget can be rewritten as $\sum_{j=0}^{56}(G_j-G_{j+1})c_j$ with $G_{57}=0$.

The [integer calculation](../experiments/tilted_trace_schedule.py) minimizes this budget for the given bounds and whole-period schedule. At each level and candidate chunk count $c$, add $A_j\lceil T/c\rceil + (G_j-G_{j+1})c$ to the best cost at the previous level with count at most $c$. Prefix minima implement this step. For any fixed width, replacing every count by the smallest count giving that width preserves monotonicity and can only reduce the price. Such a count is either at most $\lfloor\sqrt T\rfloor+1$ or has the form $\lceil T/k\rceil$ for $k\le\lfloor\sqrt T\rfloor+1$. This takes $O(57\sqrt T)$ integer operations and stored backpointers. The argument optimizes this particular upper bound.

## What setup still costs

**Original remainders.** A scan through $m-1$ gcd tests would exceed the new two-list bound. Instead enumerate tuples of nonzero residues at the 61 primes using a mixed-radix counter. At prime $r$, precompute the CRT coefficient $e_r=(m/r)((m/r)^{-1}\bmod r)$ and the two contributions $e_rx,e_rx^{-1}\bmod m$ for each $x=1,\ldots,r-1$, with the inverse first taken modulo $r$. There are 8,516 nonzero entries across the primes, plus 61 CRT coefficients. Changing one digit subtracts the old pair and adds the new pair modulo $m$. Every radix is at least four, so fewer than $4\varphi(m)/3$ digit changes visit all $\varphi(m)$ rows including carries. For the resulting residue $j$ and its inverse $b$ modulo $m$, one step $b(2-jb)\bmod m^2$ supplies the inverse modulo $m^2$ because $1-jb(2-jb)=(1-jb)^2$.

This still forms $\varphi(m)$ centers, with $\log_2\varphi(m)=403.560932$. A cache keyed by $j^2\bmod m$ needs $\varphi(m)/2^{61}$ continued-fraction computations since every unit square has exactly two roots at each prime. Merging costs up to $\varphi(m)$ insertions of $(a,t,C)$ or a sort of the same records. The remaining records need local tests and CRT shifts at up to 56 coordinates each. Giant powers must be generated for every charged chunk.

**Baby labels.** Precompute the local allowed sets by marking squares and translating the complementary class. The 56 residue tables have 8,524 entries altogether. Iterate all $M$ residue tuples once, now including zeros. Maintain the CRT residue and the number of failed tests, updating the two when a digit changes. The smallest radix is 19, so fewer than $19M/18$ digit updates suffice. Emit only the $w_j$ labels for this residue, adding $M$ each time. This produces $B$ labels without a scan through $TM$. One modular exponentiation per residue and multiplication by $v^M$ for successive occurrences suffice. Polynomial multiplication, tree storage, sorting, comparisons and big-integer arithmetic remain additional costs.

**Order checks.** Use the [450 deterministic bases](why-450-small-primes-suffice-for-the-weighted-search.md). For each $v=u^L$, certify the exact rectangle $s=2^{205}$, $t=5\cdot2^{203}$, so $st=5\cdot2^{408}>TM$. This covers every positive difference between stored exponents. Across all attempts there are at most 450 stride exponentiations and $450(s+t)<2^{215}$ whole-product power positions. At most one whole-product miss needs local certification. The same powers support the degree-$s$ product evaluated at $t$ points with at most one refinement over $s$ differences. A scalar scan through $st$ positions would cost much more.

For a return $h\le st$, trial division through $\lfloor\sqrt h\rfloor<2^{206}$ factors the public index. Across 450 attempts the sum of those cutoffs is less than $2^{215}$, with at most $450\cdot410$ successful prime removals. The stride has 126 factors with multiplicity and $h$ has at most 410, giving at most 241,200 stripping probes and 450 lcm updates. Each probe needs a power and a gcd. A proper factor stops the search. If every return instead supplies equal local orders, their lcm $D_*$ kills all 450 bases. Using the actual largest base gives
$$
3181^{87}<2^{1023},\qquad \binom{450}{87}>2^{314}.
$$
The [distinct-products argument](../PrimeFactors/WideModulus.lean) implies $D_*>2^{314}$. The single final search through $p+q\equiv N+1\pmod{D_*^2}$ below $2^{1025}$ uses at most $2^{397}$ sums. This fallback and the weighted search are alternative branches. No input needs a full weighted search for each base.

## Checks and limitations

[Lean](../PrimeFactors/TiltedNested.lean) checks table coverage, both counting inequalities, the signed padding, the order rectangle, the stripping budget and the strengthened joint-order fallback. The [row estimates](counting-exceptional-tilted-rows.md) explain the external analytic input. Python computes the coefficient arrays and optimizes the finite schedule.

Run `python3 -m experiments.tilted_trace_schedule`. With four primes 5, 7, 11, 13 and 29 periods, the program compares the sparse generator with direct enumeration and checks all 582,146 admissible combinations of position and degeneracy count. An independent exhaustive check covers all 792 monotone schedules at eight periods and five levels.

A separate small search takes $N=2{,}740{,}546{,}749{,}803$, $P=2^{21}$, $m=M=35$ and $u=2$. This input was selected to exercise a failure on the true row. Its 24 original remainders merge into 20 records. The three widths are 5, 3 and 1 periods. The true shifted index is 107, which fails one local test. Its second chunk subtracts $3\cdot35=105$, leaving the stored label 2. That whole-product equality recovers $1{,}468{,}079\times1{,}866{,}757$. The control uses 175 order gcds, 141 babies, 24 giants and 3,384 direct pair gcds. It checks every CRT lane against the original small layout. It uses direct comparisons to test coverage and recovery, with no timing extrapolation.
