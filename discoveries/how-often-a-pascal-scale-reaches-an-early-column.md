# How often does a Pascal scale reach an early column?

Among products of two distinct 1,024-bit primes whose product has 2,048 bits, **fewer than one in $2^{966}$** can reach a factor-revealing column by $65{,}536p$, even when the two-sided Pascal search tries all 65,536 scales. Here $p$ is the smaller prime and the sample is uniform on unordered qualifying pairs. The bound counts a success even if the winning scale is identified for free. [Lean population theorem](../PrimeFactors/PascalMenuCoverage.lean)

## Counting short columns exactly

For $N=pq$ with odd primes $p<q<2p$, write $r=q-p$. With scales $1\le a\le B<p$, the first factor-revealing column is $T=p\min_{a\le B}\|ar\|_p$, where $\|x\|_p$ is the distance to the nearest multiple of $p$. Each scale uses both $\binom{aN-1}{k}$ and $\binom{aN+k}{k}$. Thus $T\le pD$ exactly when some $ar$ is congruent to a signed integer of magnitude at most $D$. The unknown $p$ appears here to describe the outcome on a population. The tests on a given product use only $N$, $a$ and $k$. [First-column theorem and cost of obtaining the readings](how-many-pascal-columns-a-two-sided-search-needs.md)

Fix $p$, $1\le B<p$ and $0\le D<p$. Form the fractions $d/a$ with $1\le d\le D$, $1\le a\le B$ and $\gcd(d,a)=1$. On reducing each fraction modulo $p$ and identifying $x$ with $-x$, the number of distinct results is exactly the number of possible **odd integer partners** $p<q<2p$ meeting the same residue condition. Each sign pair gives residues $r$ and $p-r$. Exactly one is even and therefore gives odd $q=p+r$. Restricting $q$ to primes can remove some partners. [Exact image and sign-count theorems](../PrimeFactors/PascalMenuCoverage.lean)

When $2BD<p$, the count has a simpler exact formula. Write

$$P(D,B)=\sum_{d=1}^{D}\#\{1\le a\le B:\gcd(d,a)=1\}.$$

There are $2P(D,B)$ qualifying nonzero residues and $P(D,B)$ qualifying odd integer partners. Indeed, a collision gives $da'\equiv\pm d'a\pmod p$. Each cross product lies between 1 and $BD$, so their sum is strictly below $p$. The minus sign is impossible, and the plus sign gives equality over the integers. Reduction to lowest terms then identifies both fractions. This is the usual rational-reconstruction uniqueness bound. In this application it counts the lower tail of the first observed column. [Lean reduction to primitive fractions](../PrimeFactors/CircleMarkRationalFrequency.lean) · [Abbott, Theorem 3.1 with the bad modulus equal to one](https://arxiv.org/pdf/1303.2965#page=4)

Above this sufficient threshold, collisions depend on $p$. At $p=11$, $B=3$, $D=2$, all five primitive pairs still give distinct magnitudes despite $2BD=12$. At $p=31$, $B=4$, $D=5$, there are fifteen primitive pairs and fourteen magnitudes. Here $5/4$ and $4/3$ are opposite residues, since $5\cdot3+4\cdot4=31$. [Exhaustive integer controls](../tests/test_pascal_menu_coverage.py)

## What the row updates buy

A direct scan of all $2B$ streams through column $pD$ uses $2BpD$ coefficient updates. At the same update budget, a single two-sided scale can reach column $pBD$. This covers exactly $\min(BD,\lfloor p/2\rfloor)$ odd partners, which is **at least as many** as the $B$-scale scan covers for every $D\ge0$. If $BD<\lfloor p/2\rfloor$, the primitive fraction count is at most the rectangle area $BD$. Once $BD\ge\lfloor p/2\rfloor$, the single scale covers the whole population. The same comparison holds for any integer per-row endpoint $K$ by taking $D=\lfloor K/p\rfloor$ and observing that $BK\ge pBD$. [Equal-work theorem](../PrimeFactors/PascalMenuCoverage.lean)

The identities of the partners can change. For $p=103$, three scales through $7p$ cover 16 odd partners, including eight primes. The single scale through $21p$ covers 21 odd partners, including only seven primes. On the selected product $14{,}111=103\cdot137$, $3\cdot137=4\cdot103-1$. The first hit occurs at column 103 in the rising row at scale 3. Its gcd is 103. Advancing all six streams there costs 618 updates. The single scale first hits at column 3,502, or 7,004 updates in its two streams. The repository's Fermat search verifies this chosen pair in two steps. The work comparison quantifies one direct scan model. Bisection, bulk evaluation and searches that advance different rows to different endpoints have different costs. [Direct Pascal entries and prime census](../tests/test_pascal_menu_coverage.py)

## From a fixed prime to the full-width sample

Put $X=2^{1023}$. Each eligible pair has $X\le p<q<2X$, hence $q<2p$. For each of at most $X$ choices of $p$, at most $BD$ odd integers $q$ can qualify. This bounds the number of successful pairs by $XBD$, even after restricting to primes and to $pq\ge2^{2047}$. The repository's checked Chebyshev bound gives more than $2^{2046}/21{,}000{,}000$ eligible pairs. With $B=D=2^{16}$ their ratio is strictly below $2^{-966}$. The calculation uses no assumption of uniform prime residues. The chosen endpoint $2^{16}p$ is at least $2^{1039}$. The first hit can occur earlier, as early as $p$ itself. [Lean count and numerical inequality](../PrimeFactors/PascalMenuCoverage.lean) · [Checked prime population denominator](../PrimeFactors/ChebyshevPrimeSample.lean)
