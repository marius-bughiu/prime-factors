# How many Pascal columns does a two-sided search need?

For $3763=53\cdot71$, the first coefficient of row 3,762 with a nontrivial gcd occurs at column 954. If four positive scales and both row directions are available, the first hit moves to column 53. It comes from the falling row at scale 3, since $3\cdot71-4\cdot53=1$. The row choices depend only on 3,763 and the scale budget. The example was selected to have this short relation. [Integer controls](../tests/test_pascal_two_sided_menu.py)

Suppose $N=pq$ with distinct primes $p<q<2p$. Choose an integer $B$ known to satisfy $1\le B<p$. For example, a small fixed $B$ satisfies that promise on two 1,024-bit primes. At column $k$, ask whether any entry among the following $2B$ choices has gcd greater than one with $N$.

$$
\binom{aN-1}{k},\quad \binom{aN+k}{k},\qquad 1\le a\le B.
$$

Put $K=\lfloor N/(B+1)\rfloor$. Throughout $0\le k\le K$, the answer changes from false to true exactly once. Its first true index is
$$
T=p\min_{1\le a\le B}\min\big((aq\bmod p),\,p-(aq\bmod p)\big).
$$
The minimum is positive and at most $\lfloor p/(B+1)\rfloor$, so $T\le K$ and $\gcd(T,N)=p$. This expression describes the index. The queries defining it use only the product and budget. [Menu theorem](../PrimeFactors/PascalTwoSidedMenu.lean)

Lucas’s theorem gives the two thresholds at each prime. Dirichlet’s finite approximation theorem gives a scale $a\le B$ with $aq$ within $p/(B+1)$ of a multiple of $p$. A threshold at the larger prime could in principle be seen earlier. If that threshold is $qd<N$, then $d=|ap-bq|$ for a positive $b\le a$. The same menu contains scale $b$ with a smaller-prime threshold at most $pd<qd$. This establishes the assertion about the *first* positive answer. [Two directions and competing thresholds](where-the-two-scaled-pascal-rows-first-hit.md) · [Mathlib’s Dirichlet theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/DiophantineApproximation/Basic.html)

At 3,763 the public cap is 752. Binary search between the known false endpoint 0 and the known true endpoint 752 used nine further yes/no decisions. Computing all eight gcds per decision took 72 binomial evaluations in the bounded test. A sequential evaluation to the first hit would take 424 coefficient updates across the eight streams. Ordinary Fermat search starts at 62 and finds $62^2-3763=9^2$ on the first test. The matching weighted square also satisfies $425^2-48\cdot3763=1$. [Direct comparison](../tests/test_pascal_two_sided_menu.py) · [Rational approximation and weighted squares](choosing-a-short-fraction.md)

In general binary search costs at most $\lceil\log_2 K\rceil$ further decisions, each using up to $2B$ coefficient gcds. For a 2,048-bit input and $B=4$, the first bisection point is already at least $\lfloor 2^{2047}/10\rfloor$. Direct evaluation of a rising binomial there needs that many recurrence updates. An index bound or a count of supplied answers does not establish a faster way to obtain them. [Earlier square-root-index comparison](pascal-readout.md)
