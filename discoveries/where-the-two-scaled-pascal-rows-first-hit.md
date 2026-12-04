# Where the two scaled Pascal rows first share a factor

For $N=247=13\cdot19$, the first entry of $\binom{N-1}{k}$ sharing a factor with $N$ occurs at column 78. Allowing both $\binom{aN-1}{k}$ and $\binom{aN+k}{k}$ for $a=1,2$ moves the first hit to column 13. It occurs in $\binom{507}{13}$, whose gcd with 247 is 13. This example was chosen to show how the extra scale changes the first column. [Exact integer tests](../tests/test_pascal_two_sided_threshold.py)

Let $r$ be either prime factor of $N$, let $s=aN/r$, and write $h=s\bmod r$. If $1\le a$ is below both primes, then $0<h<r$. For every $0\le k<r^2$, Lucas's theorem gives the following exact intervals. [Lean thresholds](../PrimeFactors/PascalTwoSidedThreshold.lean)

| Coefficient | Columns divisible by $r$ below $r^2$ |
|---|---|
| $\binom{aN-1}{k}$ | $rh\le k<r^2$ |
| $\binom{aN+k}{k}$ | $r(r-h)\le k<r^2$ |

In the falling row the lowest base-$r$ digit of $aN-1$ is $r-1$. The next digit is $h-1$, so divisibility starts when $\lfloor k/r\rfloor$ reaches $h$. In the rising row the lowest digits of $aN+k$ and $k$ coincide. Divisibility starts when adding $\lfloor k/r\rfloor$ to $h$ produces a carry. The falling coefficient is defined to be zero beyond its finite row. If $s<r$, its stated threshold equals $aN$, the first column outside the row. For example, 19 divides none of the 247 valid entries of row 246. The earlier unscaled result already determines the first falling-row hit at the smaller prime for every factor ratio. [Earlier first-hit theorem](how-a-count-of-pascal-columns-reveals-a-prime.md) · [Mathlib's Lucas congruence](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Choose/Lucas.html)

For $p<q$ and all scales from 1 through $B<p$, a hit at the larger prime cannot occur first. Indeed, any candidate $qd<N$ has $0<d<p$ and $d=|ap-bq|$, with $b$ the floor or ceiling of $ap/q$. Then $1\le b\le a$. At scale $b$, one of the two smaller-prime thresholds is at most $pd<qd$. The first column therefore has gcd $p$ with $N$ even if only its index is supplied. [Comparison of the two primes](../PrimeFactors/PascalTwoSidedThreshold.lean)

The example's reduction in column number gives concrete costs for a straightforward implementation. Advancing four streams through column 13 takes 52 coefficient updates if every stream is evaluated at every column. The earlier square-root-index identity uses 15 updates in one stream and returns 19. Fermat's method needs one square test because $16^2-247=3^2$. More generally a target depth $K$ costs $2BK$ updates for this full scan. In a model with a supplied exact coprimality test at any index, doubling and binary search take logarithmically many probes per stream. The two thresholds at scale 1 ensure a first hit at or before $p\lfloor p/2\rfloor$, so the first power-of-two probe reaching that hit is still below $p^2$, where each stream’s indicator of a nontrivial gcd is monotone. The integer cost of each such probe depends on computing the coefficient residue. A faster way to do that from $N$ alone remains open. [Square-root identity and interval comparison](pascal-readout.md)
