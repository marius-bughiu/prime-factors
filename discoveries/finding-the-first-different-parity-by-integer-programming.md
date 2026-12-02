# Finding the first different parity without scanning a candidate interval

Given **two proposed pairs of endings** and any inclusive interval of grid sites, we can find their earliest differing parity, certify that the interval has none, or count every difference. The reduction uses five integer variables and ten linear inequalities, independent of the width and interval length. On a chosen grid of width $2^{521}-1$, the first difference is at $2^{519}$. An integer-set solver found it directly. Lean separately proves that the entire preceding interval contains no distinguishing site. [Reduction](../PrimeFactors/OddPrefixDifferencePolytope.lean) · [521-bit grid proof](../PrimeFactors/OddPrefixDifferencePolytopeControls.lean)

## What goes into the solver

Fix a positive odd width $d$ and two rows $(a,b)$ and $(c,e)$. The row bit at site $j$ is the parity of the sum of the least residues $ja\bmod d$ and $jb\bmod d$. A common product is unnecessary for comparing the predictions. If these are candidates for the same hidden factors, they must also pass the independently known product check.

Let $\Delta=a+b-c-e$. The five variables are the site $j$, the three integer quotients $A,B,C$ for the first three endings, and an integer $h$. Set $E=1-\Delta j+A+B-C+2h$. Impose the site bounds and the four strips

$$
0\le ja-dA,\quad jb-dB,\quad jc-dC,\quad je-dE\le d-1 ,
$$

where both bounds apply to **each** expression. The strips force $A,B,C,E$ to be the four floor quotients. Since $d$ is odd, the difference of the two predicted bits is odd exactly when $\Delta j-A-B+C+E$ is odd. The formula for $E$ enforces this, and then $h$ is unique. Thus every distinguishing site gives exactly one integer point and every integer point gives a distinguishing site. The equivalence applies to signed coefficients and arbitrary integer endpoints. [Fiber theorem and bijection](../PrimeFactors/OddPrefixDifferencePolytope.lean)

The polytope is bounded. The site bounds bound $j$, the first three strips then bound $A,B,C$, and the final strip bounds $h$. For endings and sites in $[0,d]$, every coefficient and right-hand side has $O(\log d)$ bits, including the coefficient containing $d\Delta$. Lenstra's fixed-dimensional feasibility algorithm therefore decides interval agreement in time polynomial in $\log d$. Binary search over the right endpoint needs at most $O(\log d)$ feasibility decisions for the earliest difference. Barvinok's fixed-dimensional counting theorem gives the same polynomial-in-input-length conclusion for the exact number of differences. These complexity conclusions invoke the published algorithms. The Lean proof establishes the input system and exact bijection. [Lenstra, 1983](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1983i/art.pdf) · [Barvinok, 1994](https://doi.org/10.1287/moor.19.4.769)

## Exact solver checks

The optional replay passes the ten integer inequalities to isl and asks for the lexicographically smallest point, with $j$ as the first coordinate. At width 101 it returns 22 for the rows $(51,5)$ and $(1,53)$ and reports an empty region through 21. The prime products 2,702,207 and 400,013 realize both predictions. Their exact inclusive parities and one-step ordinary midpoint certificates are recorded separately. [Solver replay](../experiments/odd_prefix_polytope.py) · [Prime-product controls](when-doubling-the-endings-settles-a-first-third-comparison.md) · [islpy set operations](https://documen.tician.de/islpy/ref_set.html)

For the wide check choose $d=2^{521}-1$ and let $t$ be the inverse of three modulo $d$. Take $(1,4t\bmod d)$ and $(4,t)$ and search from one through $\lceil d/3\rceil$. The solver returned $2^{519}$ and reported the interval ending one site earlier empty. The supplied rows are the project's known quarter-collision family. Lean verifies primality by Lucas–Lehmer and proves the same first site without trusting the solver. This is a 521-bit **comparison grid**. Finding the hidden endings of an unknown semiprime or obtaining its Jacobi-prefix parity is a separate problem. [Quarter family](../PrimeFactors/OddPrefixQuarterCollision.lean) · [Independent minimality proof](../PrimeFactors/OddPrefixDifferencePolytopeControls.lean)

With the optional package `islpy` installed, run `python3 experiments/odd_prefix_polytope.py 101 51 5 1 53`. Add `--high 21` for the empty interval. The standard test suite checks the exported inequality coefficients independently of isl. [Small integer replay](../tests/test_odd_prefix_polytope.py)
