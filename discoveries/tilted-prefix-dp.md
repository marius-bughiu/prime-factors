# Count rows by the primes they can still use

For two 1,024-bit primes with a 2,048-bit product, the [lifted search](tilted-lifted.md) now has a **6.25% smaller upper bound** on its two lists combined. The bound goes from about $2^{402.785366}$ to $2^{402.692284}$ entries. The search uses the same starting guesses, powers and block schedule. We can put a lower ceiling on how often it needs many blocks. The actual lists remain much too large to construct.

The key question concerns a counting proof. A small prime sometimes divides both weights of a row. Its usual square test then fails. Separately, we can leave some still usable primes out of the count to make an error estimate smaller. Each omission costs a factor of two. It pays to account for **which primes are still usable** when making that choice.

## An example of a skipped prime

With primes 5, 7 and 11, suppose the test at 11 fails. If we decide to omit one available prime, that prime is 7. The earlier product of error factors from the usable primes was $6\cdot8=48$. The new one is $2\cdot6=12$, including the two possible roots allowed at 7. The main term doubles. Omitting both usable primes reduces the error factor to four and multiplies the main term by four. We can compare these options for an entire group of rows without learning a factor of the input.

## Keeping the two costs separate

Use the [60-prime modulus](skip-half-the-starting-rows-again.md) $m$, with 56 selected tests. Write $N=pq$ and check $\gcd(12m,N)=1$. For a row with weights $a,t$, put $d=\gcd(a,m)=\gcd(t,m)$. In the [divisor expansion](counting-exceptional-tilted-rows.md), a failed prime $\ell\mid d$ has three terms. It is either unassigned, assigned to the first coordinate, or assigned to the second. The assigned primes give disjoint divisors $c_1,c_2$ of $d$. Put $c=c_1c_2$. Each term at a failed prime carries the [primitive multiplicity](which-weights-can-the-search-return.md) $a_\ell=(\ell-1)/2$. Write $\lambda=\prod_{\ell\mid d}a_\ell$.

Use the [four families of smoothed rectangles](tilted-phases.md) with 30 slices and smoothing denominator 15. Let $Q_g$ be the rounded smoothed area numerator and $C_g$ the character error coefficient for family $g$. They are the quantities before interpolation or clipping. For any assignment, omit the largest $k$ primes among the active primes $\ell\nmid d$, or all of them if fewer are available. Let $s$ be the actual number omitted and $E$ the set retained. Apart from the endpoint term, the bound is

$$
Q_g A/m^3+C_g B,\qquad
 A=\frac{2^s m^3\lambda}{d^2c},\qquad
 B=2^s\lambda\prod_{\ell\in E}(1+\ell).
$$

For the endpoint term allow both roots at every active prime. Its combined smoothed multiplier $W$ comes from the [width and prefix bounds](four-families-of-tilted-weights.md). The endpoint after exchanging the two symmetric assignments where needed is $W 2^{\#\mathrm{active}}\lambda/(dc_1)$. The number of selected failures and the orientation tests depend only on $d$. Both remain unchanged on swapping $c_1,c_2$.

## Computing all options together

Add the primes in increasing order. When adding $\ell$, it is the largest prime so far. The previous state used to build the next state with budget $k$ depends on whether this prime is active. The table gives multiplicative changes. The last column uses the common denominator $m^2$ for the endpoint.

| New term | Previous budget | $A$ multiplier | $B$ multiplier | Endpoint numerator multiplier |
| --- | ---: | ---: | ---: | ---: |
| Active, $k=0$ | 0 | $\ell^3$ | $1+\ell$ | $2\ell^2$ |
| Active, $k>0$ | $k-1$ | $2\ell^3$ | 2 | $2\ell^2$ |
| Failed, no assignment | $k$ | $\ell a_\ell$ | $a_\ell$ | $\ell a_\ell$ |
| Failed, both choices summed | $k$ | $2a_\ell$ | $2a_\ell$ | $(1+\ell)a_\ell$ |

Sum the two failed entries in the last column to get $(2\ell+1)a_\ell$. At the empty list every budget starts with both weights equal to one. The calculation uses budgets 0 through 21. Additional choices could only lower the bound.

Group terms by three integers.

1. The number $j$ of failed selected primes, up to 12.
2. A size estimate obtained by summing rounded logarithms of $\ell^2/(\ell+1)$ for every unassigned failed prime and of $\ell^3/(\ell+1)$ for an assigned one.
3. The first failure among the six largest primes in descending order, using seven when none fails.

The second key is computed from integer bit lengths. Even a poor estimate is safe because it only chooses which terms to add together. There are 7,888 final groups for each budget. For every group and family, take the least of the 22 aggregate bounds $\lceil Q_g\sum A/m^3\rceil+C_g\sum B$. All 22 options cover exactly the same assignments. The computation can reuse the integer weights when the rectangle constants change.

For each exact $j$ try [orientation prefixes](one-ordering-and-a-smaller-shared-table.md) of lengths one through six. If the third key exceeds the prefix length, half the unfiltered bound suffices for strict comparisons. Otherwise use it in full. Charge all possible tied lifts at that length once, round upward and minimize over lengths. Let $E_j$ be the result. Starting with the previous tail at 13, use

$$
U_j=\min\bigl(U_j^{\rm previous}, E_j+U_{j+1}\bigr).
$$

Primes and assignments outside the retained range are never silently dropped. The old bounds still cover every row with at least 13 failures.

| Minimum failed tests | Earlier row bound, log₂ | New row bound, log₂ |
| ---: | ---: | ---: |
| 4 | 398.7994 | 398.2535 |
| 6 | 391.6606 | 391.1236 |
| 8 | 383.6856 | 382.9573 |
| 10 | 374.9359 | 373.9771 |
| 12 | 366.5488 | 365.3504 |

Keeping the [same ten bands](tilted-lifted.md) leaves the shared table charge at about $2^{401.404177}$. The bound for the row powers falls from $2^{402.086597}$ to $2^{401.932322}$. The cost of the proof calculation is separate. The search still pays for row generation, order checks, polynomial evaluation, gcds and factor recovery.

## Checks and product-only replay

We chose $N=2,675,005,564,502,867$ to exercise a hit on a row with exactly one failed test. Using $P=2^{26}$ and $m=77$, the [bounded search](../experiments/tilted_lifted.py) generated 30 rows, including 20 with no failed test and ten with one. The full-product collision satisfies

$$
11(p+q)=560,637,132+24\cdot77^2\cdot4,061=1,138,501,188.
$$

Solving the quadratic gives **50,000,047** and **53,500,061**. Two further comparisons outside the valid interval produced proper gcds. The replay used 16 sign walks, 14 Gray-step products, 6,580 shared powers, 50 row powers, 18,326 order gcds and 329,000 comparison gcds. The counting change leaves this small run unchanged.

[Lean](../PrimeFactors/TiltedPrefixDP.lean) checks the area denominator, the two-component recurrence and its aggregation, the freedom to choose a budget by group, the tail inequality, the fixed schedule cost and the example identities. The analytic input, assembly of the grouped counts and their evaluation remain part of the written argument and [integer calculation](../experiments/tilted_prefix_dp.py). The [tests](../tests/test_tilted_prefix_dp.py) compare the grouped recurrence with independent expansion into four labelled choices per prime, including separate assignments to each coordinate. Run **python3 -m experiments.tilted_prefix_dp** to reproduce the count, the 4,096-assignment control and the factorization.
