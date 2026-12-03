# What a Boolean cubic reading can measure

Replacing a translated coefficient by the answer to “is it zero modulo $N$?” preserves the locations of its zeros and changes its finite differences. At $N=35$, the numeric readings have a nonzero second difference and identically zero third differences. The corresponding 0/1 answers have a nonzero sixth difference modulo 7. Modulo 5, **no order of differences vanishes at every starting point**. The distinction persists for the whole mixed-prime family. [Boolean difference proof](../PrimeFactors/CubicHasseBooleanDifferences.lean) · [Bridge to the actual readings](../PrimeFactors/CubicHasseBooleanMask.lean)

## Which zero sites are visible?

Let $N=pq$ with distinct odd primes $p=6a+5$ and $q\equiv1\pmod3$, and assume $(p-1)/2<q$. The input curve is $X^3+b$ with $q\nmid b$. At each chosen integer $t$, an oracle reports 1 if the true translated central coefficient is zero modulo $N$ and 0 otherwise. Its answer depends only on $t\bmod q$. The zero set $S$ in that field contains zero and is proper. An integral lag preserves every answer exactly when $q$ divides the lag. This identifies what a complete period measures. Reading a complete period still requires $q$ positions if they are scanned one by one. [Exact period and observation model](../PrimeFactors/CubicHasseBooleanMask.lean)

The local cross polynomial has the form $t^2 P_b(t^3)$. Let $m$ count the **distinct nonzero cubes** $y$ in the split field that are also roots of $P_b$. Each such $y$ has three cube roots, so $z=|S|=1+3m$. A repeated root counts once. Across all $N$ translation locations, exactly $pz$ answers are 1. [Cubic-orbit count](../PrimeFactors/CubicHasseBooleanMask.lean) · [Compressed polynomial](../PrimeFactors/CubicHasseUnitTwists.lean)

A gcd of the sampled **location** $t$ is available even before querying the oracle. The following counts are over one complete period modulo $N$, restricted to locations where the oracle says 1. The coordinate modulo $p$ is free and the coordinate modulo $q$ belongs to $S$. This gives the table directly by the Chinese remainder theorem. For one uniform location, the probability of both a positive answer and a proper gcd of the location with $N$ is $(p+z-2)/(pq)$. [Direct count on all 209 locations](../tests/test_cubic_hasse_boolean.py)

| $\gcd(t,N)$ | Number of positive locations |
| --- | ---: |
| 1 | $(p-1)(z-1)$ |
| $p$ | $z-1$ |
| $q$ | $p-1$ |
| $N$ | 1 |

## Why thresholding changes the degree

For a nonempty proper subset $S$ of the prime field, its 0/1 indicator has the polynomial representative

$$
 I_S(X)=\sum_{a\in S} [1-(X-a)^{q-1}].
$$

Its coefficient at degree $q-1$ is $-z$, which is nonzero in the field. Root counting gives uniqueness among representatives of degree less than $q$. Write $\Delta_h f(t)=f(t+h)-f(t)$ for a nonzero field stride $h$. For $0\le k<q$, the $k$th difference has a nonzero value at **at least $k+1$ starts**. A singleton zero set attains this bound at every order, as the true mixed example $5\cdot7$ does. The $(q-1)$st difference equals the same number $z$ at every start. The next order vanishes modulo $q$. These are finite-field interpolation facts. The top difference takes $q$ distinct raw sites in its ordinary finite-difference formula. [Lean proof with the sharp singleton case](../PrimeFactors/CubicHasseBooleanDifferences.lean) · [Schauz on grid interpolation and coefficient formulas](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v15i1r10)

A first difference also quantifies the cost of checking a proposed lag from pairs of raw answers. Across all ordered distinct field sites $(x,y)$, exactly $2z(q-z)$ pairs disagree. Thus a uniform start and a uniform nonzero lag give disagreement probability $2z(q-z)/(q(q-1))$. For a singleton zero set, *each* nonzero lag disagrees at exactly two starts. With fresh independent uniform starts, detecting one such disagreement then takes $q/2$ comparisons on average, two oracle answers per comparison before any reuse. This measures a specified pairwise comparison with a nonperiodic lag. A run of matches alone does not certify that the lag is a period. [Sharp support theorem](../PrimeFactors/CubicHasseBooleanDifferences.lean)

Reducing the same integer bits modulo $p$ yields a different result. Their period still divides $q$ and $q$ is invertible modulo $p$. Every positive difference sums to zero over the cycle. If a positive difference were constant, its value times $q$ would vanish, so its value would be zero. Descending the difference orders would force the original word to be constant. Consequently some starting point survives every order modulo $p$, and hence modulo $N$. The full-composite numeric degree test cannot use these Boolean differences as a drop-in replacement. [Different-characteristic theorem](../PrimeFactors/CubicHasseBooleanMask.lean)

A fixed affine change of a *numeric* value, $f(t)\mapsto u f(t)+v$, scales every positive difference by $u$. If $u$ is a unit modulo $N$, this preserves the zero status of those differences. Thresholding *after* the affine change is a different observation. If $v$ is nonzero modulo the inert prime $p$, every transformed value is nonzero modulo $N$ and the binary oracle returns the same answer everywhere. [Numeric scaling](../PrimeFactors/CubicHasseBooleanDifferences.lean) · [Constant Boolean output under an offset](../PrimeFactors/CubicHasseBooleanMask.lean)

## An exact query bound for a hidden unit

For the inert prime 11, the cross polynomial is $t^2(330b+3003t^3)$. Fix any split prime $q\ge19$ and suppose the nonzero unit $b\bmod q$ is **hidden**. Both coefficients are units. As $b$ varies, the extra zeros are the three roots of $t^3=y$, where $y=-330b/3003$ ranges over the nonzero field elements. Put $M=(q-1)/3$. Exactly $2M$ choices of $b$ give the singleton $\{0\}$ and each of the $M$ cube orbits occurs for exactly one further choice. [Two-term polynomial and indistinguishability proof](../PrimeFactors/CubicHasseHiddenUnitQueries.lean)

Determining whether there is one zero or four takes **exactly $M$ queries in the worst case**, even with adaptively chosen positions. Along the transcript of a singleton, each queried nonzero location tests one cube orbit. If any orbit remains untouched, the unit selecting it yields exactly the same transcript. One representative of every orbit suffices. For a uniform hidden unit and a budget of $t\le M$ distinct orbit tests, the optimal success probability is $(2M+t)/(3M)$. A positive observation identifies each of the $t$ tested orbit cases. Among the remaining units, a singleton is the majority. An exact procedure that stops at the first positive-orbit observation uses $(5M+1)/6$ queries on average. These last two counts follow from summing over the $3M$ units. The lower bound charges only raw membership queries and grants knowledge of $q$. If $b$ is supplied, additional algebraic information is available and this query lower bound does not apply. [Finite-field lower bound](../PrimeFactors/CubicHasseHiddenUnitQueries.lean) · [Exhaustive hidden-unit control](../tests/test_cubic_hasse_boolean.py)

At the balanced example $11\cdot19=209$, 12 of the 18 hidden units have only the zero at 0. For $b=18$, the zero residues modulo 19 are $0,4,6,9$. After five distinct orbit queries an optimal guess is right for 17 of the 18 units. A sixth settles the final ambiguity. The tests compute each original numeric coefficient by literal binomial expansion before thresholding. For larger $q$ the fixed factor 11 makes this family unbalanced. A query here is a **supplied** yes/no answer about a coefficient at half the product index. The analysis gives no inexpensive implementation of that oracle on general large inputs. [Independent tests](../tests/test_cubic_hasse_boolean.py)

At the selected unbalanced product $341=11\cdot31$, 20 of the 30 unit residues give the singleton and ten give a distinct three-site orbit together with zero. Ten queried orbit representatives are necessary and sufficient on the singleton path when the unit is hidden. [Direct public-coefficient expansions](../tests/test_cubic_hasse_boolean.py)
