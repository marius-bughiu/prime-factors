# Counting exceptional tilted rows

A tilted search normally skips many possible positions using small primes. When a prime divides both weights, its local test can become useless. To budget the slower fallback, we need an upper bound on the number of rows where that happens many times.

For a 2,048-bit input, take the squarefree modulus $m=307\#/6$ and count failures at primes from 19 through 307. At least eight failures can occur on at most $2^{397.253}$ rows. After merging rows with identical weights and center, the bound is **below $2^{390}$ distinct records**. This calculation uses the product and public parameter limits. It puts no distribution assumption on either factor or on the chosen directions.

| Minimum number of failures | Before merging, $\log_2$ upper bound | After merging, $\log_2$ upper bound |
|---:|---:|---:|
| 6 | 403.377 | 397.844 |
| 7 | 400.426 | 394.023 |
| 8 | 397.253 | 389.969 |
| 9 | 393.926 | 385.707 |
| 10 | 390.927 | 381.350 |
| 11 | 389.626 | 378.069 |
| 12 | 389.444 | 377.235 |

Displayed logarithms are rounded up. These are simultaneous upper bounds on tails, so subtracting successive entries need not bound an individual layer. The count excludes the cost of generating and merging the original rows. It gives no way to skip the initial sweep. The [tilted search](tilting-the-factor-sum.md) still has to cover all invertible remainders or supply a separate proof that some can be omitted.

## A small exact count

At $N=1{,}198{,}549{,}307$, use $m=385=5\cdot7\cdot11$. The [product-only search](../experiments/tilted_trace_band.py) recovered 30,011 and 39,937. Of its 240 public rows, 152 lost no tests, eight lost just the test at five, and 80 lost both five and eleven. [Merging the identical triples](when-different-remainders-give-the-same-search.md) reduced those last 80 rows to 20. This checks how records are counted and gives no estimate of the large-input frequencies.

## Why characters help

The [earlier finite count](finite-sieve-cost.md) fixes one coefficient modulo a short prefix of primes. The [asymptotic sign analysis](signs-of-short-weights.md) instead expands a product of root counts into character sums. Here we combine those ideas and choose the prefix according to the area available for **both** weights. The prefix is only a device in the proof. The search does not have to determine or enumerate it.

Use $P=2^{1024}$, $2^{2047}\le N<P^2$, $S=\lfloor\sqrt N\rfloor$ and $\gcd(N,12m)=1$. Take $K=\lfloor\sqrt{36000m/293}\rfloor$. For each unit remainder $j\bmod m$, choose one pair with

$$
1\le a\le K,\qquad |Pt-Sa|\le\left\lfloor\frac{12mP}{K+1}\right\rfloor,\qquad
tN\equiv aj^2\pmod m,\qquad a+tN\equiv0\pmod {12}.
$$

The row's stride is $24m^2$. The congruence on the coefficients uses 12. The additional factor two in the stride comes from oddness of the unknown prime and gives no extra restriction on these weights. Since $0<a<m$, $t=0$ would contradict the congruence modulo $m$.

Put $M=\operatorname{rad}(m)$, $d=\gcd(a,M)=\gcd(t,M)$, $r=M/d$, $u=a/d$, $v=t/d$. Then $u,v$ are units modulo $r$, and $uj^2\equiv vN\bmod r$. The failures are the selected primes dividing $d$. For each $\ell\mid r$ there are $1+\chi_\ell(Nuv)$ possible remainders, where $\chi_\ell$ is the Legendre symbol. For each such remainder the stationary expression $aj+tNj^{-1}$ is fixed modulo $\ell^2$. Indeed, changing the lift of $j$ by $\ell z$ changes this expression by a multiple of $\ell^2$ because $aj^2\equiv tN\bmod\ell$.

## How many different centers can the failed primes produce?

At $\ell\mid d$, the residue modulo $\ell^2$ depends on $uj+vNj^{-1}$ modulo $\ell$ because $d$ contains $\ell$ once. If both coefficients are units, the map takes the same value at $j$ and $vN/(uj)$. This involution has at most two fixed points. It therefore has at most $(\ell+1)/2$ orbits on the $\ell-1$ nonzero arguments. If either coefficient vanishes, use the full $\ell-1$ bound. This gives the majorant

$$
A_\ell+B_\ell\bigl([\ell\mid u]+[\ell\mid v]\bigr),\qquad
A_\ell=(\ell+1)/2,\quad B_\ell=(\ell-3)/2 .
$$

If both vanish this overcounts harmlessly. For the unmerged count take $A_\ell=\ell-1$, $B_\ell=0$. The part modulo 24 depends only on the two weights and $N$, and the public bound used to center the row also depends only on those data and the fixed parameters. Thus matching all local images bounds distinct triples $(a,t,C)$.

For the comparison $m=1705\cdot293\#/6$, use its original $K=21\cdot2^{203}$ and $H=11\cdot2^{402}$. Here $M=293\#/6$ and the repeated primes are 5, 11 and 31. Charge every one of the $m/M=1705$ additional lifts and use the unmerged local bound at each repeated prime. In particular no repeated prime enters a character twice.

## Rectangles with a prescribed residue modulo 12

Expand the factors above. Each term assigns disjoint divisors $c_1,c_2$ of $d$ with $c_1\mid u$, $c_2\mid v$. Let $c=c_1c_2$, $x=u/c_1$ and $y=v/c_2$. The multiplier for this term uses $B_\ell$ on assigned primes and $A_\ell$ elsewhere in $d$.

Partition $0<a\le K$ into $b=16$ disjoint intervals of width $K/b$. In each interval the allowed $t$ lie in an interval of length at most $K/b+24m/(K+1)$, since $S/P\le1$. Enlarge to this whole interval. For each $x\bmod12$ there is exactly one $y\bmod12$ since $d,c_1,c_2,N$ are units modulo 12. We obtain at most $12b$ rectangles of step-12 progressions. They contain at most $Z+W$ pairs in all, where

$$
Q=\left\lceil\frac K{12}\left(\frac Kb+\frac{24m}{K+1}\right)\right\rceil,\qquad
Z=\frac{Q}{d^2c},\qquad W=\frac K{dc_1}.
$$

There are at most $K/(dc_1)$ possible positive $x$ across all slices. Each carries at most the length of its $y$ interval divided by 12, plus one. This is why the endpoint term $W$ occurs only once.

Choose a prefix of the primes of $r$ and write $k$ for their product. Allow two roots for each omitted prime. For the retained primes, sum $\prod_{\ell\mid k}(1+\chi_\ell(Ncxy))$ over those rectangles. Each summand is nonnegative, so extending to nonunit, negative or zero weights is safe. Signed starts can be translated by multiples of $k$ before applying a bound on natural progressions.

In the expansion, a nonempty subset of primes has product $f>1$. Its term splits into the Jacobi sign at $Nc$ and two independent sums of the Jacobi symbol modulo $f$. Since $f$ is odd and squarefree, its character is nonprincipal. The step 12 is a unit. The [explicit Pólya–Vinogradov bound of Frolenkov and Soundararajan](https://doi.org/10.1007/s11139-012-9462-y), Corollary 1, gives the estimate used here for $1000\le f\le 2^{406}$,

$$
\left|\sum\chi_f\right|\le \sqrt f
\left(1+\frac{\log f+6}{\pi\sqrt2}\right)\le66\sqrt f .
$$

For $f<1000$ complete periods cancel, leaving magnitude at most $f\le66\sqrt f$. Thus each nonprincipal term costs at most $66^2 f$ per rectangle. No assumption of cancellation between different characters is needed. The principal term only charges the area and endpoint. Write $R_k=\prod_{\ell\mid k}(1+\ell)$ and $C_0=12b\cdot66^2$. Including the omitted roots gives the bound

$$
2^{\omega(r/k)}(Z+W+C_0R_k).
$$

## Choosing the prefix separately for each term

Let $R_0$ denote the product of $1+\ell$ over **all** primes of $M$ below 128. For $Z\ge C_0R_0$, take the longest prefix with $C_0R_k\le Z$. If it contains everything the cost is at most $2Z+W$. Otherwise let $s$ be the number of omitted primes. Including the first omitted prime would exceed the threshold. The other $s-1$ omitted primes are at least 128, giving

$$
128^{s-1}< C_0R_r/Z,\qquad 2^s\cdot 2Z < 4(C_0R_rZ^6)^{1/7}.
$$

When $Z<C_0R_0$, simply allow two roots at every prime and use $Z\le\sqrt{C_0R_0Z}$. These three cases give a single upper bound

$$
2Z + 4(C_0 R_r Z^6)^{1/7}
+ 2^{\omega(r)}\sqrt{C_0R_0Z} + 2^{\omega(r)}W .
$$

To sum it, multiply a two-term polynomial at each prime. The second choice carries one power of a formal variable if the prime is selected, or no power otherwise. Summing coefficients of degree at least $j$ bounds all records with at least $j$ failures. For readability let $p$ denote the auxiliary prime in this table and write $A=A_p$, $B=B_p$.

| Overall multiplier | $p\mid r$ | $p\mid d$, including both possible assignments |
|---|---:|---:|
| $2Q$ | $1$ | $A/p^2+2B/p^3$ |
| $4(C_0Q^6)^{1/7}$ | $(p+1)^{1/7}$ | $A/p^{12/7}+2B/p^{18/7}$ |
| $\sqrt{C_0R_0Q}$ | $2$ | $A/p+2B/p^{3/2}$ |
| $K$ | $2$ | $(A+B(1+1/p))/p$ |

Multiply by $m/M$ for the repeated-prime variant. Finally cap each tail at $\varphi(m)$ because only one pair was chosen for each original unit lane.

## What was checked

[Lean](../PrimeFactors/TiltedTraceSieveCounts.lean) checks full-period cancellation, the reduction from the repository's [explicit interval assumption](../PrimeFactors/TwoCharacterWindow.lean) to step-12 sums, the constant 66 and the complete subset expansion for a single rectangle. The analytic estimate itself remains an external theorem. The counting argument from rows to rectangles, adaptive prefix choice and the four resulting products above are paper deductions.

[The forecast](../experiments/tilted_trace_sieve_counts.py) uses integer arithmetic. It rounds local coefficients up in units of $2^{-48}$ and rounds the overall radical factors upward to integers. With $s$ primes the four coefficient recurrences take $O(s^2)$ integer additions and multiplications, plus the small-prime sieve and integer root calculations. There is no enumeration of the divisors of $M$ or of the unknown factors. At full size the forecast computes budgets without constructing the search tables. Run it from the repository root with

~~~sh
python3 -m experiments.tilted_trace_sieve_counts
~~~
