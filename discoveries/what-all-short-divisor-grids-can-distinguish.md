# What can all short divisor grids distinguish at 2,048 bits?

At 323, two residue bins can be combined to cancel the other unknown divisor sums and recover the factors 17 and 19. Can the same trick isolate the factor sum of a 2,048-bit product if we allow every period through $2^{40}$? Lean proves a limit. With the degree cutoff fixed at $4N$, every linear combination that retains the target also retains at least **$2^{1922}$ other composite terms** under the recognition rule below. These are terms in the measurement. Each can have a nonzero coefficient without dividing $N$. [The 323 recovery](cancelling-shared-divisor-sums-between-two-bins.md) · [Full-size theorem](../PrimeFactors/PeriodicWheelObstruction.lean)

## What a grid measures

Let $\sigma(n)$ be the sum of the positive divisors of $n$. At a product $N=pq$ of distinct primes, $\sigma(N)-N-1=p+q$. That sum determines both primes. A period-$m$ grid groups the coefficients $\sigma(n)-n-1$, for $2\le n\le4N$, by their remainders modulo $m$. The search strips factors of two and three from each degree $n$. It knows the divisor sum of a remaining core of 1 or a prime, and keeps a separate unknown $\sigma(x)$ for each remaining composite. [Bin sums](../PrimeFactors/DivisorGridControls.lean) · [Factor-sum recovery](../PrimeFactors/DivisorSum.lean)

For a core $x$ coprime to six with $4N/5<x\le N$, exactly four multiples fit below or at the cutoff. At $x,2x,3x,4x$ the unknown $\sigma(x)$ has multipliers $1,3,4,7$. Its **column** records which bins receive those multipliers. Give each bin a weight, then add its weighted entries across all selected grids. Call this coefficient the **score** of $x$. The proof permits weights and periods chosen using $N$, with any number of bins at each period. [Four multipliers and the actual divisor contributions](../PrimeFactors/WheelCoreCollision.lean)

## An example where the surviving term depends on the weights

Take $N=355=5\cdot71$. Use just the bin at residue 3 modulo 11 and the bin at residue 4 modulo 13. Both contain the target. For each row below, consider its four multiples through $4N=1420$.

| Core | Coefficient in the chosen mod-11 bin | Coefficient in the chosen mod-13 bin | Score with weights $u,v$ |
| --- | ---: | ---: | ---: |
| $355$ | 1 | 1 | $u+v$ |
| $289=17^2$ | 1 | 0 | $u$ |
| $329=7\cdot47$ | 0 | 1 | $v$ |

For example, the four multiples of 289 have remainders $3,6,9,12$ modulo 13, so none enters residue 4. On the entire period-11 grid, 289 and 355 have identical columns because both are 3 modulo 11. On the two displayed bins together, the choice $(u,v)=(1,0)$ retains 289 and cancels 329. The choice $(0,1)$ reverses those outcomes. Whenever $u+v\ne0$, at least one survives. This illustrates the order of the choices in the full-size guarantees. [Column formula](../PrimeFactors/WheelCoreCollision.lean)

| Positive periods allowed, each at most $2^{40}$ | What Lean guarantees |
| --- | --- |
| Any selection of up to fifty | At least $2^{31}$ other composite cores have the target column on every selected grid, simultaneously for every choice of weights. |
| Any selection, including all periods | For each fixed choice of ring-valued weights with nonzero target score, at least $2^{1922}$ other composite cores have nonzero scores. |
| Any selection, with complex weights and target score of magnitude one | At least $2^{1840}$ other composite cores each have score magnitude at least $2^{-41}$. |

All three rows assume $N\ge2^{2047}$ and $\gcd(N,6)=1$. Every counted core is coprime to six and strictly between $4N/5$ and $N$. The first row guarantees a common set before the weights are chosen. In the last two rows the witnesses may change with the weights. No hypothesis about the Riemann zeta function enters the proofs. [Fifty-period theorem](../PrimeFactors/SimultaneousWheelCoreCollision.lean) · [All-period nonzero scores](../PrimeFactors/PeriodicWheelObstruction.lean) · [All-period score magnitudes](../PrimeFactors/QuantitativeWheelResponse.lean)

## Why the number of periods can grow

Write $B$ for the period cap. Choose a prime $B<a\le2B$ and a residue $0\le r<6$ with $ar\equiv N\pmod6$. Along $x_k=a(r+6k)$ the four-multiple formula for each period $m$ repeats after $m$ steps. Inside the top fifth, these $x_k$ are genuine composites for the full-size parameters. The Chinese remainder theorem also gives a reference index where $x_k$ agrees with $N$ modulo every selected period. This reference can lie far outside the degree cutoff. Only the periodically extended four-term formula is used there. [Progression and reference index](../PrimeFactors/PeriodicWheelObstruction.lean) · [Mathlib’s prime bound](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Bertrand.html)

Let $F(k)$ be the sum of the periodic scores. Subtracting $F(k)$ from $F(k+m)$ removes the period-$m$ summand. A block of consecutive zeros shortens by $m$ under that difference. Induction shows that a zero block of length $D=\sum_m m$ forces $F$ to vanish everywhere, including at the reference. Thus a nonzero target forces a survivor in every full block. Distinct periods give $D\le B(B+1)/2$. At $B=2^{40}$, the interval has room for $2^{1922}$ disjoint blocks at spacing $6a$. [Zero-block proof and interval arithmetic](../PrimeFactors/PeriodicWheelObstruction.lean)

## How large a surviving score must be

For complex weights, expand $F(k)=\sum_z c_z z^k$. There are at most $B^2$ distinct frequencies, and each $z$ is a root of unity of some order at most $B$. Put $E=\sum_z |c_z|^2$. Cauchy–Schwarz gives $|F(\mathrm{ref})|^2\le B^2E$. [Checked Fourier expansion](../PrimeFactors/PeriodicColumnSpectrum.lean) · [Mathlib’s finite Fourier transform](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Fourier/ZMod.html)

Over $T$ consecutive indices, the diagonal terms in $\sum_k|F(k)|^2$ contribute $TE$. For two different frequencies, the cross term sums powers of $z\overline w$. Complete periods cancel, and the unfinished period has length at most $B^2$. Summing the possible cross-term errors bounds their total magnitude by $B^4E$. For $T\ge2B^4$, the block therefore contains energy at least $TE/2$. Some index in it satisfies

$$
|F(k)|^2\;\ge\;\frac{|F(\mathrm{ref})|^2}{2B^2}.
$$

For $B=2^{40}$, each such block contains $2^{161}$ progression entries when the minimum length is used. Lean fits $2^{1840}$ disjoint blocks strictly inside the permitted interval. The result bounds individual coefficients. The actual signed sum also multiplies each coefficient by $\sigma(x)$ and adds all the terms. Further cancellations can occur. The runtime of other factoring methods, including methods that exploit the explicit divisor $a$ of these witnesses, remains open under this analysis. [Energy bound](../PrimeFactors/PeriodicSpectrumEnergy.lean) · [Full-size application](../PrimeFactors/QuantitativeWheelResponse.lean)

## What changes when the degree cutoff moves

Let the cutoff be $D\le4N$ and take $4N/5<x\le N$ with $x\equiv N\pmod m$. Their full columns agree for every integer bin weighting exactly when $\lfloor D/x\rfloor=\lfloor D/N\rfloor$. A cutoff distinguishes them exactly when some $h\in\{1,2,3,4\}$ satisfies **$hx\le D<hN$**. At the left endpoint the extra multiple of $x$ has appeared. At the right endpoint the matching multiple of $N$ also appears. For 289 and 355 on the period-11 grid, $D=709$ includes $2\cdot289$ only, while $D=710$ includes both second multiples and their columns agree again. For a progression $c+sk$ with $c<N$ and $s>0$, the nearest member strictly below $N$ is exactly $1+((N-1-c)\bmod s)$ away. These formulas give the product-dependent positions where adjusting a cutoff can separate congruent cores. [Endpoint, gap and nearest-member theorems](../PrimeFactors/VariableWheelCutoff.lean)

At the unit root, let $P(D)=\sum_{n=2}^{D}(\sigma(n)-n-1)$. Exact subtraction gives $P(N)-P(N-1)=p+q$ for $N=pq$ with distinct primes. Obtaining those two readings is the remaining cost. For $N\ge2^{2047}$ the larger prefix exceeds $2^{4091}$, already from ordered pairs with second coordinate 2. To guarantee absolute error below one half on that individual prefix, an independent relative-error bound must be tighter than $2^{-4092}$. Correlated errors in a direct difference can behave differently. [Adjacent-prefix identity and size](../PrimeFactors/VariableWheelCutoff.lean)

The repository’s folded evaluator shares work by visiting rows $2\le d\le\lfloor\sqrt N\rfloor$. A row endpoint changes between the adjacent cutoffs exactly when $d\mid N$. For $p<q$ the only changing row is $d=p$. At $N=pq\ge2^{2046}$ this evaluator still visits at least $2^{1023}-1$ rows at the upper cutoff. An independent fast way to evaluate the difference would change the cost of using the formula. [Divisibility test and row count](../PrimeFactors/VariableWheelCutoff.lean) · [Folded evaluator](../PrimeFactors/DivisorFourierBlocks.lean)
