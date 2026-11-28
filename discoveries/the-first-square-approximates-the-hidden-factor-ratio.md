# The first square approximates the hidden factor ratio

For a balanced 2,048-bit product $N=pq$, Lean proves that the first factor-producing square in ascending Lehman search uses one of the **first 492 fractions** in the continued fraction of $q/p$. Both the numerator and the denominator match the winning weights exactly. The obstacle is generating that list from $N$. Euclid’s algorithm generates it when given $q$ and $p$, the very primes we are trying to find. A related test that *can* be computed before knowing the factors saved **zero square-root calls** on 98 measured searches. [Full-width theorem](../PrimeFactors/QuotientStripBestApproximation.lean) · [Measured work](../benchmarks/quotient-strip-gap-roots.json)

## What the first square tells us

Take distinct primes $p<q\le 2p$, set $r=\lfloor\sqrt[3]{N}\rfloor$, and scan multipliers $k=1,\ldots,r$ in order. At each $k$, Lehman’s search tries integers $z$ close to $\sqrt{4kN}$. If $z^2-4kN=d^2$, the search can recover a factor by taking $\gcd(z+d,N)$. “First” here means that no smaller multiplier gave a square with a gcd strictly between 1 and $N$. Lehman’s 1974 paper already uses rational approximations to the prime ratio and derives the weighted sum and difference that explain the square. [Lehman, §§2–4, especially equation (4.6)](https://doi.org/10.1090/S0025-5718-1974-0340163-2)

At that first hit there are coprime positive weights $a,b$ with $b\le a\le2b$ such that

$$
k=ab,\qquad z=ap+bq,\qquad d=|ap-bq|.
$$

Thus $d$ measures how nearly $a/b$ matches $q/p$ after cross-multiplication. Suppose another fraction $u/v$ had a smaller positive denominator and error $|up-vq|\le d$. The narrow square window gives $d<p$, which forces $u\le a$, so $uv<ab$. The same or smaller error at this smaller multiplier fits Lehman’s window. Reducing the competing pair if necessary gives an earlier square that passes the parity test and yields a proper gcd. That contradicts the observed stopping point. At full width the stronger bound $2d<p$ also rules out a competing numerator at the same denominator. [Window, descent and strict record proofs](../PrimeFactors/QuotientStripBestApproximation.lean)

A fraction with this strict error record is an ordinary continued-fraction convergent of $q/p$. Its position is bounded because the Euclidean numerators and denominators grow at least as fast as successive Fibonacci numbers. With $F_0=0$ and $F_1=1$, the row at index $j$ has numerator at least $F_{j+2}$ and denominator at least $F_{j+1}$ up to termination. Index 492 would already give $(F_{494}F_{493})^3\ge2^{2048}$. Yet the winning multiplier satisfies $(ab)^3\le r^3\le N<2^{2048}$. Its possible indices are therefore **0 through 491**, inclusive. [From error records to convergents](../PrimeFactors/RationalRecordConvergent.lean) · [Exact row and index bound](../PrimeFactors/QuotientStripBestApproximation.lean)

There is a second guarantee for early multipliers. When $4k+2\le r$, **any** coprime allocation giving a genuine square in the window is a convergent of the hidden ratio. The window forces $2bd<p$, which is sufficient by Legendre’s criterion. The public cutoff applied to 62 of the 98 measured first hits. Checking the sharper inequality with the recovered factors covered 95 of them. All 98 were convergents by the first-hit theorem. [Early-multiplier proof](../PrimeFactors/QuotientStripEarlyConvergent.lean) · [Comparison on all products](../benchmarks/quotient-strip-convergents.json)

## What happened on known products

The search received $N$ and its public factor-width cap. After each split, the experiment used the recovered primes to compute the finite continued fraction and locate the winning pair. All **98 of 98** first hits appeared in that list. The measured indices ranged from 0 to 7. Those inputs comprised 24 prespecified products at each of 24, 30, 36 and 42 bits, plus two earlier controls at 41 and 46 bits. [Per-input positions and cohort](../benchmarks/quotient-strip-convergents.json)

A separate exhaustive check covered all **176** prime pairs with $17\le p<q\le127$ and $q\le2p$. All 176 first hits were convergents. Across all 217 primitive square rows in their windows, 202 were convergents. Two examples show why the stopping rule and the error criterion matter. [Independent enumeration](../experiments/quotient_strip_convergents.py) · [Results](../benchmarks/quotient-strip-convergents.json)

| Product | What the scan found |
|---|---|
| $493=17\cdot29$ | The first hit uses $2/1$ at $k=2$, with error $5$. A later square at $k=6$ also yields a proper factor, but its $3/2$ has error $7$. The continued fraction of $29/17$ skips $3/2$. |
| $2257=37\cdot61$ | The first hit uses $3/2$ at $k=6$. Its sum is $233$, its error is $11$, and $\gcd(233+11,2257)=61$. It is a convergent even though $2bd=44>37=p$, so the customary sufficient test $2bd<p$ misses it. |

Lean checks the square and gcd arithmetic of both examples and excludes every smaller multiplier for 2,257. [Checked examples](../PrimeFactors/QuotientStripBestApproximation.lean)

## A test available before the factors are known

For a proposed reduced pair $a/b$ with $b>1$ and $k=ab$, let $v$ be the inverse of $a$ modulo $b$, chosen between 1 and $b-1$. It is the denominator of one of the two neighboring fractions called its Farey parents. Write $T=2av-1$ and $H=2k+\min(T,2k-T)$. Comparing the winning approximation against those parents gives the necessary inequality

$$
H^2\bigl(z^2-4kN\bigr)<z^2.
$$

Everything in this test is known once the search proposes $a,b,z$. A multiplier can have several eligible allocations, so a label can be rejected only if every allocation fails. An eligible allocation with $b=1$ passes through to the ordinary square test. And whenever $9k<4(r+1)$, **every** label in Lehman’s window already satisfies the inequality for every eligible pair with $b>1$. This part of the search offers no opportunity for pruning by the parent test. [Parent inequality and automatic range](../PrimeFactors/QuotientStripParentGap.lean)

Across all 98 searches, 414 labels reached the discriminant square-root step after the residue and gcd checks. Fourteen passed through a denominator-one allocation. For another 394, the multiplier and an eligible allocation’s coefficient already guaranteed the inequality throughout the window. All six remaining labels passed the actual comparison. **The square-root count stayed at 414.** The implementation also performed 400 allocation inverses. On the 96 prespecified products alone, the square-root count stayed at 401. [Matched operation counts](../benchmarks/quotient-strip-gap-roots.json) · [Public test implementation](../experiments/quotient_strip_gap_roots.py)
