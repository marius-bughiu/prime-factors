# Which weight allocations can reach a factor?

On 96 products of 24 to 42 bits, a public bound on the larger prime helped cut the number of square-root tests through the first factor from **2,860 to 869**. Every run found the same first factor at the same candidate. The saving comes from ruling out weighted sums that the unknown primes are too large or too small to produce. The search still pays to generate the candidates and to decide which ones to keep. [Measured square and factor sequences](../benchmarks/quotient-strip-closest.json) · [Search being filtered](when-a-square-outside-the-factor-block-splits-the-product.md)

## How a prime-size bound excludes a sum

Let $N=pq$ with distinct primes $p<q$. The search picks a positive multiplier $k$ and a candidate sum $z$ with $0<z<N$. If $z^2-4kN=d^2$, then $(z-d)/2$ and $(z+d)/2$ are positive integers with product $kN$. Each is smaller than $N$, so they must contain opposite prime factors. In some order they are $ap$ and $bq$ with $ab=k$. The weights $a,b$ that yield a square can differ from the weights that generated the candidate. [Factor allocation proof](../PrimeFactors/QuotientStripAllocationRange.lean)

First remove any common scale. Write $k=s^2r$ with $r$ squarefree, and compute $c=\gcd(z,sr)$. If $c$ does not divide $s$, the candidate fails. Otherwise the square test reduces exactly to multiplier $k'=k/c^2$ and sum $z'=z/c$. Every actual reduced allocation has coprime weights. On a true trace below $N$, $\gcd(z^2,kN)=\gcd(z^2,k)$ even if the multiplier shares a factor with $N$. The table stores $s$ and $sr=k/s$ once per multiplier. Lean also proves that $sr$ is the least positive period of this exact scale-and-rejection rule as $z$ varies. [Scale calculation](../PrimeFactors/QuotientStripWeightContent.lean) · [Equality of the two gcds](../PrimeFactors/QuotientStripAllocationContent.lean) · [Least-period proof](../PrimeFactors/QuotientStripContentPeriod.lean)

Suppose both primes are at least $L$. Among the coprime factorizations $k'=AB$ with $A\ge B$, choose the one with the largest $B$. Every other allocation has a larger weight at least $A$. If $AL^2\ge BN$, every true reduced sum satisfies

$$
z' \ge \left\lceil\frac{AL^2+BN}{L}\right\rceil.
$$

This cutoff is sharp when real factors with product $N$ are allowed. The pair $L,N/L$ attains the unrounded bound when $L\le\sqrt N$. If $AL^2\le BN$, the closest allocation instead attains the ordinary minimum $2\sqrt{k'N}$. Thus on that side of the threshold, integrality or additional factor information is needed to raise the minimum. The implementation caches one cutoff per reduced multiplier and input. [Sharp minimum and certified choice of weights](../PrimeFactors/QuotientStripClosestAllocation.lean)

## Two examples you can check by hand

For $N=11,673,331$, the public promise $q\le4,095$ puts the smaller prime between $2,851$ and $3,416$. The block $[2,926,2,955]$ produces $z=23,672$ with weights 4 and 3. Here $k=12$, $c=2$, $k'=3$ and $z'=11,836$. The closest coprime pair is $(3,1)$, giving the cutoff $\lceil(3\cdot2,851^2+11,673,331)/2,851\rceil=12,648$. The candidate falls below it. The factor values enter only when verifying the control afterwards. [Checked raw and reduced example](../PrimeFactors/QuotientStripClosestAllocation.lean) · [Recorded block and public bounds](../benchmarks/quotient-strip-allocation.json)

A second test can use **both** ends of the prime interval $[L,U]$. For a group of sums from $l$ to $h$ at one reduced multiplier, choose $C$ with $C^2\ge h^2-4k'N$. A true allocation must satisfy $l-C\le 2aU$ and $2aL\le h+C$, since $2ap-z'=\pm d$. In the same example the reduced discriminant is $10,924$, so $C=128$ suffices. The only possible integer $a$ is 2, which cannot divide 3. This second certificate uses two endpoint divisions and one divisor test. If the interval for $a$ is wide, trying all its integers can cost more than testing the discriminant directly. [Interval exclusion](../PrimeFactors/QuotientStripAllocationRange.lean) · [Costed bounded searches](../benchmarks/quotient-strip-allocation.json)

The independent arithmetic example $N=1,537=29\cdot53$, $k=58$, $z=1,363$ illustrates another outcome. Here $\gcd(z^2,kN)=841=29^2$ fails to divide $k$, and $\gcd(z,N)=29$ gives a factor immediately. For $0<z<N$, a failed full-gcd divisibility test always supplies a proper divisor this way. This particular candidate was supplied separately from the scheduled search and contributes no measured factor hit. [Checked example and general gcd implication](../PrimeFactors/QuotientStripAllocationContent.lean)

## Work on the 96 products

The cohort has 24 independently drawn prime pairs at each product width of 24, 30, 36 and 42 bits. The table counts discriminant square-root calls, including repeated candidates at different blocks. All policies use the same ascending blocks, the sum-pair test modulo 24 and square tests modulo 5, 7, 11 and 13. The balanced lower bound is $L=\lceil\sqrt{N/2}\rceil$. A supplied upper bound $Q$ for the larger prime raises it to $\max(L,\lceil N/Q\rceil)$. Here $Q=2^b-1$ for the published prime bit width $b$. All four runs start at the original block. [Cohort selection](../experiments/quotient_strip_width_holdout.py) · [Per-width counts](../benchmarks/quotient-strip-closest.json)

| Tests applied | Through the first factor | Complete scan |
|---|---:|---:|
| Residue tests | 2,860 | 4,796 |
| Residues and common-scale test | 1,954 | 3,292 |
| Also use the closest pair with the balanced lower bound | 1,594 | 2,655 |
| Use the closest pair with the supplied prime-width bound | **869** | **1,798** |

Building the shared table through multiplier 32,768 took 140,035 small gcd tests and 65,716 integer quotients. Multipliers beyond that limit go directly to the original square test. Across the 96 width-bound searches through the first factor, the online work included 2,858 scale gcds and 1,738 cutoff calculations, 964 of which needed a division. Generating the blocks and applying the residue tests costs extra in every row. The replay checks every square and factor in scan order against the unfiltered search. Run `python3 -m experiments.quotient_strip_closest` to reproduce it. These measurements establish a reduction in square-root calls. Whether the extra work pays for itself on larger inputs remains open. [Implementation](../experiments/quotient_strip_closest.py) · [Setup and online counters](../benchmarks/quotient-strip-closest.json)

## What survives at 2,048 bits?

For $2^{2047}+2^{1702}\le N<2^{2048}$ with $q\le2^{1024}$, the public width bound rules out every candidate sum in the first $2^{333}$ blocks of the original schedule. Those blocks all use multiplier 2. For each fixed modulus $1\le M\le120,120$, this clears at least $2^{308}$ distinct positive nonsquare discriminants that passed the initial congruence. A search restarted at the known-width lower endpoint already skips that prefix. [Prefix proofs](../PrimeFactors/QuotientStripAllocationTail.lean) · [Original congruence count](how-many-false-squares-survive-small-prime-tests.md)

Later in the complete original sweep, multiplier 1 gives a different outcome. For a 2,048-bit semiprime with both prime factors above 239, the ordinary balanced interval admits **more than $2^{267}$ distinct positive nonsquares** even after all local square and factor-sum checks at every power of primes through 239. A separately certified, specially constructed full-size product retains this many with the stronger 1,024-bit partner cap and full-product gcd test as well. This counts candidates in the complete sweep. It leaves the position of the first factor-producing square open. [Tail theorems and checked full-size instance](../PrimeFactors/QuotientStripAllocationTail.lean) · [Construction of the full-size control](../PrimeFactors/FullWidthQuarticLaterMidpoint.lean)
