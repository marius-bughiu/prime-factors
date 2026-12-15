# Skipping the full weighted table scan

The [weighted sum search](tilting-the-factor-sum.md) puts the answer somewhere in two lists. At 2,048 bits the lists have fewer than $2^{407}$ entries combined, yet checking every pair would take more than $2^{811}$ comparisons.

We can replace that double loop with a polynomial evaluated at many points together. The obstacle is that powers can repeat, causing one entry to stand for many different guesses. We now have a separate way to use those repeats. **For every target product with two distinct primes, fewer than one in $2^{106}$ uniformly drawn starting values can require another draw.** The count includes zero.

A single successful attempt can still require both enormous lists, large powers and polynomial arithmetic. This result gives no practical way to split a general 2,048-bit number on a PC. It uses no Riemann hypothesis or assumptions about typical primes.

## What the starting value changes

Take $N=pq$ with $p<q<2^{1024}$, $N\ge2^{2047}$. Squares are handled separately by an integer square root. Use the same public parameters as before
$$
m=1705\cdot293\#/6,\qquad L=24m^2,\qquad H=11\cdot2^{402}.
$$
Here $293\#$ is the product of primes through 293. Taking a gcd with $12m$ first either splits the input or permits the construction. All primes in $12m$ are small and known.

Draw $u$ uniformly from $0,\ldots,N-1$. Retry on zero. Every other nonunit yields a proper gcd. Otherwise put $v=u^L\bmod N$. Walk through $v^h$ by multiplication for $1\le h\le2H$, taking $\gcd(v^h-1,N)$ at each step. A proper gcd finishes the search. A gcd equal to $N$ gives a common return at $h$. If all gcds are one, the polynomial method is safe.

## When powers repeat early

At a common return put $w=u^h$ and start with $d=L$. We know $w^d=1$ modulo $N$. Process the 130 prime factors of $L$, including repetitions. For each prime $r$, test $\gcd(w^{d/r}-1,N)$. A proper gcd splits the product. A full gcd lets us replace $d$ by $d/r$. A gcd of one means both local orders need the full remaining power of $r$, so the remaining copies of that prime can be skipped.

The [one-pass proof](../PrimeFactors/TiltedStripping.lean) keeps track of the excess factors still available to remove. If no gcd splits the product, the final $d$ is the exact order of $w$ at both primes. Thus $d\mid p-1$ and $d\mid q-1$, giving
$$
p+q\equiv N+1\pmod{d^2}.
$$
If $d\ge2^{310}$, at most $2^{405}$ possible sums below $2^{1025}$ remain. Test each $T$ for a square $T^2-4N$ and check the resulting divisors. Only the small-order case $d<2^{310}$ can force another draw.

For a small illustration, $N=141877$ and $u=110$ give $d=84$. The sum $758$ is in the required class modulo $84^2$ and yields $337\times421$. Conversely, the deliberately poor base 1 forces a retry on every nonsquare in the small sample.

## Counting all possible retries

Every unit for which the preceding procedure requests another draw satisfies
$$
u^{hd}=1\pmod N,\quad 1\le h\le2H,\quad d\mid L,\quad d<2^{310}.
$$
The proof counts a superset of the retries. For fixed $h,d$, the polynomial $X^{hd}-1$ has at most $hd$ roots in each prime field. The Chinese remainder theorem therefore gives at most $(hd)^2$ possible starting values modulo the whole product. Even counting overlaps, the number of draws charged, including zero, is at most
$$
1+(2H)\,\tau(L)\,(2H\cdot2^{310})^2.
$$
The [concrete stride proof](../PrimeFactors/TiltedTrial.lean) computes $\tau(L)=4\cdot2\cdot5^3\cdot3^{57}\le2^{101}$. The [finite counting proof](../PrimeFactors/TiltedExceptions.lean) verifies that the displayed bound times $2^{106}$ is strictly below $2^{2047}$. This is a guarantee for a uniform draw on a fixed product. It makes no prediction about a particular fixed base, resource limits or numerical performance.

## When powers do not repeat early

For a unit $y$ use the key $y+y^{-1}$. The $H$ shared keys are $b_i=v^i+v^{-i}$ for $0\le i<H$. A match between two indices modulo one prime implies $v^{j-i}=1$ or $v^{j+i}=1$ there for $i<j$. Both contradict the initial checks. The stored keys are therefore distinct even after reduction modulo either prime.

Each of the $\varphi(m)$ possible remainders for $p$ gives a row with weights $a,t$ and center $C$. Its key is the trace of $u^{a+tN-C}$. One row is guaranteed to match the true index modulo $p$ by the [coverage and recovery proof](../PrimeFactors/TiltedTraceBand.lean).

1. Look up whole-product equalities first. For **each** matching row try both $T=C\pm Li$ and the exact quadratic checks. Local uniqueness means a whole-product equality on the true row must select its correct radius.
2. Collect the distinct remaining row keys in $A$. Build $F(X)=\prod_{y\in A}(X-y)$ modulo $N$ using a balanced product tree. Evaluate it at all $b_i$ by remainders down a second tree of monic polynomials. Division by a monic polynomial works over this composite modulus.
3. If a checked gcd $\gcd(F(b_i),N)$ is proper, return it. For a full gcd, scan the differences $b_i-y$ once. None is zero modulo $N$, since we removed whole-product matches. At least one is a nonunit and must give a proper divisor.

[The polynomial lemmas](../PrimeFactors/TiltedBatch.lean) prove the uniqueness, detection and single-refinement steps. The [combined proof](../PrimeFactors/TiltedTrial.lean) applies them to the genuine signed index and checks the alternative outcomes of the power tests. The proof concerns the algebraic search guarantees. The Python implementation of polynomial multiplication and the elapsed time are outside the Lean theorem.

## What we pay for one attempt

The original row setup still includes the sweep through $m-1$ possible remainders, inversions and continued fractions. Put $R=\varphi(m)$. After up to $2H$ power checks, the early-return branch uses at most 130 more power tests and at most $2^{405}$ sum tests, or requests a retry. The other branch uses $H$ shared keys, $R$ row keys, up to two signed quadratic tests per row, a polynomial of degree at most $R$, $H$ evaluation points and at most one refinement over $R$ differences.

The usual product and remainder trees use $O(M(R+H)\log(R+H))$ ring operations with fast monic division and a regular polynomial multiplication cost $M$. A full tree can store $O((R+H)\log(R+H))$ coefficients. Neither estimate counts one big multiplication as one ordinary machine operation. The list-size theorem concerns the two input lists only. The method follows the polynomial matching strategy in [Harvey](https://arxiv.org/abs/2010.05450) and the project's [wide-modulus implementation](wide-modulus-sieve.md). The order argument extends the [earlier use of repeated matches](finishing-a-factor-sum-search-with-one-witness.md).

## Small checks including setup

Run `python3 -m experiments.tilted_trace_batch`. The [driver](../experiments/tilted_trace_batch.py) uses the same 168 products of two 17-bit primes as the preceding study, $m=7$, $P=2^{17}$ and a threshold $\lceil\sqrt{2P/H}\rceil$ suited to this small interval. It checks every polynomial value independently by direct multiplication. These extra verification passes are excluded from search costs.

Bases 2, 3, 5 and 11 each recovered all 168 products. Thirteen squares finished before setup. Among the 155 nonsquares, base 2 gave 58 exact matches and 97 polynomial splits. Base 5 exposed 11 divisors during the power checks. The sample is too small to measure the large-input probability.

| Base 2, all 155 nonsquares | Direct weighted search | Polynomial search |
| --- | ---: | ---: |
| Scalar modular multiplications | 78,551 | 64,063 |
| Packed integer multiplications for polynomial arithmetic | 0 | 17,239 |
| All gcds, including setup | 5,300 | 14,105 |
| Of which, gcds testing the local orders | 0 | 11,466 |
| Exact discriminant roots | 97 | 97 |

The polynomial method additionally reduced 70,141 coefficients from packed products. It used 485 packed multiplications for the row polynomial, 3,680 for the point trees and 13,074 during evaluation. These measurements do not establish an overall speedup on small inputs.

Separate controls exercise a false whole-product equality, a full gcd requiring three refinement gcds, an early repeat with different local orders, a shared sum, and a budget cutoff. For $9,755,060,179$, 104 probes left the product unresolved. Probe 105 found $84,913\times114,883$. A probe is one power-test, stripping, evaluation or refinement gcd, or one signed quadratic check. Setup and tree arithmetic are reported separately. The independent Fermat benchmark takes 1,131 steps to certify that pair.
