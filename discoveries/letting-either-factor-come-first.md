# Letting either factor take the first position

If a possible factor leaves remainder $j$ modulo $m$, its partner must leave remainder $Nj^{-1}\pmod m$. Keeping just the smaller of those two remainders can save about half the rows. The catch is that this remainder can belong to the **larger** factor. The [earlier tilted bound](tilting-the-factor-sum.md) assumed the smaller factor came first.

We proved a width bound that works in either order. On a sample of 166 small products, keeping one row per pair reduced the direct gcd checks from **11,952 to 6,294**. The wider range costs more shared table entries than the earlier ordered search. The experiment compares the same new width with and without row pairing. [Lean proof](../PrimeFactors/TiltedUnordered.lean) · [Experiment](../experiments/tilted_unordered.py)

## An example where the larger factor comes first

Take $N=134{,}870{,}101$, $P=16{,}384$ and $m=35$. The search uses only the product and these size settings. It visits all 24 unit remainders and retains 14 rows. The two remainders in the successful pair are 27 and 33. At 27 the weights are $a=33,t=27$, the center is $C=699{,}192$ and the stride is $L=29{,}400$.

The shared table has three positions. At its last position, the trace key for the row is $12{,}719{,}701$ and the shared key is $134{,}188{,}265$. The gcd of their difference with $N$ is $16{,}127$. Division gives $8{,}363$. The recovered factors confirm the orientation and the exact label.
$$
16{,}127\bmod35=27,\quad 8{,}363\bmod35=33,\quad
33\cdot16{,}127+27\cdot8{,}363=699{,}192+2\cdot29{,}400.
$$

Lean verifies the factors, the center, the modular powers and the split. The [standard benchmark](../benchmarks/cases.json) separately discovers the small factors in 632 Fermat midpoint checks.

## Where the width comes from

Assume $N=pq$, $0<p,q\le P$ and $2N\ge P^2$. No ordering of the factors is needed. We use $m$ coprime to 24 and check that $N$ is a unit modulo $12m$. The row equations remain
$$
m\mid tN-aj^2,\qquad 12\mid a+tN.
$$
They give one residue of $ap+tq$ modulo $L=24m^2$ for the designated factor $p\equiv j\pmod m$.

Choose $K=\lceil\sqrt{160m/3}\rceil$. Approximate the row slope after subtracting $39/40$ using the [existing continued-fraction construction](../PrimeFactors/TiltedTraceBand.lean). This gives
$$
0<a\le K,\qquad (K+1)|40t-39a|\le480m.
$$
In particular $|40t-39a|\le9K$. For the exact integer test it suffices to have $480m<(K+1)(9K+1)$.

Write $T=ap+tq$ and form the public endpoint
$$
U=\max(aN+tP^2,\ aP^2+tN).
$$
Subtracting $PT$ from these two terms gives $(P-q)(Pt-ap)$ and $(P-p)(Pa-tq)$. At least one is nonnegative, depending on whether $t\ge a$ or $t\le a$. The new bound is
$$
0\le U-PT\le\frac{151}{1000}KP^2.
$$

For the first term, the weight bound gives $40(Pt-ap)\le9KP+a(39P-40p)$. When $39P<40p$ the result follows directly from $q\ge P/2$. Otherwise use $a\le K$ and it suffices to prove
$$
200(P-q)(6P-5p)\le151P^2.
$$
For the second term we get $40(Pa-tq)\le10K(4P-3q)$, so it suffices to prove
$$
250(P-p)(4P-3q)\le151P^2.
$$
Multiply the first inequality by $q$, the second by $p$ and substitute $2pq\ge P^2$. The remaining quadratics are nonnegative.
$$
1200q^2-1549Pq+500P^2\ge0,\qquad
1000p^2-1224Pp+375P^2\ge0.
$$
Both have negative discriminant as quadratics in the factor for $P>0$. Using the exact product here avoids assuming that $p$ and $q$ stay on prescribed sides of $\sqrt N$.

The center uses the same rounding rule as before with this new $U$. Put
$$
W=\left\lfloor\frac{151KP}{1000L}\right\rfloor,\qquad
H=1+\lceil W/2\rceil.
$$
For every valid pair in the row, the proof gives a signed index $|i|<H$ with $T=C+Li$. The shared trace table folds $i$ and $-i$ into the same position.

## What changes at 2,048 bits?

For $P=2^{1024}$ and $m=307\#/6$, where $307\#$ multiplies all primes through 307, $\log_2 H\approx410.547$. This is a count of positions before sieving. A complete-period translation with period $M\le m$ uses at most $2H+2m-3$ positions. We use the larger order-test limit
$$
B=7\cdot2^{409}=2^{206}\cdot(7\cdot2^{203}).
$$
The [baby-step giant-step test](../PrimeFactors/TiltedBSGS.lean) covers this exact rectangle. A miss allows a separate check for local splits or unit differences. A common return $h\le B$ is small enough to factor by trying divisors below $2^{206}$. It has at most 411 prime factors counting repetitions. Adding the 126 factors of $24m^2$ gives at most 537 stripping steps per base.

Over the [450 fixed prime bases](../PrimeFactors/TiltedPrimes.lean), this gives fewer than $2^{216}$ rectangle positions, fewer than $2^{215}$ trial divisor positions, and at most 241,650 stripping steps. These counts exclude dictionary operations, polynomial arithmetic and the later row search. If every base gives a return and every strip finishes without a split, the [joint order argument](../PrimeFactors/TiltedNested.lean) still yields $D>2^{314}$ and $p+q\equiv N+1\pmod{D^2}$. For distinct 1,024-bit prime factors this leaves at most $2^{397}$ sums. None of these large tables was built.

## Small comparison

The experiment selects 24 evenly spaced indices into the list of 14-bit primes, then keeps all unordered pairs giving 28-bit products. It includes 13 squares. Both runs use $m=35$, fold opposite signs, check every retained row, and compare the recovered prime divisors with the inputs only after searching. Each trace difference receives its own gcd.

| Operation across 166 inputs | All unit rows | One per pair |
| --- | ---: | ---: |
| Remainders tested for invertibility | 5,644 | 5,644 |
| Inverses, including setup and base | 4,648 | 4,648 |
| Continued-fraction quotients | 5,056 | 5,056 |
| Retained rows | 3,984 | 2,098 |
| Shared table positions | 498 | 498 |
| Modular squarings for powers | 10,622 | 10,622 |
| Other modular products for powers | 79,012 | 55,192 |
| Trace difference gcds | 11,952 | 6,294 |
| Exact quadratic checks | 420 | 216 |

Reproduce the sample and large parameter calculations with `python3 -m experiments.tilted_unordered`. The measured savings concern direct checks on these inputs. The 2,048-bit result is a coverage and cost bound, with no practical factorization claim.
