# How short can the Fourier grid be?

Six rounded measurements of a polynomial built from 35 recover the sum 12 and the factors 5 and 7. Thirteen recover 7 and 11 from 77. The reduction comes from recognizing which *other* coefficients enter the same average and subtracting their contributions. This shortened the minimum grid for **194 of 211** small products. Finding the grid and certifying the subtraction already took more work than direct trial division on the largest group tested. [Experiment and operation counts](../benchmarks/divisor-grid-census.json)

## What a grid measures

For each integer pair $a,b\ge2$ with $ab\le4N$, put the term $a z^{ab}$ in a polynomial $H$. At degree $v$, the coefficient $c_v$ is the sum of its divisors strictly between 1 and $v$. In particular, $c_v=0$ for prime $v$, and $c_N=p+q$ for a product of distinct primes $N=pq$. Both divisors appear because the polynomial includes the two orders of each pair. [Divisor polynomial](../PrimeFactors/DivisorFourierSupport.lean)

Choose a positive grid size $M$ and the shift $s=(-N)\bmod M$. Evaluate $z^sH(z)$ at the $M$ equally spaced roots of unity and average. Exactly the degrees $v\equiv N\pmod M$ survive. Conjugate points have the same real part, so $\lfloor M/2\rfloor+1$ real readings suffice. If every reading has error at most $\varepsilon$, subtracting an **exact** total for the other degrees leaves an estimate of $p+q$ with error at most $\varepsilon$. [Filtering and error proof](../PrimeFactors/DivisorGridControls.lean)

We tested two rules for every other degree $v$ between 2 and $4N$ in the chosen residue class. The **prime-only rule** requires $v$ to be prime. The **corrected rule** strips all powers of 2 and 3 from $v$ and requires the remainder to be 1 or a prime. In the latter case the known prime powers give $c_v=\sigma(v)-v-1$ exactly. The target degree $N$ is skipped throughout this test. A *minimum* below means the smallest positive $M$ passing the specified rule for this polynomial. [Lean definitions and six minimum-period proofs](../PrimeFactors/DivisorGridControls.lean) · [Classical divisor-sum formula, DLMF §27.3](https://dlmf.nist.gov/27.3#E6)

## Three grids that recovered the factors

These are the first three products in increasing order with distinct primes $3<p<q\le2p$. The period search received only $N$. The replay rounded every shifted real reading to the nearest integer and bounded its error using rational arithmetic. All three corrected estimates have a certified radius of $3/4$, small enough to identify the unique even sum. [Reading construction](../experiments/divisor_grid_census.py) · [Rational cosine and rounding bounds](../experiments/divisor_alias_interval.py)

| $N$ | Prime-only minimum $M$ (readings) | Corrected minimum $M$ (readings) | Exact subtraction | Estimate after subtraction | Maximum reading error | Verified factors |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 35 | 24 (13) | 11 (6) | 530 | 12 | ≤ 0.443 | 5 × 7 |
| 77 | 60 (31) | 25 (13) | 1,110 | $448/25$ | ≤ 0.482 | 7 × 11 |
| 91 | 60 (31) | 40 (21) | 208 | 20 | ≤ 0.516 | 7 × 13 |

For 77 the corrected estimate is 17.92, so the only possible even sum is 18. Its discriminant is $18^2-4\cdot77=16$, giving factors $(18\pm4)/2$. The replay also evaluated the prime-only grids and the original $M=N$ grids on all three products. The original grids need 18, 39 and 46 real readings, respectively, and can tolerate rounding to multiples of 20 because their exact average contains $15(p+q)$. [Original four-coefficient identity](reading-a-factor-sum-with-noisy-fourier-samples.md) · [Nine measured runs](../benchmarks/divisor-grid-census.json)

## What it cost to find a shorter grid

The census includes **every** pair of distinct $b$-bit primes whose product has $2b$ bits, for $b=4$ through 8. It searched for each period from the product, using shared tables of accepted degrees. A separate verifier tested every smaller positive period and independently summed the actual divisors of every off-target degree at each minimum. The census determined grid sizes. The three worked products above are where the replay also computed the readings. [Search and independent checks](../experiments/divisor_grid_census.py)

| Bits per prime | Products | Shorter with corrections | Prime-only minimum below $N$ | Corrected minimum below $N$ |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 1 | 1 | 1 | 1 |
| 5 | 6 | 6 | 4 | 6 |
| 6 | 14 | 13 | 10 | 14 |
| 7 | 42 | 38 | 37 | 42 |
| 8 | 148 | 136 | 143 | 148 |
| **Total** | **211** | **194** | **195** | **211** |

For the 148 eight-bit pairs, the corrected grids would take 1,874,387 real readings altogether, down from 2,398,921 under the prime-only rule. The search can skip provably impossible periods. For example, if a prime $\ell\le N$ does not divide $M$ and $\ell M\le3N$, one of $N+M,\ldots,N+\ell M$ is a composite multiple of $\ell$ inside the polynomial. The prime-only rule therefore requires $\ell\mid M$. The corrected rule has a corresponding test using $\ell^2$ for primes $\ell>3$. [Period search](../experiments/divisor_grid_census.py)

| Work on all 148 eight-bit pairs | Prime-only | Corrected |
| --- | ---: | ---: |
| Candidate periods visited | 216,825 | 3,079,256 |
| Off-target table lookups during search | 315,904 | 4,872,194 |
| Off-targets certified at the winning periods | 643 | 800 |
| Trial remainders for final primality checks | 178,862 | 163,425 |

Building the two shared 260,101-entry tables took 523,886 sieve marks, 390,148 small remainder tests and 173,400 divisions. At the winning periods the corrected search also used 2,603 divisions with remainder to strip powers of 2 and 3. Direct trial division under the same public width promise found **all 148 splits with 1,442 remainder tests**, 296 square roots and 296 divisions to set bounds, and 148 final quotients. These counts exclude the independent replay verifier. [Setup, search and certificate counters](../benchmarks/divisor-grid-census.json)

## Computing the mean directly

Two exact shortcuts reduce the arithmetic once a period is given. First pair $(a,b)$ with $(b,a)$, giving weight $a+b$ for $a<b$. For a fixed $a$, the exponent $ab+s$ repeats modulo $M$ after $M/\gcd(a,M)$ steps in $b$. Each repeated group has an arithmetic-progression sum. Collecting these weights before evaluating cosines reproduced every individual reading of the direct implementation. [Folded rows and their period](../PrimeFactors/DivisorFourierBlocks.lean)

| Corrected grid | Unfolded weighted additions | Progression groups built | Integer additions to group weights across frequencies | Cosine multiplications |
| --- | ---: | ---: | ---: | ---: |
| 35, $M=11$ | 2,640 | 86 | 36 | 31 |
| 77, $M=25$ | 15,652 | 242 | 169 | 137 |
| 91, $M=40$ | 31,164 | 256 | 441 | 246 |

Second, if only the exact average is wanted, a row contributes only when $ab+s\equiv0\pmod M$. Solving this one congruence leaves at most one progression in each row. On the three corrected grids this took 10, 16 and 18 row gcds, respectively, then 9, 13 and 7 modular inverses. Only 8, 9 and 3 off-diagonal progression sums were nonempty. This calculation supplies the exact average without any cosine table. It still visits every row through $\lfloor\sqrt{4N}\rfloor$. Their upper endpoints $\lfloor4N/a\rfloor$ decrease strictly. On the original grid $M=N$, the row gcd at $a=p$ itself reveals the smaller factor. [Exact mean and one-progression proof](../PrimeFactors/DivisorGridControls.lean) · [Row bounds and revealing gcd](../PrimeFactors/DivisorFourierBlocks.lean)

## What a 2,048-bit product forces into the grid

For $N=pq$ with two 1,024-bit primes and $2^{2047}\le N<2^{2048}$, a prime-only grid must satisfy $4N<1481(M+1)$. Its period therefore exceeds **$2^{2038}$**, requiring more than $2^{2037}$ real positions in the usual half-grid. The reason is that any small prime missing from $M$ forces a composite into the target residue if the degree interval is long enough. The product of all primes through 1,481 already exceeds $2^{2048}$. At $M\le2^{1024}$ the proof finds at least $2^{1014}$ distinct off-target composites. [Prime-only period and count](../PrimeFactors/DivisorPrimeGridLimit.lean) · [Checked primorial bound](../PrimeFactors/Primorial1481.lean)

Allowing powers of 2 and 3 still leaves a concrete obstruction. Whenever $1481^2 M\le4N$, **one off-target degree** is divisible by two distinct primes between 5 and 1,481. Even a rule allowing arbitrary powers of one additional prime cannot certify every degree there. At $M\le2^{1024}$, one degree in the target residue is divisible by **97 distinct primes** in that range. The proof selects primes coprime to $M$ and uses the Chinese remainder theorem to place their product as a divisor of the same degree. [Two-prime and 97-prime witnesses](../PrimeFactors/PrimeBinRichComposite.lean)

A partial correction can also remove **every** term whose smaller coordinate is at most a public limit $L$. Each row requires at most one arithmetic progression. If $L<p<q$, the full target sum remains. At 35 with period 22, two rows subtract 66 from a mean of 78, leaving 12. At full width, an ideal support filter keeping just actual nearby balanced semiprimes still leaves many competing coefficients for most inputs. [Partial correction and width-matched controls](../PrimeFactors/DivisorGridCutoff.lean) · [Neighboring balanced semiprimes](which-prime-products-share-a-fourier-bin.md)

These bounds concern the factorization pattern of each off-target degree. An identity for their **combined** contribution could bypass individual certificates. Finding such an identity that costs less than searching for a factor is the remaining mathematical question.
