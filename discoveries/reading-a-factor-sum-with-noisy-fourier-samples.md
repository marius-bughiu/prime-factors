# Reading a factor sum with noisy Fourier samples

The experiment recovered **5 × 7 from 35** and **7 × 11 from 77**, even after rounding every measurement to a multiple of 20. The factors were never supplied to the measurement code. Direct trial division found the same splits with one and two remainder tests, respectively. The Fourier construction took thousands of additions. What it establishes is how much error a factor-sum reading can tolerate. At 2,048 bits, the full-grid rule still calls for more than $2^{2046}$ distinct real readings. [Recorded readings and operation counts](../benchmarks/divisor-alias-interval.json) · [Lean proof](../PrimeFactors/DivisorAliasInterval.lean)

## Why the rounding works

Write $\sigma(n)$ for the sum of the positive divisors of $n$. If $N=pq$ for distinct primes, its divisors are $1,p,q,N$, so $c_N=\sigma(N)-N-1=p+q$. Knowing that sum gives the factors. For example, a sum of 18 at $N=77$ gives a difference of $\sqrt{18^2-4\cdot77}=4$. The factors are $(18-4)/2=7$ and $(18+4)/2=11$. [Divisor-sum identity and reconstruction](../PrimeFactors/DivisorSum.lean)

Starting with $N$, the experiment builds a polynomial. For every ordered pair of integers $a,b\ge2$ with $ab\le4N$, add $a z^{ab}$. At degree $n$ the coefficient is precisely $c_n$. Evaluate on a circle at $N$ equally spaced points, starting at 1, and average. Every power whose exponent is a multiple of $N$ contributes its full coefficient. The other powers cancel. Four coefficients survive, at $N,2N,3N,4N$. [Finite Fourier identity](../PrimeFactors/CircularCoefficientFilter.lean)

The four coefficients carry the same unknown sum. If $N$ is coprime to 6, then $\sigma(kN)=\sigma(k)\sigma(N)$ for $k=1,2,3,4$. The multipliers $1,2,3,4$ have divisor sums $1,3,4,7$, which add to 15. After accounting for the divisors 1 and $kN$ at each position, the exact average is

$$A=15(p+q)+5N+11.$$

For 35 the known offset is 186. The rounded readings gave an average of $2560/7$. Subtracting 186 and dividing by 15 gives $1258/105$, about 11.98. Even if every reading is wrong by 14 in the same direction, the reconstructed sum is wrong by at most $14/15$. **12 is the only even integer in that interval.** For 77 the corresponding interval contains only 18. [Proof for both grids](../PrimeFactors/DivisorAliasInterval.lean) · [Classical multiplicativity of the divisor sum](https://dlmf.nist.gov/27.3#E6)

## What the two runs cost

Conjugate points on the circle have the same real part. The experiment tabulated one cosine per distinct position using rational arithmetic, with bounds for the Taylor remainder and the final rounding. The table and the bounded reconstruction used the product as their only variable input. Constructing the polynomial explicitly visits its divisor pairs, including the two orders of the target pair. [Measurement code](../experiments/divisor_alias_interval.py) · [Reproducible results](../benchmarks/divisor-alias-interval.json)

| Product | Polynomial degree | Ordered terms | Real readings and cosine entries | Rational Horner steps | Weighted additions | Certified maximum reading error |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 35 | 140 | 440 | 18 | 216 | 7,920 | ≤ 8.658 |
| 77 | 308 | 1,204 | 39 | 468 | 46,956 | ≤ 9.727 |

Each reconstruction also took one integer square root of the discriminant. The trial-division comparison used the same promise that $N$ is coprime to 6, one square root to bound the scan and one quotient division after the successful remainder test. These are operation counts for the two small inputs. [Replay fixture](../benchmarks/divisor-alias-interval.json)

Increasing the degree cutoff to $mN$ makes $m$ multiples survive. When every multiplier through $m$ is coprime to $N$, the gain is $W_m=\sum_{k=1}^m\sigma(k)$. The factor-sum error falls to the reading error divided by $W_m$. The full grid still uses $\lfloor N/2\rfloor+1$ real readings. The direct construction at degree cutoff $D=mN$ uses $\sum_{a=2}^{\lfloor D/2\rfloor}(\lfloor D/a\rfloor-1)$ ordered terms per reading. [Gain, uncertainty and term-count proofs](../PrimeFactors/DivisorAliasInterval.lean)

## When fewer readings suffice

On the **35** polynomial, a 24-point grid can select the positions with remainder 11. Through degree 140 these are 11, 35, 59, 83, 107 and 131. Every position except 35 is prime and has coefficient zero. Thirteen distinct readings therefore suffice. Each reading takes the real part **after** a known phase rotation. With this grid, per-reading error below one guarantees the right even sum. [Short-grid proofs](../PrimeFactors/DivisorAliasInterval.lean)

On the **77** polynomial, a 60-point grid selects remainder 17. The only other positions are the primes 17, 137, 197 and 257. This gives 31 phase-rotated readings with the same error guarantee. Here the opposite remainder, 43, also contains only primes. Combining the two remainders allows **31 ordinary real readings**, with public cosine weights. Their reconstructed error is at most twice the per-reading error, so error below one half suffices. The short-grid replay below uses the phase-rotated readings for both inputs. [Projection and ordinary-real theorems](../PrimeFactors/DivisorAliasInterval.lean)

Rounding the phase-rotated readings to the nearest integer gave a mean of $143/12$ for 35 and exactly 18 for 77. The respective errors were bounded by 0.428 and 0.501 per reading. A shared error budget of $3/4$ picked out 12 and 18. The runs used 5,720 and 37,324 weighted additions. Certifying the other positions as prime added five square roots and 35 remainder tests for 35, or four square roots and 41 remainder tests for 77.

Rounding the same readings to multiples of 20 gave means of 15 and $53/3$. At the original error budget of 14 the first interval allowed every even sum from 2 through 28, and the second every even sum from 4 through 30. The measurement alone could no longer pick a unique sum. [Measurement replay](../experiments/divisor_alias_interval.py) · [Recorded controls](../benchmarks/divisor-alias-interval.json)

The zeros at prime positions matter. For $m\ge2$, if all we know about other positions is that their coefficients are nonnegative integers, every ordinary grid of size $M<N$ admits two polynomials with identical complex readings and different target coefficients. Moving weight between exponents with the same remainder modulo $M$ is invisible on that grid. Lean constructs such changes while preserving every prescribed relation at the multiples of $N$. The actual divisor coefficients give extra information, as the two short grids illustrate. [Indistinguishable-polynomial construction](../PrimeFactors/DivisorAliasInterval.lean)

## Two other measurements of the sum

One fully specified reading is the average of $\gcd(j,N)^2$ over $0\le j<N$. For distinct primes $8\le p<q\le2p$, subtracting $N$ and adding $5/4$ brings its exact value within $1/2$ of $p+q$. The even numbers $p-1$ and $q-1$ give the public congruence $p+q\equiv N+1\pmod4$. Consequently an additional measurement error of up to $3/2$ still leaves just one possible sum in that class. Computing the full table visits $N$ indices, and any nonzero index with a nontrivial gcd already supplies a factor. [Complete-period proof and the 143 control](../PrimeFactors/DivisorAliasGcdMean.lean)

Another reading is the individual logarithmic coefficient $2\log p\log q$. For balanced odd primes with $N<2^{2048}$, Lean proves that absolute error at most $2^{-1024}$ suffices to identify the unique possible even sum. A reading that mixes the desired sum with other signed contributions needs a bound on their **total** remainder as well as on the measurement error. Obtaining either certificate cheaply for a specified large product remains open. [Precision certificates](../PrimeFactors/MellinObservableCertificate.lean) · [Origin of the logarithmic coefficient](selberg-coefficients-at-multiples.md)

The pinned Riemann-hypothesis work inspired the question of what analytic readings could reveal about one product. Its statements concern zeros of zeta and Dirichlet functions. The finite Fourier identities, gcd count, and conditional-on-a-reading precision bounds here use elementary arithmetic and analysis. They require no zero-location assumption. [Pinned statements](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab/src/Statements.lean) · [Research context](../docs/research.md)
