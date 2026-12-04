# Which Dedekind score gaps can reveal a factor?

For $9563=73\cdot131$, the shortest cyclic gap between a pair of mixed fractional Dedekind scores is **438**, six times the smaller prime. At that gap, 140 starting numerators give equal fractional parts and 48 also give equal whole scores. The numerators 39 and 477 are one fractional match. Taking the gcd of their difference with 9,563 gives 73. On 247 the earliest gap is 19, the *larger* prime. [Direct Euclidean-score census](../tests/test_dedekind_lag_counts.py)

Write $S(a,N)=12s(a,N)$ for the normalized Dedekind sum at a unit $a$ modulo $N=pq$. A mixed match at a cyclic lag $h$ means that the fractions at $a$ and $a+h$ agree, the arguments are distinct modulo $N$, and their product is different from 1 modulo $N$. The integer $h$ is measured modulo $N$; each starting class is counted separately. The classical fractional criterion gives

$$
h\big(a(a+h)-1\big)\equiv0\pmod N.
$$

Thus every mixed match has a gap that already shares a proper factor with $N$. If $\gcd(h,N)=1$, matching fractions can occur only at inverse arguments, which give no mixed match. [Girstmair’s criterion](https://doi.org/10.1142/S179304211350108X) · [Local formalization and score spacing](how-close-can-equal-dedekind-scores-be.md)

For distinct odd primes, suppose $p\mid h$ and $q\nmid h$. The exact count of starting numerators is

$$
(p-3)\left(1+\left(\frac{h^2+4}{q}\right)\right).
$$

The symbol is the Legendre symbol, with value zero when $q\mid h^2+4$. At $p$, the two arguments agree. Their common value must differ from 0, 1 and $-1$, giving $p-3$ choices. At $q$, the arguments must be inverses, so the first coordinate $y$ satisfies $y(y+h)=1$. Completing the square gives $(2y+h)^2=h^2+4$, with zero, one or two roots according to the Legendre symbol. The Chinese remainder theorem pairs the independent choices. Interchanging $p$ and $q$ handles a gap divisible by $q$. [Exact count and square obstruction in Lean](../PrimeFactors/DedekindLagCounts.lean)

| Product | First mixed lag | Starting classes | Matching whole scores |
|---:|---:|---:|---:|
| 35 | 5 | 4 | 0 |
| 247 | 19 | 32 | 8 |
| 143 | 26 | 20 | 4 |
| 9,563 | 438 | 140 | 48 |

The 9,563 example was chosen to delay the first match. A replay computed the Euclidean score at every one of its $(73-1)(131-1)=9{,}360$ unit arguments and grouped equal fractional parts. It checked the predicted count at every nonzero lag; separate direct sawtooth sums checked the score evaluation on smaller inputs. The formula describes which lags succeed in terms of the unknown primes. Given a proposed lag, its gcd with the product is cheaper than finding or comparing the scores. [Bounded controls](../tests/test_dedekind_lag_counts.py)
