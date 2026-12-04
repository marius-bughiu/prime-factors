# What the factor gap adds to the binary split search

For $544{,}189=557\cdot977$, the factor sum needs five binary splits to appear, while the factor gap needs zero. That advantage in representation did not translate into a faster search. Testing the zero-split gap candidates in order found the answer on square test 58. Fermat's method with the same parity information needed 15. [Reproducible comparison](../experiments/binary_split_gap.py)

## How the gap gives the factors

Reserve $-1$ and start with the ordinary binary powers of $N+1$. A split replaces one power of two by two halves. Given $N=pq$ with distinct odd primes $p<q$, the true residual is $r=q-p+2$ and the remaining group is $t=(p-1)(q+1)$. Their sum is $N+1$. The discriminant equals $(r-2)^2+4N=(p+q)^2$. Recovering its square root gives both factors. As in the positive-unit construction, the minimum number of splits to make the specified groups is the number of carries when their binary expansions are added, or $v_2\binom{N+1}{r}$. [Gap theorem](../PrimeFactors/BinarySplitGap.lean) · [Minimum split count](how-many-binary-splits-expose-the-true-factor-sum.md)

Lean proves the converse as well. If a nonnegative residual and a positive remaining group give an exact square, the residual must be $q-p+2$, with one exception. For twin primes $q=p+2$, zero is a second valid residual. It costs zero splits at every twin pair. The population bounds below include this exception.

## How often a second choice helps

We took every pair of distinct ten-bit primes whose product has 20 bits. Among these 1,718 pairs, at zero splits the sum alone exposed 55 pairs, the gap alone exposed 391, both exposed 41 and neither exposed 1,231. This includes two pairs that qualified only through the extra twin orientation on the gap side. The census uses the known primes to measure representation costs. The two searches below count the work of finding a qualifying residual from the product. [Small census and search](../experiments/binary_split_gap.py)

| Product | Sum cost | Gap cost | Gap candidates at zero splits | Zero-split gap search | Parity-aware Fermat |
| --- | ---: | ---: | ---: | --- | ---: |
| 544,189 = 557 × 977 | 5 | 0 | 64 of 131 | Hit on test 58 | 15 tests |
| 573,193 = 617 × 929 | 0 | 5 | 6 of 134 | All six missed | 8 tests |

For these examples the gap search prices each residual in the public interval before the square tests. The interval uses $q-p<\sqrt{N/2}$ and $r\equiv N+1\bmod4$, which follow from $p<q<2p$ and odd parity. Consecutive-midpoint Fermat used 30 and 16 square tests, respectively.

For distinct uniformly sampled 1,024-bit prime pairs conditioned on a 2,048-bit product, Lean bounds the chance that **either construction** can express some successful square with the given split budget. It includes all possible ways to split and partition the powers, and every valid orientation.

| Split budget for either construction | Upper bound on success probability |
| ---: | ---: |
| 0 | $2^{-184}$ |
| 16 | $2^{-148}$ |
| 64 | $2^{-96}$ |
| 128 | $2^{-53}$ |
| 256 | $1/16$ |

The proof counts possible carry patterns in the low 1,024 columns. For the gap, the corresponding signed factor pair is $(q,-p)$, so large common powers of two in $p+q$ require a separate bound. Combining the gap, sum and twin cases gives the strict inequalities in the table. [Full-width population theorem](../PrimeFactors/BinarySplitGap.lean)
