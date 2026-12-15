# When a square root of five shrinks the sum search

For **2,503,851,481**, the next square above four times the product gives a clue immediately.

$$
100077^2-4\cdot 2503851481=5.
$$

This tells us that 100,077 is a square root of five modulo the product. We can now skip most of the otherwise possible sums of the two primes modulo 625. On this deliberately selected example the search takes **20 square tests instead of 141** to reach the factors 38,239 and 65,479. Both searches use the same moduli and width limits.

## How a root selects a whole set of sums

Write $N=pq$ for odd primes other than five. Suppose the product supplies a witness $t^2\equiv5\pmod N$. At either prime factor five is a nonzero square, so quadratic reciprocity forces **each prime to be 1 or 4 modulo five**. The project already [proved this divisor-sign implication](../PrimeFactors/SquareClassProjection.lean). The new [selection theorem](../PrimeFactors/PositiveFive.lean) connects it to the [exact counts for sum guesses](../PrimeFactors/HalfMassFive.lean) at every higher power.

There are two cases.

* If $N\equiv1\pmod5$, the factors have the same remainder modulo five. We retain only possible sums $S$ with $S^2-4N\equiv0\pmod5$.
* If $N\equiv4\pmod5$, the remainders are opposite. We retain precisely the multiples of five. Every lift of this sum digit is possible locally, so increasing the exponent alone gives no further restriction.

For a fixed product in either case, let $C_k$ count the different squares modulo $5^k$, with $C_0=1$. At modulus $5^{k+2}$ the ordinary count is $5^{k+1}+2C_k$. The first case keeps $2C_k$ sums and the second keeps $5^{k+1}$. These are exact counts of distinct residues. The character is always evaluated at five, even when the higher modulus is a square.

| Modulus | All possible sums | Retained for product 1 mod 5 | Retained for product 4 mod 5 |
| ---: | ---: | ---: | ---: |
| 5 | 3 | 2 | 1 |
| 25 | 7 | 2 | 5 |
| 125 | 31 | 6 | 25 |
| 625 | 147 | 22 | 125 |

## Generating only the candidates we need

The [experiment](../experiments/positive_five.py) checks for the root by computing $A=\lfloor\sqrt{4N}\rfloor+1$ and testing $A^2-4N=5$. The ordinary comparison uses the same $A$ as its lower endpoint. For $b$-bit factors let $Q=2^b-1$. The upper sum bound is $Q+\lfloor N/Q\rfloor$. We combine the selected sum residues with the possible sums modulo 12. For each surviving sum in increasing order we test whether $S^2-4N$ is a square.

For the nonzero sum digits take $a=1$ or $2$ according as the product is 1 or 4 modulo five. Up to changing both signs, write the local factors as $a+5u$ and $a+5v$. Put $c=(N-a^2)/5$. At the tested moduli $m=25,125,625$ we need only $u$ modulo $h=m/25$. Since $h$ divides 25, the following inverse is exact.

$$
v\equiv(c-au)a^{-1}(1-5ua^{-1})\pmod h,\qquad
S\equiv\pm a^{-1}(N+a^2-25uv)\pmod m .
$$

At 625 this takes 25 choices of $u$. On the main example the restricted generator yields 22 distinct sums and 44 combined positions per period of 7,500. The ordinary generator also lists the 125 multiples of five, giving 294 combined positions. Both searches pay for the initial square root, the upper endpoint division, the four units modulo 12, and the construction of the combined table. The restricted version also checks the initial square difference. These counts do not measure elapsed time.

| Product | Complete interval, ordinary → restricted | Tests through first hit, ordinary → restricted |
| ---: | ---: | ---: |
| 2,503,851,481 | 142 → 20 | 141 → 20 |
| 162,600,751 | 31 → 4 | 26 → 4 |
| 136,995,319 | 53 → 45 | 50 → 43 |

All three products were chosen to pass the initial test. The last product is 4 modulo five. Its restricted search already reaches 43 tests at modulus five. Run `python3 -m experiments.positive_five` for all four moduli and the independent comparison with exhaustive local factor pairs.

## Why this rarely helps at full width

The [population proof](../PrimeFactors/PositiveFivePopulation.lean) counts unordered pairs of distinct 1,024-bit primes whose product has 2,048 bits, using the project's [lower bound for that population](../PrimeFactors/ChebyshevPrimeSample.lean).

* For $A=\lfloor\sqrt{4N}\rfloor+1$, there are at most $2^{1025}$ choices of $A$. Each $A$ gives at most one product satisfying $A^2=4N+5$. Fewer than one in $2^{996}$ eligible pairs can pass.
* Even allowing $A^2=4N+5u^2$ anywhere in the first $2^{64}$ positions above the floor root, we have $A<2^{1026}$ and $u<2^{544}$. Each pair $(A,u)$ gives at most one product. Fewer than one in $2^{451}$ eligible pairs can qualify. This count even allows noninvertible $u$. When $u$ is invertible, $A/u$ supplies the root modulo $N$.

These limits concern the two stated ways of finding the witness. The sum restriction works whenever a valid root is available, regardless of its source.
