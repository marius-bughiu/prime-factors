# Which Newton digits remember the prime endings?

Fourteen of the bits in the 235-bit encoding have a direct interpretation. Take a product $N=pq\equiv1\pmod8$ of two distinct primes. At each of seven orders, the lowest stored bit on each of the two Newton grids counts selected Jacobi prefixes modulo two. For $33=3\cdot11$ and $161=7\cdot23$, the following bits agree with the seeds obtained from independent exact Bernoulli sums. Both products equal 33 modulo 64. Entries run from order index zero on the left to index six on the right. [Prime-product proof](../PrimeFactors/PrimeProductGridDigits.lean) · [Exact seed words](../benchmarks/degree-seven-moment-replay.json)

| Product | Grid starting at 1 | Grid starting at 9 |
| ---: | :---: | :---: |
| 33 | 1 1 0 1 1 1 0 | 1 1 1 1 0 1 1 |
| 161 | 0 1 1 1 1 0 0 | 0 1 0 0 1 0 0 |

## What one bit counts

For an index $0\le r<7$, set $e=4r+v_2(r!)$ and $U=2^{e+3}$. For each odd $i<U/2$ put $x=(Ni)^2$. On the grid with offset $a\in\{1,9\}$, keep $i$ precisely when $x\equiv a\pmod{16}$ and $\binom{(x-a)/16}{r}$ is odd. The desired bit is the parity of

$$
\sum_{i\;\mathrm{kept}}\left(
\left\lfloor\frac{iN}{U}\right\rfloor+
\left\lfloor\frac{ip}{U}\right\rfloor+
\left\lfloor\frac{iq}{U}\right\rfloor\right).
$$

The first floor counts the positive positions before the endpoint $\lceil iN/U\rceil$. A Jacobi symbol contributes one modulo two exactly when the position is coprime to $N$. Because the endpoint is below $N$, positive multiples of $p$ and $q$ are disjoint there. Their counts give the two remaining floors. Addition and subtraction agree modulo two. [Prefix and nonunit counts](../PrimeFactors/FractionalNonunitPrefix.lean) · [Ordered sums for the two readings](../PrimeFactors/OrderedDyadicMomentReadings.lean)

For example, $r=0$ gives $U=8$. At $N=33$, the offset-1 grid keeps $i=1$ and the three floors are $4,0,1$, with odd sum. The offset-9 grid keeps $i=3$ and the floors are $12,1,4$, again with odd sum. At $N=161$ the same two indices give $20,0,2$ and $60,2,8$. Both sums are even. [Floor-sum definition](../PrimeFactors/HigherGridParityDefinitions.lean)

## Why the binomial coefficient appears

At a kept grid node $x=a+16t$, the monic polynomial for row $r$ evaluates to $16^r r!\binom{t}{r}$. Ordered reflection contributes a factor of two and the sum or difference of the two character signs contributes another factor of two. Removing $2^{e+2}$ leaves an odd factorial factor times the binomial coefficient. Its parity selects the surviving positions. The proof checks this for any word representing the native readings, including the carry transferred from the rounded first grid to the second one. [Factorial divisibility](../PrimeFactors/EvenMomentFactorialBounds.lean) · [Word representation](../PrimeFactors/PairedGridEncoding.lean) · [Digit theorem](../PrimeFactors/PrimeProductGridDigits.lean)

The long sum reduces to at most four active positions per grid and index. For the highest indices, the reduced expression needs only the two factor remainders modulo 64. At lower indices, even fewer factor bits suffice. [Residue-lane cancellation and the exact count](how-two-residue-lanes-cancel-in-a-grid-digit.md)

The formula explains why independently assigned grid weights can realize bits that prime-product weights cannot. With $p$ and $q$ supplied, the displayed floors are arithmetic on known integers. With only $N$ supplied, two of the floors contain unknown factors. A direct Jacobi-prefix evaluator can obtain the readings from $N$, but its number of symbol evaluations still grows linearly with $N$. [Unrestricted two-grid model](why-the-two-free-grids-need-235-bits.md) · [Checked cost of acquiring the readings](reading-even-moments-with-one-ordered-jacobi-scan.md)
