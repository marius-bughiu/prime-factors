# How accurately would a cubic discriminant count have to be known?

Suppose $N=pq$ with distinct primes $5\le p<q<2p$. For every coefficient pair $(r,s)$ modulo $N$, take the Jacobi symbol of the discriminant of $X^3-rX^2+sX-1$. Let $Z$ count the pairs giving zero. If an integer estimate $E$ satisfies $|E-Z|\le N/2$, the following formula gives **the exact prime sum**.

$$S=2\left\lfloor\frac{E+4N}{2N}\right\rfloor=p+q.$$

One integer square root of $S^2-4N$ then gives the gap, and halving $S$ plus or minus the gap gives the primes. Computing this formula takes a supplied estimate. An efficient way to acquire an estimate at this accuracy from $N$ remains open. [Integer decoder and factor proof](../PrimeFactors/CubicDiscriminantSum.lean)

At $N=187$, direct enumeration finds 4,666 zero signs among 34,969 pairs. Every integer estimate from 4,573 through 4,759 decodes to 28, yielding 11 and 17. Among the zero signs, 160 have discriminant divisible by the entire product. On the deliberately unbalanced input $205=5\cdot41$, even the exact count 7,564 decodes to 40, whereas the prime sum is 46. [Direct enumeration and boundary control](../tests/test_cubic_discriminant_sum.py)

At a prime $p$, there are $p-1$ singular rows. The remaining $p^2-p+1$ rows have nonzero discriminant. Applying CRT to both coefficients and expanding the product gives

$$Z=N^2-(p^2-p+1)(q^2-q+1)=N(S-3)+S-1-(q-p)^2.$$

The balanced assumption gives $2(q-p)^2<N$. Also $2S\le N$ in the stated range. These inequalities leave enough room for a count error of $N/2$ when rounding to an even sum. The two sign counts differ by exactly one, so their difference is already determined before either count is measured. Exhausting the coefficient plane would require $N^2$ rows. A simpler exact count with comparable mathematical content is the number of nonunits modulo $N$, which equals $p+q-1$. [Population identity](../PrimeFactors/CubicDiscriminantSum.lean) · [Signed populations](what-a-cubic-discriminant-reveals-at-the-public-product.md)

## What would ordinary sampling cost?

Draw $T$ coefficient pairs independently and uniformly with replacement. Estimate $Z$ as $N^2$ times the observed proportion of zeros. The estimator has exact mean-squared error $Z(N^2-Z)/T$. Its root-mean-square error is at most $N/2$ precisely when

$$T\,N^2\ge4Z(N^2-Z).$$

At 187 that takes at least 16,174 draws. For any two 1,024-bit primes, **at least $2^{3069}$ draws** are necessary for this estimator to meet the RMS target. RMS is an average over repeated sampling, while the decoder guarantees the answer for each estimate within its stated tolerance. A uniformly sampled row has probability below $2/p$ of even having zero sign. Conditional on a zero sign, fewer than one in $p+q+1$ rows is singular at both primes. These sampling results leave room for a different mathematical way of obtaining the count. [Finite-sample variance and lower bound](../PrimeFactors/CubicDiscriminantSampling.lean) · [Local incidence bounds](../PrimeFactors/CubicDiscriminantSum.lean)
