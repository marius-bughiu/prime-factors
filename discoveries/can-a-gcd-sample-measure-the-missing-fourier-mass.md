# Can a gcd sample measure the missing Fourier mass?

Yes. For $221=13\cdot17$, the part missing from the normalized Jacobi-prefix spectrum is exactly $19/2035$. A public experiment measures the same quantity with gcds and two uniformly chosen residues. Using just one residue per draw and a different weight improves the accuracy substantially. At the precision corresponding to a four-unit change in the proposed factor sum, the three sample means need **1,347, 89 and 88 draws** respectively. The last figure is optimal within a specified class of unbiased estimators. A single positive draw in any of these experiments already contains a proper divisor. [Exact mass](../PrimeFactors/JacobiChordQuadrature.lean) · [Independent replay on 221](../tests/test_jacobi_chord_quadrature.py)

## What is missing?

Let $N=pq$ for distinct odd primes. Give each nonzero frequency $k$ weight $w(k)=1/(4\sin^2(\pi k/N))$, and normalize the weights to sum to one. This defines a public reference distribution. The actual signed Jacobi prefix, after removing its mean, has these same relative squared Fourier magnitudes at unit frequencies $\gcd(k,N)=1$. All other frequencies have magnitude zero. Its normalized spectrum is therefore the public law conditioned on the units. The missing fraction is

$$
\delta=\frac{p^2+q^2-2}{N^2-1}.
$$

For **every** frequency statistic between zero and one, replacing the actual law by the public reference changes its mean by at most $\delta$. The nonunit indicator attains equality. This is the exact total-variation distance between the two laws. For balanced $p<q\le2p$, $\delta$ is of order $1/N$. Ordinary uniform sampling of a nonzero residue yields a nonunit with probability $u=(p+q-2)/(N-1)$, of order $1/\sqrt N$. Thus drawing frequencies in proportion to these Fourier magnitudes makes nonunits less frequent. [Sharp bounded-statistic result](../PrimeFactors/JacobiChordQuadrature.lean) · [Fourier normalization](what-mean-square-error-can-certify-for-signed-jacobi-prefixes.md)

## Three public measurements

1. **Two residues and one bit.** Choose an ordered pair $(x,y)$ uniformly from the $N^2-1$ residue pairs other than $(0,0)$. Read one if $\gcd(\gcd(x,y),N)>1$ and zero otherwise. The $q^2-1$ nonzero pairs divisible by $p$ in both coordinates and the $p^2-1$ nonzero pairs divisible by $q$ are disjoint. The expected reading is exactly $\delta$. One draw uses two uniform residues and two gcds, with the origin excluded. This realizes the binary missing-mass reading using only integers. The complementary primitive-pair count is the classical Jordan totient $J_2(N)$. [Pair-count proof](../PrimeFactors/JacobiChordQuadrature.lean) · [NIST DLMF, Jordan's function](https://dlmf.nist.gov/27.2)
2. **One residue weighted by its gcd.** Choose $x$ uniformly from $1,\ldots,N-1$ and set $g=\gcd(x,N)$. A unit returns zero. A nonunit returns $(N/g+1)/(N+1)$. For example, the $q-1$ nonzero multiples of $p$ each have numerator $q+1$ and contribute $q^2-1$ before normalization. The extra one accounts for the axis cells whose first coordinate was zero in the two-residue method. This gives another unbiased reading, using one residue and one gcd. Its variance is at most $(q+1)/(N+1)$ times the two-residue variance when $p<q$. [Single-residue quadrature and variance reduction](../PrimeFactors/JacobiChordSingleDraw.lean)
3. **Best weight under a zero-on-units constraint.** Give every nonunit the same weight $\delta/u$ and give units zero. The public rule can compute that weight when needed, since its nonunit gcd $g$ supplies the pair $g,N/g$. For $t$ independent draws with replacement the mean-square error is exactly $\delta^2(1-u)/(ut)$. Every unbiased one-draw function of the selected residue that returns zero on every unit has an empirical mean with at least this error. The proof compares the expected square of its difference from the constant-on-nonunits rule with zero. Biased estimates, statistics using additional information on the units, and stopping at a positive draw are outside this bound. [Attained minimum and hypotheses](../PrimeFactors/JacobiChordSingleDraw.lean)

## How many draws buy meaningful precision?

At a fixed product, a candidate sum $S$ gives the proposed mass $(S^2-2N-2)/(N^2-1)$. Half the change from $S$ to $S+4$ is $(4S+8)/(N^2-1)$. Four is the spacing imposed by the odd-product congruence modulo four. Further constraints can rule out particular candidate sums. The comparison below asks for the **root-mean-square error** of a sample mean to fall strictly below this half-step. It does not certify the error of one observed sample. [Two-residue calculation](../PrimeFactors/JacobiChordSampleCost.lean)

| Measurement on 221 | Population visited by the replay | Positive entries | Independent draws needed |
| --- | ---: | ---: | ---: |
| Two-residue flag | 48,840 | 456 | 1,347 |
| One-residue weight $(N/g+1)/(N+1)$ | 220 | 28 | 89 |
| Best unbiased zero-on-units weight | 220 | 28 | 88 |

For this example the two possible positive folded weights are $18/222$ and $14/222$. The optimal weight is $19/259$ at every nonunit. The replay enumerates every possible draw for the product 221 using integer gcds and rational arithmetic. The known primes enter only in computing the evaluation threshold from the actual sum, 30. [Run the regression](../tests/test_jacobi_chord_quadrature.py)

For $3\le p<q\le 2p$, the two-residue sample mean requires $128t>(N-1)^2$ to reach that precision. Every unbiased one-residue estimator in the class above requires $216pt>(N-1)^2$. Substituting $\delta\asymp 1/N$, $u\asymp1/\sqrt N$ and a half-step of order $N^{-3/2}$ in the exact formula shows that the optimal rule needs order $N^{3/2}$ draws on the balanced band. At 2,048 bits this remains impractical. Ordinary single-residue gcd sampling reaches its first positive draw in $1/u$ draws on average and exposes a divisor directly. The improvement here is in estimating a real spectral statistic from independent samples. [Two-residue budget](../PrimeFactors/JacobiChordSampleCost.lean) · [One-residue budget and exact risk](../PrimeFactors/JacobiChordSingleDraw.lean)

Earlier project results study the unweighted nonunit count on a shortened prefix and the squared gcd averaged over one period. The present measurement uses the full nonzero residue grid and matches the normalized missing Fourier mass exactly. [Fractional prefix sampling](what-two-corrections-buy-for-a-prefix-count.md) · [Full-period squared-gcd moments](../PrimeFactors/DivisorAliasGcdMean.lean)
