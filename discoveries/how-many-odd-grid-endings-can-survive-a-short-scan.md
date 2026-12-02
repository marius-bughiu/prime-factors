# How many factor endings can survive a short scan?

For an odd prime grid denominator $d$, fix the nonzero product remainder and supply the first $J$ Jacobi-prefix parities. If $J\ge1$, every attainable observation leaves at most **$64\lfloor16d/J\rfloor+32$ ordered first-factor residues modulo $d$**. Each surviving first residue fixes the second through the product. In particular, stopping after $J=\lfloor d/H\rfloor$ sites leaves at most **$1025H+32$** residues for every positive integer $H$, including cases where $J=0$. The earlier single-window estimate grew quadratically in $H$. [Linear bound](../PrimeFactors/OddPrefixLinearAmbiguity.lean) · [Earlier estimate](how-far-the-odd-grid-can-be-shortened-with-bounded-ambiguity.md)

At $d=65{,}537$ there are 65,536 possible first residues before the scan. These are guaranteed upper bounds, calculated using the actual integer cutoff.

| Last allowed fraction of the input | Supplied parities | Maximum surviving ordered first residues |
| --- | ---: | ---: |
| 1/4 | 16,384 | 4,128 |
| 1/5 | 13,107 | 5,152 |
| 1/16 | 4,096 | 16,416 |

For an actual product $N=pq$ of distinct primes above $d$, the scans end at character index $\lfloor JN/d\rfloor\le\lfloor N/H\rfloor$. The known product term converts a raw parity to the sum of the two modular columns. A direct scan still visits the character positions through that endpoint. The theorem bounds the number of modular candidates after acquiring the entire stipulated prefix of observations. [Character-to-column identity](../PrimeFactors/OddPrimePrefixRecovery.lean) · [Rounded endpoint](../PrimeFactors/OddPrefixFejerWindow.lean)

## Why the ambiguity grows only linearly

A comparison of two candidate rows produces a four-sine signal. A negative value marks an observed parity disagreement. If the rows match throughout the scan, every negative value occurs outside the scanned arc and its reflection. Weight the signal by a Fejér kernel, the squared absolute value of a short geometric sum. The sum of the weights across the omitted arc is at most $\frac{d^2}{2J}$. The proof sums a telescoping majorant for the squared reciprocal distance from the origin. [Sign identity](../PrimeFactors/OddPrefixSineSites.lean) · [Finite-grid tail estimate](../PrimeFactors/OddPrefixFejerTailMass.lean) · [Fejér’s original paper](https://geodesic.mathdoc.fr/item/MAN_1904__58_158116/)

The absolute value of a Fourier coefficient is at most the sum of the absolute weighted signal values. Replacing the absolute values by the signed values charges the negative sites twice. The sum of their weights is already bounded. Once the window length exceeds $16d/J$, two matching rows must therefore satisfy one of a short list of modular sum relations. For the fixed product, each relation involving the competing residues gives a polynomial of degree at most two in the first residue. Counting these possibilities gives the stated bound. [Fourier inequality and exact window length](../PrimeFactors/OddPrefixLinearAmbiguity.lean) · [Count over all matching rows](../PrimeFactors/OddPrefixWindowCompetitors.lean)

## Where a linear lower bound occurs

For each $H\ge2$, Bertrand’s postulate gives an odd prime $d$ strictly between $H$ and $2H$. Such a scan acquires exactly one parity. At every fixed nonzero product residue there are $d-1$ possible first residues and only two possible answers. Some attainable answer must retain at least $\frac{d-1}{2}\ge H/2$ of them. At $H=100,d=193$ and product residue one, direct enumeration gives 94 first residues with normalized parity zero and 98 with parity one. Lean checks both counts. [One-site lower bound and finite control](../PrimeFactors/OddPrefixLinearAmbiguity.lean)

The linear dependence on $H$ is therefore necessary for a bound uniform in every prime denominator. The example uses $H<d<2H$. Determining the worst surviving population when $d/H$ grows arbitrarily large requires a separate argument. The residues counted here can each correspond to many different prime integers. [One-site theorem](../PrimeFactors/OddPrefixLinearAmbiguity.lean)
