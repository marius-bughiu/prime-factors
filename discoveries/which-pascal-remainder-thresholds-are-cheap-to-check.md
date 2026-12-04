# Which Pascal remainder thresholds are cheap to check?

The first binary fractional digit of $C/N$ can be computed without evaluating any binomial. Here $N=pq$ for distinct odd primes $p<q<2p$ and $C=\binom{N-1}{2\lfloor\sqrt N\rfloor}\bmod N$. Compute $D=(\lfloor\sqrt N\rfloor+1)^2-N$. **The first digit is zero exactly when $D=1$ or $D=4$.** Otherwise it is one. This costs one integer square root of the product. The zero cases correspond to prime gaps of two or four and already split at the first Fermat midpoint. Of 330 small eligible products the digit was zero on 21. [Lean theorem](../PrimeFactors/PascalRatioThreshold.lean) · [Bounded binomial checks](../experiments/pascal_ratio_threshold.py)

This digit is a threshold at $N/2$. It differs from reading the first bit of the canonical remainder after padding to a fixed binary width. The earlier theorem that decodes the larger prime from the upper half of the padded remainder needs many digits. [Precision theorem](what-either-half-of-one-pascal-remainder-reveals.md)

## A rational threshold measures a shifted factor ratio

Let $0<b\le a\le2b$ and assume $14b^2\le\lfloor\sqrt N\rfloor$. With $G=bq-ap$, the exact comparison is

$$2bC\ge aN\quad\Longleftrightarrow\quad aG\ge3ab+2b^2.$$

Thus a reading compares the ratio $q/p$ against $a/b$ with a small integer correction. The proof multiplies the identity for $C$ by the public weights and obtains
$$a(2bC-aN)=q(aG-3ab-2b^2)+2b(G+a).$$
The size assumption makes the sign unambiguous. If the ordinary ratio comparison and the Pascal comparison give different answers, $0\le G<5b$. In that case $G^2+4abN=(bq+ap)^2$, and the square root on the right is the first integer at or above $\sqrt{4abN}$. A single public weighted midpoint suffices for the correction. Testing whether its displacement is a square and checking the oriented factor product distinguish real corrections from squares produced by the opposite orientation. Outside this narrow case the unknown factor ratio is still needed. [Threshold and oriented exception proof](../PrimeFactors/PascalRatioThreshold.lean)

## What happens at a ratio of three halves?

For $a=3,b=2$ only $G=1,5,7$ can produce a correction for the eligible primes. Compute $W=\lceil\sqrt{24N}\rceil$. For the three possible $d$, check the displacement and whether $(W-d)/6$ and $(W+d)/4$ are the correctly oriented factor pair. On $3{,}431=47\cdot73$, $G=5$ and the ordinary ratio passes while the Pascal threshold fails. On $3{,}149=47\cdot67$ the displacement is 49, but $G=-7$, so the correction is absent.

The direct binomial census checked 1,091 eligible rational comparisons across 330 products. At the three-halves threshold there were 18 positive corrections on 267 eligible rows. A check using only the unsigned square would have counted 14 more. This explains which information is inexpensive at a rational threshold and where estimating the factor ratio remains necessary. [Reproducible census](../experiments/pascal_ratio_threshold.py)
