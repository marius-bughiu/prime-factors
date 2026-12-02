# How often does a truncated Fourier series give the exact signed Jacobi prefix?

For the selected product $697=17\cdot41$, one Fourier approximation gave the exact integer at **671 of 697 endpoints**. It rounded incorrectly at endpoints 13, 14 and 15, among 26 failures. From the discarded frequencies alone we could certify **at least 529** correct endpoints. A specified endpoint such as $\lfloor N/8\rfloor$ still needs its own error check. [Independent interval replay](../tests/test_jacobi_prefix_mean_square.py) · [Earlier single-endpoint bound](why-one-sharp-jacobi-prefix-has-a-large-absolute-tail.md)

## Measuring cancellation across endpoints

Fix any distinct odd primes $p,q$ and $N=pq$. Let $S(x)$ be the ordinary integer sum of Jacobi symbols $(j/N)$ for $0\le j\le x<N$. Choose a set $A$ of frequencies containing zero. Let $P_A$ use the exact Fourier coefficients of $S$ on this set, including its mean. Its error averaged over the $N$ endpoints is exactly

$$
 \frac{1}{N}\sum_x |S(x)-P_A(x)|^2
  = \frac{1}{N}\sum_{\substack{k\notin A\\ \gcd(k,N)=1}}
        \frac{1}{4\sin^2(\pi k/N)} .
$$

The cyclic difference $S(x)-S(x-1)$ is the Jacobi symbol at $x$. In the unnormalized Fourier transform, the squared magnitude of this difference is $N$ at each unit frequency and zero elsewhere. Taking a difference multiplies the prefix coefficient by $1-e^{-2\pi i k/N}$. Dividing at nonzero frequencies and applying Parseval gives the displayed formula. The same calculation proves that every other choice of coefficients supported on $A$ has at least this much mean-square error. This is finite arithmetic and Fourier analysis for each individual input. [Exact tail and optimality](../PrimeFactors/JacobiPrefixMeanSquare.lean)

Suppose we keep all frequencies within cyclic distance $J\ge1$ of zero and discard the rest. The mean-square error is at most $N/(8J)$. If $2J<\min(p,q)$, it is also at least $N/(16\pi^2J)$. For the upper bound, the reciprocal squared chords admit a telescoping majorant. For the lower bound, all $J$ frequencies from $J+1$ through $2J$ are units, and each chord has length at most $4\pi J/N$. Thus a genuinely short initial band has root-mean-square error of order $\sqrt{N/J}$ in this range. The lower bound describes an average of squares and allows the error to concentrate. [Both bounds](../PrimeFactors/JacobiPrefixRoundingFrequency.lean)

## What can be rounded?

Write $E$ for the **sum** of squared errors over the period. At most $\lfloor4E\rfloor$ endpoints can have error at least $1/2$. Rounding the real part everywhere else recovers the signed integer and hence its parity. For an implementation with an additional absolute error at most $\eta<1/2$, the same count is at most $E/(1/2-\eta)^2$. Every omitted unit adds at least $1/4$ to $E$. Thus certifying at most $B$ uncertain endpoints by the bound $\lfloor4E\rfloor$ requires omitting at most $B$ unit frequencies. A small failure count over the full period leaves open which endpoints lie among the failures. [Half-unit count and its limitation](../PrimeFactors/JacobiPrefixRoundingFrequency.lean)

In the $697$ control we discarded the middle quarter of frequency residues, those with $\min(k,697-k)\ge3\cdot697/8$. Of 174 discarded frequencies, 160 were units. A rational chord bound gives at most $\lfloor16\cdot160/9\rfloor=284$ uncertain endpoints. Outward-rounded 64-bit cosine bounds put $\lfloor4E\rfloor$ at precisely 168. An independent convolution used **all 174** discarded modes and direct signed Jacobi prefixes to check all 697 errors. It certified 26 outside the half-unit tolerance. Both 43 and 87, the sixteenth and eighth cutoffs, fell inside. The replay uses 697 Jacobi evaluations, a table of 697 cosine enclosures, 697 kernel rows of 174 cosines each, and 697 convolution rows of 697 terms. The two selected cutoffs alone can share a direct scan of 87 Jacobi evaluations. The formal identities assume exact retained coefficients; the mean-square formula gives their error energy without supplying their phases or the zero-frequency mean. [Reproducible test](../tests/test_jacobi_prefix_mean_square.py)

## What the full variance contains

Keeping just the constant coefficient gives the variance $V$ of the signed prefix over the full period. The exact identity is

$$
  12NV=(p^2-1)(q^2-1)=(N+1)^2-(p+q)^2.
$$

One way to evaluate the chord sum first includes every frequency on the $N$-grid except zero. A centered linear ramp has total squared deviation $N(N^2-1)/12$, and its finite differences yield the reciprocal squared chords by Parseval. Removing multiples of $p$ and $q$ subtracts the sums on the smaller $q$- and $p$-grids. For 697 the signed prefixes have mean zero, their squares sum to 40,320, and $12NV=483{,}840$. Using this identity to determine the factor sum requires an independent reading of $V$ with sufficient absolute precision. A direct measurement visits an entire Jacobi period. [Ramp identity](../PrimeFactors/CyclicReciprocalChordMass.lean) · [Exact semiprime variance](../PrimeFactors/JacobiPrefixVariance.lean)

## Which average is being taken?

Jonathan Bober's Fourier truncation theorem approximates the local average of a character sum over an interval. Here each target is a sharp individual prefix and the average is taken **after squaring its approximation error**. The pinned Riemann repository also uses second moments in a different setting. Its energy estimate bounds coset-amplitude sums for admissible filling data, with explicit local-density hypotheses. The finite prefix identities above use neither that estimate nor a Riemann hypothesis. [Bober, *Averages of character sums*](https://arxiv.org/abs/1409.1840) · [Pinned energy estimate](https://github.com/leanprover-community/riemann-hypothesis/blob/4ec62d087b09beb83e6ca15f4441809e34248b43/src/New/Spanning/MainTerm/EnergyEstimate.lean#L483)

Earlier project results treat a single polynomial that must round correctly at **every** endpoint, the absolute Fourier tail at a specified eighth cutoff, and a smoothed evaluation with explicit edge corrections at one cutoff. Those comparisons matter when the goal is a particular low bit. [All-endpoint requirement](why-a-short-fourier-series-cannot-round-every-jacobi-prefix.md) · [Absolute tail at the eighth](why-one-sharp-jacobi-prefix-has-a-large-absolute-tail.md) · [Single-cutoff smoothing and correction](smoothing-one-jacobi-prefix-at-a-time.md)
