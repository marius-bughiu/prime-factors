# When the first Euler zeros change order

For two distinct 1,024-bit primes $p<q$, the first **2,047** positive zeros of the two missing Euler factors come in a predetermined order. The first is contributed by $q$, the second by $p$, and the labels continue to alternate through the 1,024th occurrence of $q$. Reading only those labels reveals nothing beyond the shared bit width. Measuring their heights is a different observation. [Rank theorem](../PrimeFactors/MissingEulerLowZeros.lean)

Write $T_k(x)=2\pi k/\log x$. The omitted Euler factor $1-x^{-it}$ vanishes at each positive $T_k(x)$. The repository already identifies the first zero $T_1(q)$, bounds its timing sensitivity and shows that the count through $2\pi m/\log N$ is always $m-1$. These boundary zeros are explained by the finite Euler factors. The upstream RH and GRH statements give zero-location information but do not supply the numerical ordinates of the omitted factors for a given $N$. [Existing boundary results](character-conjectures.md#comparing-a-factor-with-a-threshold) · [Verification of the upstream statements](https://math.mit.edu/~drew/shortgrh/)

The larger prime always arrives first within the $k$th pair. The comparison with the *next* pair is

$$T_k(p)<T_{k+1}(q)\quad\Longleftrightarrow\quad q^k<p^{k+1}\quad\Longleftrightarrow\quad q^{2k+1}<N^{k+1}.$$

When $p$ and $q$ have $b$ bits, $q<2p$ and $2^{b-1}\le p$. For $1\le k\le b-1$ these inequalities force $q^k<(2p)^k\le p^{k+1}$. Each of the first $b-1$ pairs is therefore complete before the next pair starts. The larger prime also contributes the following zero, giving $2b-1$ guaranteed labels. At five bits $17\cdot31$ has its first reversal at $k=5$, while $17\cdot19$ has it at $k=26$. The closer pair has 51 alternating labels before the first repetition. [Ordering, ranks and checked examples](../PrimeFactors/MissingEulerLowZeros.lean)

At any supplied public time $t\ge0$, put $A=\lfloor t\log N/(2\pi)\rfloor$. The positive zero count is either $A$ or $A-1$ because it sums the floors of the two prime contributions. At $t=2\pi/\log x$ for an integer $x>\sqrt N$, this bit is precisely the comparison $q\ge x$. A test with a certified zero count could answer that comparison. Computing the count affordably from $N$ remains open. [One-bit count and threshold](../PrimeFactors/MissingEulerLowZeros.lean)

For a known larger-prime occurrence $k$, distinguish candidate odd integers $x$ and $x+d$, with $d>0$. If one timing observation has adversarial absolute error at most $\varepsilon$, the two error intervals are disjoint exactly when

$$\varepsilon<\frac{\pi k\log(1+d/x)}{\log x\,\log(x+d)}.$$

This threshold concerns the information in that timing observation alone. At $x=2^{1024}-3$ and $d=2$, it lies between $2^{-1041}$ and $2^{-1040}$ for the first zero. At $k=1024$, whose rank 2,047 is known from the bit width, the threshold is exactly 1,024 times larger, between $2^{-1031}$ and $2^{-1030}$. These are neighboring odd candidate values used to measure resolution. A source of certified timings to either precision would be additional input. [Timing overlap theorem](../PrimeFactors/MissingEulerLowZeros.lean) · [Independent numerical controls](../tests/test_missing_euler_low_zeros.py)

The bounded control $130{,}813=257\cdot509$ attains the nine-bit guarantee. Its first 17 labels alternate. Its 18th label is a second consecutive occurrence of 509, since $509^9>257^{10}$. Lean separately certifies the factorization. The ordinary Fermat baseline obtains it in 22 square tests. The order comparison uses the known factors to illustrate the theorem. [Certificate and strict crossing](../PrimeFactors/MissingEulerLowZeros.lean)
