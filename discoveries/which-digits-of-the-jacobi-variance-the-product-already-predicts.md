# Which digits of the Jacobi-prefix variance does the product already predict?

If a 2,048-bit product of two 1,024-bit primes starts with 32 one bits, its value alone determines the first **62 fractional binary digits of $24V$**. Here $V$ is the variance of the running signed Jacobi sums over the full period. In another region, two populations of more than $2^{1948}$ full-size products each share the **same leading 37 bits** and give opposite first fractional digits. The counting argument uses published prime-count estimates. [Lean proofs](../PrimeFactors/JacobiVariancePublicDigits.lean) · [Definition and factor-recovery precision](how-much-precision-in-the-jacobi-prefix-variance-reveals-the-factors.md)

## What the public upper limit gives

Suppose $N=pq$ with distinct odd primes $p<q\le B$. The difference between the maximum possible product $B^2$ and $N$ bounds the gap, since

$$
B^2-N-B(q-p)=(B-q)(B+p)\ge0.
$$

The normalized variance satisfies $2N-4-24V=2((q-p)^2-1)/N$. Consequently a positive integer scale $K$ passing the public test $2K(B^2-N)^2\le B^2N$ satisfies

$$
\lfloor 24KV\rfloor=K(2N-4)-1 .
$$

For $K=2^b$ this fixes the fractional part of $24V$ in the final bin of width $2^{-b}$. If $N\ge B^2/2$ and $T(B^2-N)\le B^2$, every $K\le T^2/4$ passes. Taking $B=2^{1024}$ and $T=2^{32}$ gives the 62-digit result. Checking the condition involves only integer arithmetic on the product. It recognizes readings already implied by the factor-width promise. [Public test and leading-bit corollary](../PrimeFactors/JacobiVariancePublicDigits.lean)

## Two outcomes with identical leading product bits

Let $B=2^{1024}$ and $w=5\cdot2^{984}$. In each row choose primes independently in the intervals starting at the indicated endpoints, open on the left and closed after adding $w$.

| Start for $p$ | Start for $q$ | Outcome |
|---|---|---|
| $20B/32$ | $27B/32$ | $\lfloor48V\rfloor=4N-9$ |
| $18B/32$ | $30B/32$ | $\lfloor48V\rfloor=4N-10$ |

Both lower endpoint products equal $135B^2/256$. Every product in both rectangles has high byte $\mathtt{87}$ in hexadecimal followed by 29 zero bits. In the first rectangle $4((q-p)^2-1)\le N$ throughout. In the second rectangle this inequality fails throughout. Subtracting the published bounds for the Chebyshev function at the ends of each prime interval, and charging each prime at most 710 in that difference, gives more than $2^{974}$ primes per interval. Unique factorization makes the products of the chosen pairs distinct. Lean takes the published endpoint estimates as an explicit premise. The source establishes them unconditionally. These counts compare what the shared leading digits predict. Other public digits are available to a factoring algorithm. [Population proof](../PrimeFactors/JacobiVariancePublicDigits.lean) · [Broadbent, Kadiri, Lumley, Ng and Wilk, Table 14](https://arxiv.org/pdf/2002.11068v2#page=31)

For smaller controls, $555{,}911=631\cdot881$ and $555{,}913=569\cdot977$ differ by two and share the first sixteen of their twenty bits. The first gives $4N-9$ and the second $4N-10$. These products were selected to show both outcomes. The factor certificates use 11 and 28 ordinary midpoint tests respectively. [Checked cuts](../PrimeFactors/JacobiVariancePublicDigits.lean)
