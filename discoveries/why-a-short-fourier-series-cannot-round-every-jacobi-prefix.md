# How many Fourier modes can round every Jacobi prefix?

For $N=697=17\cdot41$, suppose we want the signed sum of the Jacobi symbols up to **every** endpoint from 0 through 696. We could try fitting one trigonometric polynomial and rounding its answer at each endpoint. Even with complete freedom to choose its frequencies and coefficients, **at least 147 complex Fourier modes** are necessary to get within half a unit everywhere. The requirement applies to the single fitted function. Computing one selected endpoint or computing parity directly remains a different question. [Lean proof for the ordinary integer prefixes](../PrimeFactors/JacobiPrefixFourierBudget.lean)

For any two distinct odd primes $p,q$, set $N=pq$, $J(x)=(x/N)$ and $S(x)=\sum_{j=0}^x J(j)$ for $0\le x<N$. Write $P(x)=\sum_{k\in A}c_k e^{2\pi i kx/N}$, with one frequency counted per residue in $A$. If $|S(x)-P(x)|<1/2$ at every endpoint, then

$$
4|A|>N-2p-2q+4.
$$

For primes at least 20 this requires more than $N/5$ modes. As both primes grow, the lower bound approaches one quarter of the grid. At balanced 2,048-bit width the count therefore exceeds $2^{2047}/5$. This counts support size. A representation with structured coefficients can still admit fast evaluation, and writing all prefixes by a direct scan takes just one Jacobi addition per position once its value is available. [Exact support inequality and one-fifth corollary](../PrimeFactors/JacobiPrefixFourierBudget.lean)

## Why two neighboring symbols suffice

The complete Jacobi period sums to zero, so the prefix has the cyclic increment $S(x)-S(x-1)=J(x)$. Consider $W(x)=S(x)-S(x-2)=J(x)+J(x-1)$. The two cutoff errors add to less than one in absolute value. The function $P(x)-P(x-2)$ therefore approximates $W$ with total squared error strictly below $N$, and it uses frequencies only from $A$. [Cyclic prefix and error calculation](../PrimeFactors/JacobiPrefixFourierBudget.lean)

The total squared size of $W$ is $2(p-1)(q-1)+2$. Each copy of $J$ contributes $(p-1)(q-1)$, the number of units modulo $N$. The cross term contributes two because the lag-one correlation of the quadratic character is $-1$ at each prime, giving $+1$ after multiplication. The same argument at every lag gives

$$
\sum_x J(x+h)J(x)=(p\,\mathbf 1_{p\mid h}-1)(q\,\mathbf 1_{q\mid h}-1).
$$

The right side is the discrete Fourier transform of the unit indicator. Fourier inversion then shows that the squared absolute value of a Jacobi Fourier coefficient is $N$ on units and zero elsewhere, in the unnormalized convention. Adding a shifted copy gives $W$ at most $4N$ squared Fourier magnitude in each mode. Parseval's identity divides by $N$, so each retained mode accounts for at most four units of total squared size. The omitted modes must fit in the error budget of less than $N$. Substituting the total gives the claimed inequality. All these steps are finite and checked in Lean. [Correlation and Parseval](../PrimeFactors/JacobiPrefixFourierBudget.lean) · [Unit-indicator transform](../PrimeFactors/FourierAccess.lean)

## Which analytic results supply an actual value?

The pinned Riemann release proves zero-location and nonvanishing statements for Dirichlet $L$-functions. Montgomery and Vaughan's GRH estimate bounds the maximum absolute prefix by $O(\sqrt N\log\log N)$. This controls its size. To read an integer by rounding, an algorithm still needs a computed center with certified absolute error below $1/2$. A bound that allows both odd and even answers leaves parity undetermined. The Fourier support theorem above requires no zero-location hypothesis. [Pinned statements](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab/src/Statements.lean) · [Independent verification](https://math.mit.edu/~drew/grh/) · [Montgomery and Vaughan](https://doi.org/10.1007/BF01390204)

Hiary's Theorem 4.4 does give an operation count for approximating one character sum to a chosen error. Its modulus-dependent factor for $N=\prod r^{a_r}$ is $\prod r^{\lceil a_r/3\rceil}$, with logarithmic factors and separate modulus-dependent preprocessing. At squarefree $N=pq$ the displayed factor is $N$. Section 3 also describes smoothing for a *chosen* cutoff of a primitive character using about $N^{1/2+o(1)}$ terms and a Gauss sum. The freedom to treat the endpoint separately matters to that comparison. [Hiary, §3 and Theorem 4.4](https://arxiv.org/pdf/1205.4687#page=8)

For the specific first eighth at $N\equiv1\pmod8$, the project's existing class-number formula has an explicit budget. In the stated 2,048-bit interval it uses at most $21.1365\sqrt N$ odd Jacobi evaluations, with separate certified errors for the Gaussian weights and their sum. It already exceeds $2^{1027}$ symbol positions there. Parity of that one integer tests whether 2 is a square modulo $N$. The all-endpoint Fourier bound does not charge that method for any of the other cutoffs. [First-eighth parity](what-the-first-eighth-of-a-character-sum-reads.md) · [Cohen's Gaussian formula, §3.1](https://www.numdam.org/item/JTNB_1989__1_1_117_0.pdf#page=7) · [Precision and term counts](rounding-a-smoothed-class-number-reading.md)
