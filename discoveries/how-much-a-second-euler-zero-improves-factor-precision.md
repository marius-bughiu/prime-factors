# How much a second Euler zero improves factor precision

Suppose we could measure the first two positive zero heights of the missing Euler factors at $N=pq$. Would two measurements make the factors easier to distinguish? For candidates all 1,024 bits wide and constrained to the same product, the second measurement improves the permitted absolute error by **less than 0.196%**. The spacing between the measurements does tolerate a common unknown clock offset. A method to obtain either height cheaply from $N$ remains open. [Lean precision and prefix theorems](../PrimeFactors/EulerBoundaryFrequencies.lean)

## Which heights carry factor information?

The principal Dirichlet L-function of level $N$ equals the Riemann zeta function times $(1-p^{-s})(1-q^{-s})$ away from $s=1$. At $s=it$, the positive zeros of the factor for $x$ occur at the positive multiples of $H(x)=2\pi/\log x$. For $1<p<q$, the first height is $H(q)$. The height $H(p)$ has rank two exactly when $q<p^2$, which holds for distinct primes of the same bit width. The rank count includes multiplicities. This relation comes from the explicit Euler factors. The upstream RH and GRH verification concerns the locations of nontrivial zeros and supplies no certified height measurement for these finite factors. [Pinned Mathlib identity](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L168-L175) · [Earlier rank and one-measurement bounds](when-the-first-euler-zeros-change-order.md) · [Upstream verification record](https://math.mit.edu/~drew/shortgrh/)

## Precision with two measurements

Compare two candidate pairs $(a,x)$ and $(b,y)$ with $1<b<a\le x<y$ and $ax=by$. They model uncertainty about the factor location along a fixed-product curve. Define $r(u,v)=(H(u)-H(v))/2$ for $u<v$. If each measurement has absolute error at most $\varepsilon$, the two candidates' first-height intervals overlap as soon as $\varepsilon\ge r(x,y)$. Their two-height observations can coincide exactly when $\varepsilon\ge r(b,a)$. The exact gain is

$$\frac{r(b,a)}{r(x,y)}=\frac{\log x\,\log y}{\log b\,\log a}.$$

At common width 1,024 this ratio is below 1.00196. Existing neighboring odd candidates near the upper end of that width require the first height to be measured with an absolute error between $2^{-1041}$ and $2^{-1040}$ to reach the interval-overlap threshold. A second height therefore changes little at full precision. These are limits on observations supplied to the model. [Joint threshold](../PrimeFactors/EulerBoundaryFrequencies.lean) · [Neighboring candidate calculation](when-the-first-euler-zeros-change-order.md)

If the clock also has an unknown common additive offset for the two events, their spacing cancels it. The exact overlap threshold becomes $(r(b,a)+r(x,y))/2$, which retains more than 99.902% of the calibrated two-height threshold at common width 1,024. For $2{,}520=45\cdot56=42\cdot60$, the thresholds for one height, both calibrated heights and spacing alone are approximately 0.0131512, 0.0152338 and 0.0141925. This example compares candidate decompositions into integers. [Bounded numerical comparisons](../experiments/euler_boundary_frequencies.py)

## What a direct coefficient prefix can see

The principal character at index $k$ equals one when $k$ is coprime to its level and zero otherwise. For any requested prefix length there are two semiprime levels $pq,pr$ whose coefficients agree throughout that prefix but whose first heights differ. Because they share $p$, the prefix can even include a zero caused by that shared prime. For $15{,}857=101\cdot157$ and $16{,}463=101\cdot163$, all coefficients through 156 agree and the first difference is at 157. Their first heights are $H(157)$ and $H(163)$, respectively, and their second heights are identical. Knowing the levels supplies information beyond that isolated prefix. [Prefix collision proof](../PrimeFactors/EulerBoundaryFrequencies.lean) · [Reproducible checks](../experiments/euler_boundary_frequencies.py)
