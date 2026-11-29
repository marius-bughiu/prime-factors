# One pair of L-value estimates gives two different correct answers

The products $44{,}502{,}761=5503\cdot8087$ and $44{,}544{,}809=6571\cdot6779$ both equal 41 modulo 64 and differ by less than 0.095%. All four primes have thirteen bits. The same numerical estimates for two quadratic $L$-values, **2.0137 and 0.5673**, suffice for both products. After rescaling by the known product, they give opposite decisions about whether 2 has a square root. [Lean bounds and rounding](../PrimeFactors/KnownMagnitudeLValues.lean)

| Product $N$ | Ordinary $h(-4N)$ | Ordinary $h(-8N)$ | Exact first-eighth sum $E$ | Is 2 a square modulo $N$? |
| --- | ---: | ---: | ---: | --- |
| 44,502,761 | 8,552 | 3,408 | 2,990 | Yes |
| 44,544,809 | 8,556 | 3,408 | 2,991 | No |

The first pair of primes both equal 7 modulo 8 and the second pair both equal 3. The supplementary reciprocity law gives the indicated square decisions. PARI/GP 2.19.1 independently certified all four ordinary class numbers using `bnfcertify` on the output of `bnfinit(f,1)`. The short script checks just these four fields. [Reproducible PARI certificates](../experiments/known_magnitude_class_numbers.gp) · [PARI number-field functions](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html#bnfcertify)

## How accurate the two estimates need to be

Write $L_4=L(1,\chi_{-4N})$ and $L_8=L(1,\chi_{-8N})$. For these negative fundamental discriminants, Dirichlet’s formula gives $L_4=\pi h(-4N)/(2\sqrt N)$ and $L_8=\pi h(-8N)/(2\sqrt{2N})$. The finite character identity gives $h(-4N)+h(-8N)=4E$. Thus multiply $L_4+\sqrt2 L_8$ by $\sqrt N/(2\pi)$ to recover $E$. Lean states the two formulas at one and the two finite-period formulas as explicit premises for its theorem about actual fields. Their use requires no zero-location estimates. [Dirichlet class-number formula, Sutherland (10.1)](https://math.mit.edu/~drew/sutherland-phd.pdf) · [Finite character identity](../PrimeFactors/EighthClassNumberTransform.lean)

With absolute errors $\delta_4,\delta_8$, nearest-integer rounding recovers the whole sum when $\sqrt N(\delta_4+\sqrt2\,\delta_8)<\pi$. At exactly half a step, two consecutive hypothetical integer values of $E$ are equidistant. Consequently a uniform error strictly below $\pi/((1+\sqrt2)\sqrt N)$ on each input always suffices. If the separate divisibilities $4\mid h(-4N)$ and $4\mid h(-8N)$ are available, round each class number to a multiple of four and then add. The two individual tolerances become $\pi/\sqrt N$ and $\pi/\sqrt{2N}$ respectively. For every $N<2^{2048}$ the common absolute errors $2^{-1024}$ in the first method and $2^{-1023}$ in the second meet the strict bounds. These guarantees quantify the required accuracy of a supplied approximation. [Rounding and midpoint proofs](../PrimeFactors/KnownMagnitudeLValues.lean) · [Divisibility under the stated genus input](../PrimeFactors/QuadraticClassEight.lean)

For the two products in the table, both $L_4$ values lie between 2.01368 and 2.01370. The $L_8$ values lie in $(0.56742,0.56744)$ and $(0.56716,0.56717)$ respectively. The shared estimates have error at most 0.00014 per coordinate. Lean derives these strict intervals using rational bounds on $\pi$ and squared integer inequalities. The approximate sums after rescaling are 2989.811 and 2991.223. This example uses the public magnitudes and the certified field data. It gives no full-size estimator of either $L$-value. [Exact rational enclosures](../PrimeFactors/KnownMagnitudeLValues.lean) · [Cost of a smoothed evaluator](rounding-a-smoothed-class-number-reading.md)

## An exact separation from integrality

For odd inputs $N,M$ with opposite excess parity, set $W_N=L_4(N)+\sqrt2 L_8(N)$ and likewise for $M$. Then $W_N=2\pi E_N/\sqrt N$, and $E_N^2M-E_M^2N$ is an odd integer. In particular

$$
NM\,|W_N^2-W_M^2|\ge 4\pi^2.
$$

Exact equality of the combined readings is impossible. The lower bound gets weaker with the product sizes, and overlapping finite-precision intervals can still allow different correct rounded outputs after each public rescaling. The estimates for the entire right half-plane $\operatorname{Re}(s)\ge 8$ address observations in a different region. [Integrality proof](../PrimeFactors/KnownMagnitudeLValues.lean) · [Uniform right-half-plane comparison](how-closely-quadratic-l-functions-can-agree.md)
