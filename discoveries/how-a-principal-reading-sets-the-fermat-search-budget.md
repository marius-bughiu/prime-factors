# How a principal reading sets the Fermat search budget

One real number could place a short interval of Fermat midpoint checks anywhere in the balanced search range. For a 2,048-bit product, an absolute measurement error below $B\,2^{-1039}$ guarantees at most $B$ candidate checks. For example, 1,024 checks allow an error below $2^{-1029}$. The outstanding cost is obtaining the measurement from the product. [Lean proof](../PrimeFactors/PrincipalMidpointPrecision.lean)

## Why nearly equal primes are covered

Let $N=pq$ with distinct odd primes $p<q\le2p$, and put $r=\sqrt N$, $x=\tfrac12\log(q/p)$, and $t=2\pi/\log N$. Write $L_N$ for the L-function of the principal character modulo $N$. The product determines the ordinate $t$ and the function $L_N$. The two Euler factors and the Fermat midpoint give

$$
F=\operatorname{Re}\frac{L_N(it)}{\zeta(it)}=2+2\cos(tx),
\qquad
A=(p+q)/2=r\cosh x.
$$

At this ordinate the public dephasing in the earlier boundary proof is minus one. Its nonvanishing result makes the quotient well defined. Neither the ordinate nor the character requires a prime selector or a hypothesis on zeros in the critical strip. [Earlier boundary proof](../PrimeFactors/DivisorSignal.lean) · [Mathlib's principal Euler factors](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean)

Both $F$ and $A$ have zero first derivative in $x$ at equal factors. The ratio of their changes has a finite, nonzero limit there. With $D=\log(2)/2$, any two log half-gaps in $[0,D]$ satisfy

$$
\frac{2t\sin(tD)}{r\sinh D}\,|\Delta A|
\;\le\; |\Delta F| \;\le\;
\frac{2t^2}{r}\,|\Delta A|.
$$

The result holds for $0<t$ and $tD\le\pi$. Concavity of sine and convexity of hyperbolic sine bound $\sin(tx)/\sinh x$ between $\sin(tD)/\sinh D$ and $t$. Integrating gives the displayed bounds. At the full-width ordinate, the lower coefficient is at least 98% of the upper coefficient. The conclusion covers nearly equal primes directly, with zero preliminary Fermat checks. The project's earlier fixed height $t=1$ proof recovers the sum at error $1/(8\sqrt N)$. The opposite-sign character at the public ordinate recovers the gap with error $2^{-1033}$. [Earlier fixed-height decoder](reading-the-boundary.md) · [Opposite-sign result](reading-a-factor-gap-at-one-public-frequency.md)

## A finite list from a noisy reading

For an estimate $f$ of $F$, first clip $(f-2)/2$ to the interval $[\cos(tD),1]$. Applying $\arccos$, dividing by $t$, and taking the hyperbolic cosine gives an estimate of $A/r$. The midpoint's parity is known since $A\equiv(N+1)/2\pmod2$. The public decoder centers an interval on the estimate of $A$ and lists $B$ consecutive integers of the correct parity. It includes the true midpoint whenever

$$
|f-F|<\frac{49}{25}\frac{B\,t^2}{\sqrt N}.
$$

Testing $A^2-N$ for a square recovers the two factors. Each doubling of the square-test budget buys one bit of absolute measurement error. Preliminary Fermat checks can still finish a close input before paying for the measurement. When they fail, this decoder places the checks using the measurement. [Coverage, list size and full-width threshold](../PrimeFactors/PrincipalMidpointPrecision.lean)

The tradeoff is sharp to within a factor of $50/49$ in the continuous measurement model. Choose any $B+1$ consecutive midpoint labels with the same parity inside the balanced interval, including labels beyond a preliminary search. Each label occurs for some real log half-gap. Lean constructs one transcript that agrees with all of them to error $2B\,t^2/\sqrt N$. To turn such a label into a genuine factorization also requires an integer square discriminant. This last result quantifies ambiguity in the measured real value alone. [Midpoint ambiguity theorem](../PrimeFactors/PrincipalMidpointPrecision.lean)

## Small measurements and the acquisition cost

The ordinary product $76{,}217=199\cdot383$ has midpoint 291. Starting at $\lceil\sqrt N\rceil=277$, Fermat takes 15 square tests, or eight with the public parity. A direct, product-only evaluation over all 76,216 positive residue indices estimates the quotient as $3.96661308707$. It sums 75,636 nonzero Hurwitz zeta terms in the numerator. The residue scan itself encounters a proper gcd at 199. [Classical finite Hurwitz representation](https://dlmf.nist.gov/25.15.E3) · [Bounded experiment](../experiments/principal_midpoint_precision.py)

| Square-test budget | Fractional bits retained | Measured value after rounding | Candidate midpoints | Successful test |
|---:|---:|---:|---|---:|
| 1 | 9 | 3.966796875 | 291 | 1 |
| 2 | 8 | 3.96484375 | 291, 293 | 1 |
| 4 | 7 | 3.96875 | 287, 289, 291, 293 | 3 |
| 8 | 6 | 3.96875 | 283 through 297, odd | 5 |

The small controls use the exact $t\sin(tD)/\sinh D$ coefficient for their widths. Run `python3 -m experiments.principal_midpoint_precision` to reproduce both products using Python's standard library. The numerical L-values use floating point. The Lean precision theorem assumes an absolute error bound on the supplied reading. At full width this direct evaluator would inspect $N-1$ indices. A practical full-width measurement with the required error remains open.
