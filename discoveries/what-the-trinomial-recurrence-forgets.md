# What the trinomial recurrence forgets

A translated cubic coefficient can give different answers at the two prime factors of a public product \(N=pq\). One particularly simple choice translates \(X^3-1\) by 1. Its value has a short arithmetic recurrence. Lean proves exactly how much that recurrence determines when we carry out its equations modulo \(N\). At every mixed pair \(p\equiv2,\ q\equiv1\pmod3\) of odd primes, **all \(q\) multiples of \(p\) modulo \(N\) remain possible**, even after supplying a long initial segment of the true sequence. The genuine coefficient is one specific member of that set. On the example \(191\cdot337\), it is zero. [Exact range theorem](../PrimeFactors/CubicHasseTrinomialMixed.lean) · [Checked example](../PrimeFactors/CubicHasseTrinomialControl.lean)

## A single scalar sequence

Write \(h=(N-1)/2\). The coefficient we want is the coefficient of \(X^{2h}\) in \(((X+1)^3-1)^h\). Factoring out \(X^h\) leaves the classical generalized central trinomial coefficient
\[
 T_h=[X^h](X^2+3X+3)^h,\qquad
 \sum_{n\ge0}T_n z^n=(1-6z-3z^2)^{-1/2}.
\]
The square root has constant term 1. Over the rationals the quadratic inside it has two distinct roots. Over an odd prime field of characteristic greater than 3 they remain distinct in the splitting field. Lean proves the generating-function identity as an equality of formal power series over the rationals. The sequence starts \(1,3,15,81,459\). [Trinomial specialization](../PrimeFactors/CubicHasseTrinomial.lean) · [Formal series proof](../PrimeFactors/CubicHasseTrinomialSeries.lean) · [Sun, *Congruences involving generalized central trinomial coefficients*](https://arxiv.org/abs/1008.3887)

Changing the translation to a unit \(t\) and the cubic to \(X^3-t^3\) multiplies the answer by \(t^h\). Thus every member of this family vanishes at exactly the same prime factors. Varying the cubic constant independently of the translation can produce different answers, as the earlier reciprocal-polynomial identity shows. [Unit-root scaling](../PrimeFactors/CubicHasseTrinomial.lean) · [Independent unit twists](../PrimeFactors/CubicHasseUnitTwists.lean)

## Where the division loses information

Over the integers, \(T_0=1,\ T_1=3\) and
\[
 (n+1)T_{n+1}=3(2n+1)T_n+3nT_{n-1}\qquad(n\ge1).
\]
At \(n=0\) the last term is zero and the equation reads \(T_1=3T_0\). Over \(\mathbb F_\ell\), every sequence \(u\) satisfying all these equations has the form
\[
 u_{\ell m+j}=c_m T_j,\qquad 0\le j<\ell.
\]
Every choice of the constants \(c_m\) works. Within one block the next multiplier \(j+1\) is invertible. At its last equation the coefficient of the next unknown is zero. At the first equation of the next block the coefficient of the previous value is zero. Together these two boundary equations allow one new independent field element per block. Normalizing \(u_0=1\) fixes \(c_0\). [Prime-field classification](../PrimeFactors/CubicHasseTrinomialBlocks.lean)

For a mixed product put \(a=(p-1)/2,\ b=(q-1)/2\). The target index satisfies \(h=a+pb=b+qa\). The half-template satisfies \(T_a=0\bmod p\) and \(T_b\ne0\bmod q\). Consequently every solution has \(u_h=0\bmod p\), while \(u_h\bmod q\) is the invertible multiple \(T_b\,u_{qa}\). The Chinese remainder theorem realizes all \(q\) resulting values while preserving **every true value at indices \(0,\ldots,qa-1\) modulo the whole product**. Supplying the next anchor \(u_{qa}\bmod q\) fixes the target. Here \(p,q\) describe the proof and the position of that anchor. They are unknown for the intended input. The polynomial coefficient definition supplies extra structure beyond the recurrence and singles out the actual integer sequence. [Composite range and anchor equivalence](../PrimeFactors/CubicHasseTrinomialMixed.lean)

## A mixed product where the true answer vanishes

At \(N=64{,}367=191\cdot337\) the index is \(h=32{,}183=337\cdot95+168\).

| Integer coefficient | Modulo 191 | Modulo 337 |
| --- | ---: | ---: |
| \(T_{95}\) | 0 | 0 |
| \(T_{168}\) | 183 | 303 |
| \(T_{32,183}\) | 0 | 0 |

The genuine product congruence gives \(T_{32,183}\equiv T_{95}T_{168}\pmod{64,367}\). Its gcd with \(N\) is the whole product. Even with the first 32,015 true entries in hand, the recurrence over \(\mathbb F_{337}\) permits all 337 residues at the target. Lean checks the small coefficients using exact integer division. A separate bounded test computes the full 86,643-bit integer and reduces it directly. It also enumerates every allowed continuation on smaller moduli. [Lean control](../PrimeFactors/CubicHasseTrinomialControl.lean) · [Independent tests](../tests/test_cubic_hasse_trinomial.py)

## What it costs to evaluate

The positive trinomial sum has \(\lfloor h/2\rfloor+1\) terms, obtained by selecting \(k\) quadratic terms, \(k\) constants and \(h-2k\) linear terms. The \(k\)-th summand is \(\binom h{2k}\binom{2k}k 3^{h-k}\). Expanding the original translated cubic by its cubic powers takes \((N+1)/6\) signed terms when \(N\equiv5\bmod6\). The example has 16,092 positive trinomial terms versus 10,728 signed cubic terms. The ordinary integer recurrence uses only two previous entries, but materializing \(T_h\) needs at least \(\lfloor h\log_2 3\rfloor+1\) bits from the \(k=0\) term alone. These counts apply to the displayed evaluations. The modular theorem rules out obtaining a unique answer from their reduced recurrence equations alone. Whether a different representation computes the single residue cheaply remains open here. [Magnitude bound](../PrimeFactors/CubicHasseTrinomial.lean) · [Original expansion length](../PrimeFactors/CubicHasseSextic.lean)
