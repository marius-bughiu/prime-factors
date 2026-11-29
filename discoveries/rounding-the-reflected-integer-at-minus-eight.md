# How many digits at nine recover the integer at minus eight?

Take a 2,048-bit product $N=pq\equiv1\pmod8$ of distinct odd primes. In the two fields with discriminants $-4N$ and $-8N$, suppose we approximate the quadratic Dirichlet $L$-value at 9. **Absolute error at most $2^{-17419}$ in the first field, or $2^{-17427}$ in the second, suffices to recover the exact value at $-8$ by rounding.** These bounds apply when the public scaling factor is evaluated exactly. [Rounding and numerical error proofs](../PrimeFactors/ReflectedIntegerPrecision.lean)

Write $d=4N$ or $8N$ and $S=315d^{17/2}/(2\pi^9)$. The functional equation gives $L(-8)=S L(9)$. The classical generalized Bernoulli integrality theorem applies to these negative fundamental discriminants, so $L(-8)$ is an ordinary integer. The finite quarter-period formula also proves integrality for these moments. [Quarter-period proof](quarter-periods-at-minus-eight.md)

The Lean rounding theorem takes integrality and the primitive-character realization with root number $+1$ as explicit inputs. It uses no hypothesis about the locations of zeros. [Reflection and its hypotheses](what-reflection-preserves-at-minus-eight.md) · [Szmidt, Urbanowicz and Zagier, page 273](https://people.mpim-bonn.mpg.de/zagier/files/acta/71-3/fulltext.pdf)

If the only available constraint is that $L(-8)$ is an integer, neighboring integer labels correspond to normalized readings $1/S$ apart. The midpoint is exactly $1/(2S)$ from both. The table brackets this half-spacing for every full-width input. At a fixed conductor the actual $L$-value is unique. The midpoint illustrates the limit of using integrality alone. Additional arithmetic constraints, including class-number congruences, can restrict the possible labels further. [Half-spacing and midpoint proofs](../PrimeFactors/ReflectedIntegerPrecision.lean)

| Conductor | Strict interval for the half-spacing | Sufficient absolute error in $L(9)$ |
| --- | --- | --- |
| $4N$ | $2^{-17419}<1/(2S)<2^{-17409}$ | $2^{-17419}$ |
| $8N$ | $2^{-17427}<1/(2S)<2^{-17418}$ | $2^{-17427}$ |

A numerical implementation also needs a bound for its approximation to $S$. If $x$ estimates $L(9)$ and $S'$ estimates $S$, rounding $S'x$ succeeds whenever $S|x-L(9)|+|S'-S|\,|x|<1/2$. Any further rounding of the multiplication must fit inside the remaining error budget. [Combined error budget](../PrimeFactors/ReflectedIntegerPrecision.lean)

## What a direct series certificate costs

The first $B$ terms of $\sum_{n\ge1}\chi(n)/n^9$ have absolute truncation error at most $1/(8B^8)$, from summing the bound $1/n^9$ on the omitted terms. This particular certificate suffices when $S<4B^8$. The table counts the largest index reached by the literal partial sum. Even indices have coefficient zero and can be skipped. Both lower thresholds already exceed an entire character period. Methods using cancellation, periodicity or the finite Bernoulli formula have different costs. [Series, rounding and cutoff proofs](../PrimeFactors/ReflectedIntegerPrecision.lean)

| Conductor | Necessary for this bound to certify rounding | A cutoff that suffices |
| --- | --- | --- |
| $4N$ | $B>2^{2175}$ | $2^{2177}$ |
| $8N$ | $B>2^{2176}$ | $2^{2178}$ |

At $N=33=3\cdot11$, the same test first succeeds at $B=79$ for $d=132$ and $B=164$ for $d=264$. Lean checks these two minimal cutoffs. The corresponding exact integers are $5{,}595{,}126{,}468{,}736{,}708$ and $2{,}025{,}654{,}230{,}869{,}749{,}320$. They can be reproduced by calling the existing PARI/GP function with $N=33$ and conductor factors 4 and 8. The congruences of those integers may be read directly once they are known. The project has no classical algorithm that obtains the low bits in time polynomial in the binary length of $N$. [Small cutoff proof](../PrimeFactors/ReflectedIntegerPrecision.lean) · [Exact Bernoulli evaluator](../experiments/reflected_quadratic_values.gp)
