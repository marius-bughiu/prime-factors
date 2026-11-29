# What an exact class-number–regulator product reveals

Let $h$ be the ordinary class number of a real quadratic field, and let $\epsilon>1$ generate its units positive in one chosen real embedding. Its norm can have either sign. Suppose we are given the exact real number $C=h\log\epsilon$. At every integer $k\ge1$, one of $2\cosh(C/k)$ and $2\sinh(C/k)$ is an integer exactly when $k$ divides $h$. For $N=pq\equiv1\bmod8$ with distinct odd prime factors, take the field $\mathbb Q(\sqrt{2N})$. Under the stated narrow-genus input, the trace test at $k=4$ succeeds exactly when the common residue of the factors modulo eight differs from three. [Trace proof](../PrimeFactors/RegulatorTraceReading.lean) · [Ordinary class-number branch](../PrimeFactors/RealQuadraticClassFour.lean)

Write $x=\exp(C/k)>1$. When $k\mid h$, $x$ is a unit of the original field. Its conjugate is $1/x$ or $-1/x$, so one of the proposed sums is its integral trace. Conversely, an integral trace makes $x$ a root of $X^2-TX+s$, where $T$ is an integer and $s=\pm1$. All positive powers of $x$ therefore have the form $ax+b$ for integers $a,b$. Its $k$-th power is $\epsilon^h>1$, which is a unit and cannot be an integer. Hence $a\ne0$, and $x=(\epsilon^h-b)/a$ lies in the original field. It is a positive unit there, so $x=\epsilon^j$ and $kj=h$. Lean takes the defining generation property of the fundamental unit as input. [Exact trace and field-membership proofs](../PrimeFactors/RegulatorTraceReading.lean)

## What rounding preserves

For the known field of discriminant $D=8N$, an interval $[L,U]$ containing $C$ still decides $k\mid h$ when its width is less than $\log\epsilon$. Test the positive roots $x>1$ satisfying

$$
T^2-4s=Dv^2,\qquad 2x=T+v\sqrt D,\qquad L\le k\log x\le U,
$$

with integers $T$, $v\ge1$, and $s=\pm1$. Every admitted $x$ is a unit in the specified field. Both $h\log\epsilon$ and $k\log x$ are multiples of the same regulator in that interval. They must coincide. The discriminant alone supplies the sufficient width $U-L<\log(\sqrt D-1)$. The integer coordinates in the proof follow from $\mathcal O_K=\mathbb Z[\sqrt{2N}]$. [Rounded-coordinate test and width proof](../PrimeFactors/RegulatorTraceReading.lean)

Width and evaluation cost differ. Put $a=L/k$ and $b=U/k$. All candidate traces lie between $e^a-e^{-a}$ and $e^b+e^{-a}$. This envelope has width at most $(b-a)e^b+2e^{-a}$. If the first term is at most $1/4$ and $e^{-a}\le1/4$, at most one integer remains. Wider intervals can leave many integers to test. Applying the criterion also requires certified comparisons at the interval endpoints. [Trace envelope and uniqueness](../PrimeFactors/RegulatorTraceReading.lean)

## Two products with the same rounded observation

Both products below are $9\bmod16$. Their ordinary class numbers give opposite answers at $k=4$, while both values of $C$ round to $15.3$. These examples were selected for this comparison. They establish ambiguity for the rounded scalar together with $N\bmod16$. The full discriminant is different in each row. [Exact-rational replay](../experiments/regulator_trace_controls.py) · [Recorded intervals](../benchmarks/regulator-trace-controls.json)

| $N$ | $D$ | Positive fundamental unit | Ordinary $h$ | Certified enclosure of $C$ |
|---|---:|---|---:|---|
| $57=3\cdot19$ | 456 | $1025+96\sqrt{114}$ | 2 | (15.251189668, 15.251189670) |
| $265=5\cdot53$ | 2120 | $23+\sqrt{530}$ | 4 | (15.316454605, 15.316454607) |

For $d=2N$, the replay checks $x^2-dy^2=\pm1$ through $y=96$ and $y=1$, respectively. Every unit $\eta>1$ has positive $y$ and $|\eta-2y\sqrt d|<1$, since their difference is its conjugate. Successive centers differ by $2\sqrt d>2$, so larger $y$ cannot improve the minimum. The replay sums one period of $\chi_D(n)/n$ exactly. The maximum absolute running sums of $\chi_D$ are 8 and 28. By summation by parts the remaining $L(1,\chi_D)$ tails have absolute value at most $8/456$ and $28/2120$. The real class-number formula $h\log\epsilon=\sqrt D\,L(1,\chi_D)/2$ then bounds the two integers $h$. Rational square-root bounds and a twelve-term logarithm series with geometric tail give the displayed intervals. [Bradley, Özlük and Snyder, class-number formula](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/0281428A50D346C43649541C8232ADC3/S000497270002030Xa.pdf/on_a_class_number_formula_for_real_quadratic_number_fields.pdf)

Run the following command to compare the replay with the checked receipt.

~~~sh
python3 experiments/regulator_trace_controls.py | diff - benchmarks/regulator-trace-controls.json
~~~

## The size of the explicit trace

Suppose $2^{2047}\le N<2^{2048}$ is odd and squarefree. Then $2N$ is squarefree and two modulo four, so $D=8N$ is a positive fundamental discriminant and $\chi_D$ is primitive of conductor exactly $D$. In particular $2^{2050}\le D<2^{2051}$, above the $10^{10}$ threshold of Lamzouri, Li and Soundararajan's Theorem 1.5. Under Dirichlet GRH their reciprocal bound gives $L(1,\chi_D)>1/20$ throughout this interval. The class-number formula yields $C>2^{1025}/40$. A successful fourth-root trace is greater than $2^{2^{1018}}$, so its ordinary binary expansion takes more than $2^{1018}$ bits. Lean takes the published explicit inequality and the class-number formula as separate hypotheses and checks the numerical deductions. This cost applies to writing the integer trace. The cost of other representations or other ways to read the class number remains open. [Lamzouri, Li and Soundararajan, Theorem 1.5](https://arxiv.org/pdf/1309.3595#page=3) · [Full-size bound](../PrimeFactors/RegulatorTraceReading.lean)
