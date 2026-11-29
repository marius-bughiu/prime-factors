# What the quadratic L-function preserves at minus eight

For a product $N$ of distinct odd primes with $N\equiv1\pmod8$, consider the two quadratic characters belonging to the fundamental discriminants $-4N$ and $-8N$. Their values at $s=-7$ both vanish. At $s=-8$ they are nonzero integers. Integrality for these fundamental discriminants follows from the denominator theorem on page 273. [Szmidt, Urbanowicz and Zagier](https://people.mpim-bonn.mpg.de/zagier/files/acta/71-3/fulltext.pdf) **Dividing each value by a factor determined by its public conductor gives exactly its value at $s=9$.** This distinction matters when reporting an error in absolute units. [Functional equation, nonvanishing and trivial zero](../PrimeFactors/ReflectedQuadraticLValues.lean)

Write $d=4N$ or $8N$ for the positive conductor. The exact identity is

$$
\frac{2\pi^9}{315\,d^{17/2}}L(-8,\chi_{-d})=L(9,\chi_{-d}).
$$

The right-half-plane result supplies large families whose coefficients agree with the appropriate $N=1$ reference through 4096. At 9 the remaining absolute difference is at most $2/(8\cdot4096^8)=2^{-98}$. The same radius holds at $-8$ after the displayed normalization. In the original units its radius is $315\,d^{17/2}2^{-98}/(2\pi^9)$. The earlier population estimate gives more than $2^{1030}$ balanced full-width products for each common prime residue modulo eight, under the stated published prime-progression estimate. The analytic comparison for a member uses the coefficient agreement. [Bounds on the reflected reading](../PrimeFactors/ReflectedQuadraticLValues.lean) · [Prime population and existing half-plane comparison](how-closely-quadratic-l-functions-can-agree.md)

## Two exact examples

The product $161=7\cdot23$ admits a square root of 2. The product $209=11\cdot19$ does not. For each branch the raw value at 209 is **more than nine times** the raw value at 161. After the corresponding normalization, the ratio lies strictly between 1 and $1+1/39{,}000{,}000$. The error here is relative, while the full-size bound above is absolute. [Exact integer ratio checks](../PrimeFactors/ReflectedQuadraticLValues.lean)

| $N$ | $L(-8,\chi_{-4N})$ | $L(-8,\chi_{-8N})$ |
| --- | ---: | ---: |
| 161 | 3,967,197,886,791,200,034,960 | 1,436,131,649,170,876,935,298,696 |
| 209 | 36,450,824,833,902,398,656,980 | 13,195,253,854,357,976,993,707,336 |

The PARI/GP reproducer checks that all four discriminants are fundamental. It evaluates $-d^8\sum_{a=1}^d\chi_{-d}(a)B_9(a/d)/9$ using exact rational arithmetic. The standard negative-integer formula identifies this finite sum with the ordinary $L$-value. Lean proves that squaring the normalization gives a factor proportional to $d^{17}$ and verifies the bounds on the four displayed integers by cross multiplication. [Reproduce the four rational values](../experiments/reflected_quadratic_values.gp) · [Finite polynomial used for the Bernoulli moments](../PrimeFactors/NegativeEightMoments.lean) · [Generalized Bernoulli formula, equations (1)–(2)](https://people.mpim-bonn.mpg.de/zagier/files/acta/71-3/fulltext.pdf)

## Which analytic inputs enter

Mathlib proves the completed functional equation for a primitive Dirichlet character. An odd character has Archimedean factor $\Gamma_{\mathbb R}(s+1)$, where $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$. Its ratio at $s=9,-8$ is $\Gamma_{\mathbb R}(10)/\Gamma_{\mathbb R}(-7)=315/(2\pi^9)$. The conductor power from the completed functional equation is $d^{9-1/2}$. The primitive quadratic Gauss sum of negative fundamental discriminant is $i\sqrt d$, giving root number $+1$. Lean explicitly assumes the primitive fundamental-discriminant realization with the stated Jacobi values and its Gauss-sum sign. From these it proves oddness, self-duality, the Gamma ratio and the reflection formula. No zero-location hypothesis enters. [Mathlib functional equation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/DirichletContinuation.html#DirichletCharacter.IsPrimitive.completedLFunction_one_sub) · [Montgomery and Vaughan, §9.3](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/13.0_pp_282_325_Primitive_characters_and_Gauss_sums.pdf)

The project stores both coefficient sequences as characters at the common level $8N$. For the first character that level doubles the primitive conductor and introduces no new prime divisor. The natural-number coefficients agree, and Lean identifies the two analytic continuations away from their possible pole by the identity theorem. The conductor power in the first branch consequently uses $4N$. A precision claim about these normalized real readings permits substantial changes to the raw exact rational values, including the changes in the table. [Change of level and analytic continuation](../PrimeFactors/ReflectedQuadraticLValues.lean)
