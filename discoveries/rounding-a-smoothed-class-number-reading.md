# Rounding a smoothed class-number reading

For a product $N=pq$ of distinct odd primes with $N\equiv1\pmod8$, the signed sum of the first $\lfloor N/8\rfloor$ Jacobi symbols measures whether $2$ has a square root modulo $N$. An even sum gives yes and an odd sum gives no. The **whole signed sum** can be recovered by rounding a weighted sum of at most $21.1365\sqrt N$ odd Jacobi symbols at 2,048 bits. At that size the count still exceeds $2^{1027}$. [First-eighth identity](../PrimeFactors/JacobiEighthParity.lean) · [Cutoff and rounding proof](../PrimeFactors/SmoothedClassNumberTail.lean)

## What goes into the finite sum

Write $h_4$ and $h_8$ for the ordinary class numbers of the imaginary quadratic fields of discriminants $-4N$ and $-8N$. The finite Dirichlet class-number formulas give $h_4+h_8=4E$, where $E$ is the signed first-eighth sum. Cohen gives a second expression for each individual class number. For its positive conductor $d$, the $n$th term is the quadratic character times

$$
 K_d(n)=\operatorname{erfc}\!\left(n\sqrt{\pi/d}\right)
       +\frac{\sqrt d}{\pi n}\exp(-\pi n^2/d).
$$

This is the convergent expansion from the functional equation for an odd primitive quadratic character. It also follows by evaluating the approximate functional equation at $s=1$ with symmetric splitting and multiplying by $\sqrt d/\pi$. Both characters vanish on even inputs. At odd $n$ they use the same Jacobi symbol $(n/N)$ times a sign determined by $n$ modulo four or eight. The Lean theorem takes the two classical smoothed formulas and the two finite Dirichlet formulas as explicit premises for the ordinary fields. The tail and rounding inequalities are kernel-checked. These classical formulas require no zero-location assumption. [Cohen, §3.1, equation (1)](https://www.numdam.org/item/JTNB_1989__1_1_117_0.pdf#page=7) · [Johansson, equation (2)](https://arxiv.org/pdf/2110.10583#page=1) · [Finite transform](../PrimeFactors/EighthClassNumberTransform.lean)

## How far to sum

Retain the positive odd indices $1,3,\ldots,2K-1$. For any $X>0$ with $X+1\le 2K$, the absolute tail for one conductor is at most

$$
 B(d,X)=\frac{d^{3/2}}{2\pi^2 X^2}\exp(-\pi X^2/d).
$$

The tangent inequality $t^2\ge2zt-z^2$ in the defining Gaussian integral gives $\operatorname{erfc}(z)\le e^{-z^2}/(\sqrt\pi z)$. Each kernel is therefore bounded by twice its exponential term. Omitted index $j$ is at least $X+2(j+1)$, counting from $j=0$. Its squared exponent contributes a further factor $e^{-v(j+1)}$ with $v=4\pi X/d$. Summing those factors gives $1/(e^v-1)\le 1/v$. This bound allows every omitted sign to point in the same direction. [Gaussian bound and odd-index tail](../PrimeFactors/SmoothedClassNumberTail.lean)

At $2^{2047}\le N<2^{2048}$ the evaluator uses the integer cutoff

$$
 K=\left\lfloor\frac{42273\lfloor\sqrt N\rfloor}{2000}\right\rfloor.
$$

With $X=42.27299\sqrt N$, Lean proves $X+1\le2K\le42.273\sqrt N$ and $B(4N,X)+B(8N,X)<1.99$. For numerical work, each **combined signed term** may have certified absolute error at most $2^{-1036}$, including uncertainty in its two kernel evaluations. The accumulated sum may introduce a further absolute error of $1/256$. If the reported result is $S$, then $\lfloor(S+2)/4\rfloor=E$. The error requirements concern absolute term enclosures and include rounding the inputs to the special functions. [Numerical error budget](../PrimeFactors/SmoothedClassNumberTail.lean)

## Four interval checks

The replay encloses $\pi$ and the square roots by rationals. It bounds the exponential and its integral on $[0,1]$ between consecutive Taylor sums, rounds each contribution outwards, and adds both rigorous tail bounds. The smaller cutoffs below suffice for these inputs. Each interval contains exactly one multiple of four. The direct Jacobi prefix gives the same result in all four cases. [Exact-rational replay](../experiments/smoothed_class_number_intervals.py)

| $N$ | Odd indices | Enclosure of $h_4+h_8$ | First-eighth sum |
|---:|---:|---:|---:|
| 65 | 12 | [11.960, 12.055] | 3 |
| 145 | 17 | [27.908, 28.105] | 7 |
| 33,673 | 257 | [374.713, 377.256] | 94 |
| 37,001 | 270 | [450.681, 453.297] | 113 |

For the **yes-or-no result alone**, a simpler comparison is the equation $x^2+N=2y^2$. A short relation to a modular square root has norm divisible by $N$. For a nonsquare $N$ its absolute coordinates are at most $\lfloor\sqrt N\rfloor$, so the norm lies strictly between $-2N$ and $N$. The irrationality of $\sqrt2$ excludes zero, leaving $-N$. Conversely, a representation at squarefree $N$ gives a modular root. When $N\equiv1\pmod8$, $x$ and $y$ are odd. Scanning odd $y$ from $\sqrt{N/2}$ through $\sqrt N$ therefore takes about $0.14645\sqrt N$ integer square tests. This comparison counts operations of different kinds. The norm scan returns a bit, while the smoothed sum also returns the signed excess $E$. [Short-relation and squarefree-converse proofs](../PrimeFactors/ShortQuadraticRepresentatives.lean) · [Related checked norm reduction on the seven-modulo-eight branch](../PrimeFactors/PositiveTwoNormDecision.lean)
