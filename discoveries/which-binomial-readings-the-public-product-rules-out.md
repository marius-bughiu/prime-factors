# Which binomial readings does the public product rule out?

At $N=4{,}187$, the product alone rules out 5 of the 19 possible binomial residues modulo 19. Modulo 31, it rules out 12 of the 31. The choice of modulus affects a different question as well. If the actual reading is supplied, how often does it identify a **single** possible residue for the larger prime? On this input the reading modulo 19 gives one candidate; the reading modulo 31 gives three. [Exact count](../PrimeFactors/PascalReadingValueSet.lean) · [Local uniqueness](../PrimeFactors/PascalReadingCurve.lean)

## A curve determined before taking the reading

Let $N=pq$ for distinct odd primes $p<q<2p$, and let $C=\binom{N-1}{2\lfloor\sqrt N\rfloor}\bmod N$. Fix a prime $\ell>3$ coprime to $N$. Put $a=2N\bmod\ell$. For each nonzero value $x$ for $q\bmod\ell$, the doubled reading $2C\bmod\ell$ would be

$$R_a(x)=x^2-3x+2-a/x.$$

Two distinct inputs $x,y$ give the same reading exactly when $xy(3-x-y)=a$. Set $X=-a/x$ and $Y=-Xy$. The pairs correspond to points on the public curve

$$E_a:\qquad Y^2+(3X+a)Y=X^3.$$

Its discriminant is $27a^3(1-a)$. For $a\ne1$ the curve is smooth. Two points with $X=0$ and the point at infinity complete the count. Write $e$ for the number of its points over the field of $\ell$ elements. Lean verifies the change of coordinates, discriminant and counts. [Curve and factor identity](../PrimeFactors/PascalReadingCurve.lean)

## What the point count measures

**Exactly $e/3$ binomial labels are impossible** when every nonzero factor class is allowed. Triples of distinct inputs producing the same label contribute six companion points to the affine count. A double and a simple root contribute three. A single input contributes zero. Summing these contributions across the field yields the identity. Multiplication by two permutes the field, so the count applies equally to $C$ and $2C$. [Value-set proof](../PrimeFactors/PascalReadingValueSet.lean)

Let $U$ count the nonzero factor classes identified uniquely by their reading, and let $Z$ count the nonzero roots of $x(x-3)^2=4a$ at which the two companions coincide. Then $2U+Z+e=2\ell+1$ and $Z\le3$. The classical Hasse bound places $e$ within $2\sqrt\ell$ of $\ell+1$. Thus roughly one third of the labels are impossible, and roughly half of uniformly sampled nonzero factor classes can be read uniquely. Lean proves the two exact point-count identities and their arithmetic consequences given a Hasse interval. These fractions describe field classes. Frequencies among integer prime pairs require a sampling model. [Lean interval transfer](../PrimeFactors/PascalReadingValueSet.lean) · [Hasse’s theorem and proof, Theorem 8.3](https://math.mit.edu/classes/18.783/2019/LectureNotes8.pdf#page=1)

## Choosing a modulus from the product alone

The bounded experiment enumerated every balanced prime pair with $31<p\le251$ and $p<q<2p$, giving 1,027 products. Before looking at $C$ it chose the prime among 17, 19, 23, 29 and 31 with the largest exact fraction $U/(\ell-1)$, breaking ties in favor of the larger prime. Each small field was counted by enumeration, including the singular case $a=1$. The experiment then computed the original binomial and checked the number of matching residues.

| Modulus used for the reading | 17 | 19 | 23 | 29 | 31 | Product-dependent choice |
|---|---:|---:|---:|---:|---:|---:|
| Products giving one factor residue | 520 | 509 | 522 | 515 | 504 | **633** |

For $4{,}187=53\cdot79$, the chosen modulus is 19 and $C=2{,}950$. The doubled reading is 10 modulo both 19 and 31. It identifies $79\bmod19=3$ uniquely modulo 19. Three candidates remain modulo 31. Jointly the five local filters leave 904,400 of 6,678,671 possible binomial labels by the Chinese remainder theorem. Every nonzero local factor class already produces an allowed label. The filter can discard candidate **readings** or help choose a reading to obtain. The unresolved cost is measuring $C\bmod\ell$ from a large product. [Reproduce the counts, point comparisons and selection](../experiments/pascal_reading_curve.py)
