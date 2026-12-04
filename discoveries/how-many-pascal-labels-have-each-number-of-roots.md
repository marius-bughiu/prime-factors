# How many Pascal labels have each number of roots?

Modulo 11 there are 110 pairs of a nonzero public product class and a proposed label. Exactly **40 are impossible**, 51 identify a unique possible factor class, 8 allow two classes, and 11 allow three. If we instead choose a product class and an actual nonzero factor class, the 100 resulting readings give 51 unique, 16 two-way, and 33 three-way outcomes. A three-way label occurs three times in this second count. [Global histogram](../PrimeFactors/PascalReadingGlobalLabels.lean) For the integer product $3{,}239=41\cdot79$, the canonical binomial reading is 2,962 and the larger-prime classes 2, 3 and 9 all fit that reading modulo 11.

For a prime $\ell>3$, set $a=2N\bmod\ell$ and let $x$ range over the nonzero field elements as candidates for the larger prime modulo $\ell$. The doubled binomial label is $R_a(x)=x^2-3x+2-a/x$. The following counts are exact when each of the $\ell(\ell-1)$ pairs $(a,c)$ receives equal weight. [Transfer from the integer binomial](../PrimeFactors/PascalReadingCurve.lean) · [Local counts for a fixed product](which-binomial-readings-the-public-product-rules-out.md)

| Nonzero solutions of $R_a(x)=c$ | Number of pairs $(a,c)$ | Modulo 11 |
| ---: | --- | ---: |
| 0 | $(\ell^2-1)/3$ | 40 |
| 1 | $(\ell-1)^2/2+1$ | 51 |
| 2 | $\ell-3$ | 8 |
| 3 | $(\ell^2-6\ell+11)/6$ | 11 |

Thus the impossible fraction is $(\ell+1)/(3\ell)$. For independently uniform local pairs at distinct primes, the probability of passing every local feasibility check is the product of $(2\ell-1)/(3\ell)$ over the chosen primes. For primes 5 and 11 together, exactly 840 of the 2,200 possible parameter/label pairs modulo 55 pass. At a fixed integer $N$, each $a$ is already determined. An actual measured label also has an actual input. Applying either global fraction to uniformly sampled integer prime factors would require an additional distribution result. [Field counts](../PrimeFactors/PascalReadingGlobalLabels.lean)

## Where the count comes from

For each nonzero $a$, use the projective curve $Y^2+(3X+a)Y=X^3$. Its point count equals three times the number of missing labels, with **one extra point at $a=1$**. In the exceptional fiber the label $c=-1$ has a triple root at $x=1$. The smooth-curve identity by itself misses this correction. [Local identity including the singular parameter](../PrimeFactors/PascalReadingValueSet.lean)

To sum the point counts across all parameters, take field elements $x,y,z$ with $x+y+z=3$ and $xyz\ne0$. At fixed $x\ne0$, one may pick any $y$ except zero and $3-x$. Those exclusions coincide when $x=3$. The triple determines $a=xyz$. Including the three omitted curve points for each nonzero $a$ gives exactly $\ell^2$ points in total. Subtracting the singular correction and dividing by three counts the missing labels. The unique-label count follows from counting the actual inputs that have no distinct companion. The total numbers of labels and inputs then determine the two- and three-root counts. [Point sum and histogram](../PrimeFactors/PascalReadingGlobalLabels.lean) · [Unique-input mean](../PrimeFactors/PascalReadingUniformClass.lean)

These counts describe the ambiguity of a supplied reading. Obtaining the binomial residue from a general full-width product is still required to use it for factor information. A direct enumeration verifies all four frequencies, the projective point total and the singular correction for each of the 29 primes from 5 through 127. Run `python3 -m experiments.pascal_global_labels` to reproduce it. [Bounded check](../experiments/pascal_global_labels.py)
