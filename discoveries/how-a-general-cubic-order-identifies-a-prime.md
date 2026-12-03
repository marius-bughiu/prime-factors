# How the last difference of a cubic reading identifies a prime

For $703=19\cdot37$, take the cubic $F=X^3-X^2+X+2$. Form a table of 15 translated readings starting at zero. The last nonzero forward difference has order 9 and value 323 modulo 703. The gcd of 323 and 703 gives **19**. Even if only the order 9 is supplied, three candidates suffice: 19, 33 and 21. Only 19 divides 703. The table uses public inputs. Computing its entries is the expensive step. [Direct table](../tests/test_cubic_hasse_general_peak.py) · [Candidate formulas](../PrimeFactors/CubicHasseDegreeGapDecoder.lean)

## Which information the order retains

Let $N=pq$ for distinct odd primes of ratio less than two. Fix an integer cubic $F$ whose leading coefficient is a unit modulo $N$. A reading at $t$ is the coefficient of $X^{N-1}$ in $F(X+t)^{(N-1)/2}$. Start at any integer, and take $1+\lfloor(\sqrt{48N+1}-5)/12\rfloor$ consecutive readings. Subtract adjacent entries modulo $N$ to get the next row. Retain the last order $D$ whose first entry is nonzero. A nonzero constant gives $D=0$; if every entry vanishes there is no measured order. Lean proves that $D$ is the larger of the two surviving polynomial degrees in the prime fields. This also covers singular cubics. [Measurement and terminal gcd](../PrimeFactors/CubicHasseGeneralPeak.lean)

Consider the branch over $\mathbb F_q$, and put $h=(p-1)/2$. Its degree comes from the translation polynomial $R(t)=[X^{2h}]F(X+t)^h$ when its multiplier is nonzero. Its last possible index is

$$ C=\min\{h,\ q-1-(2h\bmod q)\}. $$

If $C=h$, the leading coefficient survives. Otherwise every nonzero $R$ has degree **either $C$ or $C-1$**. Both outcomes occur on smooth cubics. At $N=143$ with $F=X^3+X$, the branch over 13 has $C=2$ and degree 1. Its order-1 difference at zero is 55, with gcd 11. [Degree theorem](../PrimeFactors/CubicHasseDegreeGap.lean) · [Sharpness and finite checks](../tests/test_cubic_hasse_degree_gap.py)

Here is why two indices cannot disappear at that endpoint. Below the carry, the binomial multiplying each coefficient of $V=F^h$ is nonzero. If the last surviving index were two or more below $C$, the next two coefficients of $V$ would vanish. The next derivative coefficient would vanish too: either its original coefficient is inside the same gap or its exponent is a multiple of $q$. Comparing coefficients in $FV'=hF'V$ then forces the surviving index of $V$ to equal $3h$ modulo $q$. Its distance below $3h$ is between 1 and $h<q$, a contradiction. [Coefficient proof](../PrimeFactors/CubicHasseDegreeGap.lean)

## Recovering a factor from the order

One candidate is $2D+1$. For each of $g=D,D+1$, an even $g$ can be the gap between the primes and an odd $g$ can be the difference of twice one prime and the other. The corresponding integer candidates are

$$
\left\lfloor\frac{\sqrt{g^2+4N}-g}{2}\right\rfloor \quad(g\text{ even}),\qquad
\left\lfloor\frac{\sqrt{g^2+8N}-g}{2}\right\rfloor \quad(g\text{ odd}).
$$

For every finite measured order, at least one of the resulting three candidates is a prime factor. The model and its coefficients do not enter these expressions. [Product-level recovery](../PrimeFactors/CubicHasseDegreeGapMeasurement.lean)

Keeping the actual top entry often saves the square roots. The prime with smaller local degree divides that entry, and the prime with larger degree does not. When both degrees tie, the degree bounds force $|2q-3p|=1$ for $p<q$. Thus $24N+1=(3p+2q)^2$. For 77 and 247 the two possible signs both occur. Their square roots are 43 and 77 respectively, giving the factor candidates $(s\pm1)/6$ whenever integral. The square test itself needs only $N$. [Tie criterion](../PrimeFactors/CubicHasseDegreeGapMeasurement.lean) · [Examples](../tests/test_cubic_hasse_degree_gap.py)

At 2,048 bits this direct procedure requests over $2^{1022}$ translated values. The proof reduces the work **after** acquiring the order. The cost of learning that order or its top difference cheaply from the full product is open. [Measurement window](which-primes-divide-every-translated-cubic-reading.md)
