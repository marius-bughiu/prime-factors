# Why all rational prefix parities leave the sum sign balanced

Fix a positive modulus $T$ divisible by eight and a product residue $r$ that is a unit modulo $T$ and equals one modulo eight. Choose the first factor residue $a$ uniformly from the units modulo $T$. The second residue is then uniquely determined by $b=r/a$. Even after observing every inclusive Jacobi-prefix parity at every numerator $j$ and every positive denominator $d$ for which $2d$ divides $T$, the conditional probability of each of the two answers $a+b\equiv 2,6\pmod 8$ is **exactly one half** in every nonempty observation class. The same count holds if only selected readings were recorded or if several observation classes are pooled. [Exact conditional count](../PrimeFactors/RationalPrefixSignBalance.lean)

For distinct primes $p,q$ in those two residue classes, the reading is the parity of the sum of the Jacobi symbols $(t/pq)$ for $1\le t\le\lfloor jpq/d\rfloor$. A symbol contributes one modulo two precisely when $t$ is coprime to $pq$. Inclusion-exclusion therefore gives the four floor terms

$$
\left\lfloor\frac{jpq}{d}\right\rfloor-
\left\lfloor\frac{jp}{d}\right\rfloor-
\left\lfloor\frac{jq}{d}\right\rfloor+
\left\lfloor\frac jd\right\rfloor\pmod2.
$$

These terms depend only on the two factor residues modulo $2d$. Replacing $(a,b)$ by $(-a,-b)$ preserves the product. If $d$ divides $j$, the two individual factor floor parities stay the same. Otherwise they both flip, so the complete reading stays the same. This holds for every numerator simultaneously, including those beyond one period. All allowed fractions lie on the grid with denominator $T/2$, and the numerator can be reduced modulo $T$ there. [Four-floor identity and reflection](../PrimeFactors/FiniteRationalPrefixAmbiguity.lean) · [Scaling and numerator periodicity](../PrimeFactors/RationalPrefixSignBalance.lean)

On each observation class, negating twice restores the initial pair. This bijection pairs every sum $s$ with $-s$ at every divisor of $T$. In particular, when $r\equiv1\pmod8$, the factors agree modulo eight, so their sum is two or six. Negation exchanges those two answers. For a concrete nonzero reading, $201=3\cdot67$ and $481=37\cdot13$ both give one at $1/20$. Their product residues both equal one modulo 40 and all their allowed readings at that modulus agree. Their factor sums are 70 and 50, with opposite residues modulo eight. [Checked example](../PrimeFactors/RationalPrefixSignBalance.lean)

The probability calculation assigns equal weight to ordered unit-residue pairs. Finite intervals of actual primes can give different weights to a residue pair and its negative. Estimating the frequency there requires a separate prime-count argument. The earlier theorem supplies arbitrarily large prime realizations for each reflected profile. [Actual prime realizations](../PrimeFactors/FiniteRationalPrefixAmbiguity.lean)
