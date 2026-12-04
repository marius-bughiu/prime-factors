# What the Gaussian character at level four times the product reveals

For any two distinct odd primes $p<q$ with product $N$, a particular ratio of Dirichlet L-values contains their exact sum or difference. Lean checks the identity unconditionally. The difficulty is extracting the ratio accurately from $N$. The direct Euler product sees its first nontrivial correction at $p$ itself. Rounding before that point succeeds exactly at prime gaps two and six, both already handled by Fermat's first midpoint. [Analytic identity, precision and cutoff classification](../PrimeFactors/GaussianConductorReading.lean)

## The exact information

Let $\chi_4$ be the nonprincipal character modulo four, with values $+1$ at $1\bmod4$, $-1$ at $3\bmod4$, and zero on even integers. Its induced character $\chi_{4N}$ has level $4N$ and the same primitive conductor four. Define $L=L(1,\chi_{4N})/L(1,\chi_4)$. If $C$ counts the pairs $x,y\bmod N$ satisfying $x^2+y^2=1\bmod N$, then

$$ N L=C=(p-\chi_4(p))(q-\chi_4(q)). $$

Consequently $|C-N-\chi_4(N)|$ equals $p+q$ if $N\bmod4=1$, and $q-p$ if $N\bmod4=3$. Either quantity gives the factors by the usual quadratic formula. Both terms in the product for $C$ are divisible by four. A real approximation to $L$ within $8/N$ therefore determines $C$ exactly by rounding to the nearest multiple of 16 after multiplication by $N$. At 2,048 bits this requires absolute precision on the order of $2^{-2045}$. [Checked bridge to the modular circle count](../PrimeFactors/GaussianConductorReading.lean) · [Existing finite circle formula](../PrimeFactors/SphereCircleIdentity.lean)

The corresponding classical ring class formula gives $C/2$ as the class number of the Gaussian order of discriminant $-4N^2$. The units of the maximal Gaussian order have index two over the units of this nonmaximal order. The Lean factor recovery uses the checked L-value and circle identities. The class number interpretation here relies on Cox's theorem. [Cox, Theorem 7.24](https://www.math.utoronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf#page=158)

## What the cutoff costs

At every index $1\le k<p$, the induced character value equals $\chi_4(k)$. This remains true term by term under any common choice of complex weights on that prefix. At $k=p$ the induced value is zero and $\chi_4(p)$ is nonzero. Likewise, the finite Euler quotient is exactly one below $p$, has only the $p$ correction between $p$ and $q$, and reaches the true ratio upon including $q$. The estimate $L=1$ rounds correctly exactly when $q-p=2$ or $6$. This identifies a limitation of direct prefix evaluation. It leaves open genuinely different ways of evaluating the ratio. [Prefix theorem and rounding classification](../PrimeFactors/GaussianConductorReading.lean)

Among all 1,378 pairs of distinct odd primes through 251, exactly 46 rounded correctly. Fermat's first midpoint also handled another 207 pairs where rounding failed. At $3{,}149=47\cdot67$, Fermat finds the pair immediately, while rounding the early value gives 3,152 against the exact count 3,264. At $N=55$ and $91$, independent enumeration of circle points and primitive reduced quadratic forms gives circle counts 48 and 96 and class numbers 24 and 48. [Finite comparison](../experiments/gaussian_conductor_reading.py)

## Connection to the RH research

The formal LLS project shows that certain prime-power correction terms in its explicit estimates vanish up to their prime cutoff. This suggested asking which corrections carry factor information when a fixed character is induced to level $4N$. Our identity uses Mathlib's exact change-of-level and nonvanishing theorems. The analytic input in the proof is unconditional; no LLS theorem is assumed. The LLS file is cited for inspiration under GPL-3.0. The dependency actually imported is the repository's pinned Apache-2.0 Mathlib. [LLS cutoff lemmas](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Thm11/Common.lean#L35-L42) · [Mathlib change of level](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L146-L158)
