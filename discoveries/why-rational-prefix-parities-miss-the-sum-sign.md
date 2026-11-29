# Why rational Jacobi-prefix parities miss the sign of the prime sum

Choose any finite set of positive denominators and any positive modulus $M$. There are arbitrarily large products of two distinct primes for which **every prefix parity is zero** at all the chosen denominators. Among those products the sum of the primes can be **2 or 510 modulo 512**, even when the visible product is fixed at one modulo both $M$ and 512. This includes every numerator at each denominator, so choosing the next numerator from earlier answers still leaves these two outcomes possible. [Prime-pair construction](../PrimeFactors/FiniteRationalPrefixAmbiguity.lean)

Here a reading means the parity of the actual signed Jacobi sum on integers $1$ through $\lfloor jN/d\rfloor$, inclusive. The earlier three-question adaptive decoder can recover the unordered pair $\{S,-S\}$ modulo 512 on its product panel. The present result explains why even an enlarged list of rational cutoffs can leave the two signs indistinguishable. The comparison supplies a finite product remainder to the reader. The two products themselves are different, and the theorem puts no restriction on what an algorithm could learn from the full integer or the full signed sums. [Earlier decoder and raw measurements](how-far-to-read-for-the-prime-sum-modulo-512.md)

## Where the lost sign goes

For $N=pq$ with distinct primes, a Jacobi symbol is odd exactly at the positions coprime to $N$. Counting multiples of $p$ and $q$ by inclusion–exclusion gives the prefix parity

$$
\left\lfloor\frac{jN}{d}\right\rfloor-
\left\lfloor\frac{jp}{d}\right\rfloor-
\left\lfloor\frac{jq}{d}\right\rfloor+
\left\lfloor\frac{j}{d}\right\rfloor\pmod2.
$$

The last term restores the multiples of $pq$. It also makes the formula valid for cutoffs past the first period. If $p\equiv q\pmod{2d}$, the middle terms agree in parity. If $N\equiv1\pmod{2d}$, the first and last terms agree as well. [Unrestricted floor formula](../PrimeFactors/FiniteRationalPrefixAmbiguity.lean)

Take a common multiple $T$ of 512, $M$, and all the $2d$. The prime classes $+1$ and $-1$ modulo $T$ both supply two distinct primes above every bound. Taking both factors from the same class makes every reading zero and gives the claimed sum. The checked prime-progression result lets the two factors of each product have the same binary width. In this general construction the widths may differ between the two products. [Balanced pairs in one progression](../PrimeFactors/SquareDecisionWheelObstruction.lean) · [Mathlib’s prime-progression theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/PrimesInAP.html)

For the particular wheel $T=7680$, both signs also occur at **exactly 2,048 bits**, with one prime in $(12X,13X]$ and the other in $(14X,15X]$ for $X=2^{1020}$. Both primes have 1,024 bits. All 3,839 interior readings $jN/3840$ have even parity on both products. This corollary uses the published prime-count estimate of Bennett, Martin, O’Bryant and Rechnitzer at modulus 7,680 as an explicit Lean premise. Both products have public remainder one modulo 7,680. [Fixed-width theorem](../PrimeFactors/FiniteRationalPrefixAmbiguity.lean) · [Published estimate, Theorem 1.2](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf#page=5)

For a concrete equal-width example, take denominators 3, 5 and 8 with visible modulus 512. The products $8641\cdot14401=124439041$ and $10079\cdot12959=130613761$ are both one modulo 512. All four primes have 14 bits. The first pair is $+1$ modulo 240, the second is $-1$ modulo 240, and their sums reduce to 2 and 510 modulo 512.

## The same ambiguity with a nonzero answer

For any unit factor classes, changing both signs preserves the entire parity profile. When $p'\equiv-p\pmod{2d}$, the sum of the two floors for $jp/d$ and $jp'/d$ is even if $d\mid j$, and odd otherwise. The $q$ floors have the same carry because $q$ is also coprime to $d$. These two carries cancel modulo two. The product stays fixed modulo $2d$. For any fixed common modulus $T$ coprime to the original product, Dirichlet’s theorem supplies arbitrarily large actual primes in both reflected classes. [Reflection and prime realization](../PrimeFactors/FiniteRationalPrefixAmbiguity.lean)

For instance, $161=7\cdot23$ and $106481=233\cdot457$ are both 161 modulo 240. Their factor sums are $30$ and $210$ modulo 240. At denominator five all four proper numerator readings are odd on both inputs. At numerator one the signed sums are 3 and 87. At denominators three and eight all proper numerator readings are even. Here the two primes reflect individually modulo 240, so the same theorem covers every denominator $d$ with $2d\mid240$.
