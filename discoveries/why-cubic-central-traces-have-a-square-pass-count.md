# Why cubic central traces have a square pass count

For any two distinct primes $p,q$, the number of cubic coefficient pairs modulo $pq$ that pass both central trace readings is a **perfect square**. The square root is the number of coefficient pairs over $\mathbf F_p$ that pass at exponent $q$. Counting instead over $\mathbf F_q$ at exponent $p$ gives exactly the same integer. Both statements hold when cubics with repeated roots are included, and when only squarefree cubics at both primes are admitted. [Symmetry between the fields](../PrimeFactors/CubicRootTransport.lean) · [Square numerator for the measured event](../PrimeFactors/CubicReciprocalPopulation.lean)

## What is being squared?

Use the monic norm-one cubic $X^3-rX^2+sX-1$ and let $A_j(r,s)$ be its $j$th root power sum. The two public congruences at $N=pq$ ask for $A_N(r,s)\equiv r$ and $A_N(s,r)\equiv s\pmod N$. Let $h$ count all local passing rows at $p$ with exponent $q$, and let $h_0$ count only those with three distinct roots. At the product the two sampling rules give the following exact probabilities. [Recurrence and CRT equivalence](../PrimeFactors/CubicReciprocalPopulation.lean) · [Exact squarefree denominators](../PrimeFactors/CubicRegularCoefficientCount.lean)

| Uniform sampling rule at this fixed product | Number of passes | Probability |
| --- | ---: | --- |
| All coefficient pairs modulo $pq$ | $h^2$ | $(h/(pq))^2$ |
| Squarefree at both primes | $h_0^2$ | $h_0^2/((p^2-p+1)(q^2-q+1))$ |

For $p=7$, $q=11$, there are 11 matching rows over each field, including nine squarefree rows. The product therefore has 121 passing coefficient pairs among 5,929 choices. Conditioning gives 81 passes among 4,773 choices. A bounded replay checks actual integer recurrences modulo each field and the product. [Independent census](../tests/test_cubic_reciprocal_population.py)

## Why swapping the primes preserves the count

Work in an algebraic closure of $\mathbf F_p$. A coefficient row gives an unordered triple $B=\{a,b,c\}$ of product one, retaining multiplicity. Raising the roots to $p$ preserves the triple because its coefficients lie in $\mathbf F_p$. Conversely, any product-one triple preserved by $p$-th powering gives a unique row over $\mathbf F_p$: its root sum and inverse-root sum are fixed by Frobenius, so they descend to the prime field. The desired rows are precisely those whose triples are *also* preserved by $q$-th powering. [Frobenius descent and the two literal readings](../PrimeFactors/CubicFixedSpectra.lean)

Every element of such a triple has order dividing both $p^6-1$ and $q^6-1$. Their gcd $D$ is coprime to both characteristics. The $D$th roots of unity form a cyclic group of order $D$ over either algebraic closure. A group isomorphism between these two sets preserves multiplication, exponentiation and multiplicity. It takes any triple fixed by both $p$ and $q$ to another triple fixed by both. Over $\mathbf F_q$, the $q$-action now supplies descent and the $p$-action supplies the test. The inverse group isomorphism takes the triple back. CRT then combines any passing local choice with any passing choice at the other prime. The coefficient values in the two finite fields need not be equal. [Root order bound](../PrimeFactors/CubicRootPermutation.lean) · [Transport and reversal](../PrimeFactors/CubicRootTransport.lean)

The two power sums are the bivariate Chebyshev map studied by Ömer Küçüksakallı. His Lemma 4.1 relates the entire coefficient plane over a finite field to characteristic-zero fixed points of the corresponding power map. Here the object preserved by the bijection is a multiset fixed by two specified powers. This gives the reciprocal local *fixed-point* count and its product interpretation. [Küçüksakallı, *Value sets of bivariate Chebyshev maps over finite fields*, Lemma 4.1](https://arxiv.org/pdf/1507.00487)

## Exactly which repeated roots contribute?

The difference between the two local numerators is $h-h_0=\gcd(p-1,q-1)$. Each singular cubic has a unique repeated unit root $u\in\mathbf F_p$ and polynomial $(X-u)^2(X-u^{-2})$. Its multiset comes back under $q$-th powering exactly when $u^q=u$. This counts precisely the kernel of exponent $q-1$ in the $p-1$ base-field units, even if $u=u^{-2}$. The formula works at any positive partner exponent. [Exact singular contribution](../PrimeFactors/CubicRepeatedFixedCount.lean)

The product $2\cdot3$ illustrates why retaining multiplicity matters. Its only local pass is the triple $\{1,1,1\}$, whose coefficient row is $(1,1)$ in characteristic two and $(0,0)$ in characteristic three. Neither field has a squarefree local pass. The independent enumeration checks 28 pairs of distinct primes through 19 and also counts unordered triples in a separate cyclic group using integer exponents. [Independent characteristic-two and characteristic-three checks](../tests/test_cubic_reciprocal_population.py)

This symmetry evaluates or checks the size of a finite sample when the local primes are known. Measuring one cubic still requires its two public recurrence readings. The local count $h$ remains unknown for an unfactored product. [Full-width average bound for uniform coefficient draws](how-often-two-uniform-cubic-coefficients-pass.md)
