# How a finite-difference order determines the primes

There is an integer order that encodes the prime factors on the mixed cubic family. For **2,747** its value is **20**. With the product and that order, three integer candidates are **41, 43 and 64**. Testing divisibility selects **41**, leaving **67**. The formula can use just a residue of the order too. Knowing $20\bmod17=3$ limits the prime to three possible residues, $2,7,12\pmod{17}$. Obtaining the order from the product is the expensive step. [Decoder](../PrimeFactors/CubicHasseDegreeDecoder.lean) · [Independent public-index example](../tests/test_cubic_hasse_degree_decoder.py)

## An order defined from the product alone

Let $N=pq$ with odd prime $p\equiv2\pmod3$, prime $q\equiv1\pmod3$, and $p<2q$. For any integer shift $t$, form $R(t)=[X^{N-1}]((X+t)^3+1)^{(N-1)/2}$. The first forward difference at $t$ is $R(t+1)-R(t)$. Repeat this operation on successive differences, reducing modulo $N$. Choose any starting $t$. There is a last nonzero difference, of order $D$, and every higher difference vanishes. The order $D$ is independent of the starting point. At 2,747 the order-20 difference is 2,173 at every start. [Highest nonzero difference](../PrimeFactors/CubicHasseDegreeDecoder.lean)

To specify a finite measurement, compute $J=\lfloor(\lfloor\sqrt{48N+1}\rfloor-5)/12\rfloor$ and take $J+1$ consecutive values. Form their table of differences and retain the largest order with a nonzero first entry. Lean proves this finite procedure returns $D$. It requires only the product and a starting point. Direct differencing uses $J(J+1)/2$ subtractions once the values are available. At 2,048 bits even acquiring one value by the displayed positive expansion takes more than $2^{2044}$ terms at shift one. The order specifies what a more efficient measurement would need to recover. [Finite measurement theorem](../PrimeFactors/CubicHasseDegreeMeasurement.lean) · [Cost of the individual values](which-shifts-of-a-cubic-with-constant-term-reveal-a-factor.md)

## Three possible inverses

On the ordinary side modulo $q$, the translation function has degree below $q$. Its exact degree is the last carry-free translation exponent in the prime-index polynomial. Taking $D$ forward differences gives $D!$ times its nonzero leading coefficient modulo $q$, and the reduction modulo $p$ vanishes. The resulting formula is

$$ D=\begin{cases}\min((p-1)/2,\ q-p),&p<q,\\ \min((p-1)/2,\ 2q-p-1),&p>q.\end{cases} $$

Thus either $p=2D+1$, $N=p(p+D)$, or $2N=p(p+D+1)$. Two integer square roots and divisibility checks suffice to test all three possibilities. At 209 the linear candidate yields 11. At 323 the ordinary gap gives 17. At 1,643 the weighted gap gives 53. [Degree and integer square-root decoder](../PrimeFactors/CubicHasseDegreeDecoder.lean) · [All three branches tested](../tests/test_cubic_hasse_degree_decoder.py)

If only $D\bmod\ell$ is supplied, at a prime modulus $\ell$ the possible residues for $p$ lie among the roots of

$$(x-2D-1)(x^2+Dx-N)(x^2+(D+1)x-2N).$$

This monic polynomial has degree five and at most five roots, including at a prime dividing its discriminant. For a modulus larger than five this can reduce the residue search. An independent way to learn even part of $D$ inexpensively would be needed for that reduction to save work on large inputs. [Modular selector and finite root bound](../PrimeFactors/CubicHasseDegreeResidues.lean)
