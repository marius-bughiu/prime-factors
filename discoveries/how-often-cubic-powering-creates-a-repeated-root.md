# How often cubic powering creates a repeated root

One coefficient pair gives a directly observable test. Take the Jacobi symbol of the cubic discriminant before and after the product-index power map. Count a row if its initial symbol is nonzero and its output symbol is zero. This asks whether distinct roots within a single cubic became equal at a prime dividing the product. The previously studied collision statistic compares the output coefficients of two different input cubics. [Public readings and exact count](../PrimeFactors/CubicPowerRamificationProduct.lean) · [Two-input comparison](../PrimeFactors/CubicPowerCollisionPopulation.lean)

For a uniformly selected eligible balanced 2,048-bit prime product, the probability of this change on one uniformly selected row is **less than $2^{-2028}$**. The same bound holds if, after choosing the product uniformly, the row is selected uniformly among those with nonzero initial symbol. At even a deliberately selected exceptional product within this width, both probabilities are below $2^{-1022}$. These are upper bounds for the stated distributions. The two Jacobi readings require only the public modulus and row. Computing the powered coefficients by binary powering modulo a cubic takes $O(\log N)$ fixed-degree polynomial multiplications over $\mathbb Z/N\mathbb Z$. [Population proof](../PrimeFactors/CubicPowerRamificationPopulation.lean) · [Discriminant identity](../PrimeFactors/CubicDiscriminantMultiplier.lean)

## Which inputs can change

For a known prime $p$, set $M=p^2+p+1$, $g=\gcd(3,p-1)$, and let $k$ be a positive exponent coprime to $p^2-1$. The exact count of inputs with three distinct roots that acquire a repeated root is

$$
L=\frac{\gcd(M,kg)-g}{3}.
$$

The coprimality assumption makes powering reversible on roots defined over the quadratic extension, covering every reducible input. For an irreducible cubic, the three roots are $x,x^p,x^{p^2}$ with $x^M=1$. If two of their $k$-th powers agree, all three agree by Frobenius symmetry. The common value is a base-field cube root of unity. This is equivalent to $x^{kg}=1$. The cyclic group of order $M$ contains exactly $\gcd(M,kg)$ such roots. Removing its $g$ base-field members and grouping the rest in threes gives the count. Every surviving loss starts from a locally positive discriminant. [Local proofs](../PrimeFactors/CubicPowerRamification.lean) · [Norm-one root populations](../PrimeFactors/CubicPowerImageTorus.lean)

For a prime partner $q>3$ dividing $M$, this becomes $L=g(q-1)/3$. Each of the $g$ triple-root outputs has $(q-1)/3$ initially irreducible inputs. At odd distinct same-width large primes, at most one partner direction can be exceptional. If both maps are permutations, the count is zero. The many other inputs colliding as coefficient rows at an exceptional prime may retain three distinct roots. [Triple-output fibers](../PrimeFactors/CubicPowerImageFibers.lean) · [Exclusivity](../PrimeFactors/CubicCyclotomicPartners.lean)

## The denominator and the initial sign

Suppose the exceptional map is at $p$ and the map at $q$ is a permutation. Write $R_t=t^2-t+1$ for the number of regular inputs at prime $t$. The observable changes on exactly $L R_q$ global rows. Its probability is $L R_q/(pq)^2$ for the whole coefficient plane and $L/R_p$ for the initially regular plane.

The initial sign also has an exact count. Among the changes, $L(R_q+1)/2$ started from a positive Jacobi symbol and $L(R_q-1)/2$ from a negative one. The corresponding initial populations are $(R_pR_q+1)/2$ and $(R_pR_q-1)/2$. For a concrete example, at $77=7\cdot11$ there are 5,929 rows, of which 4,773 begin regular. Exactly 86 change, with 44 initially positive and 42 initially negative. [CRT and sign counts](../PrimeFactors/CubicPowerRamificationProduct.lean) · [Initial sign populations](../PrimeFactors/CubicDiscriminantPopulation.lean)

At $2867=47\cdot61$, the local map at 47 has 20 newly singular inputs among 2,163 initially regular rows. The exact product count is 73,220 out of 7,918,743 initially regular rows or 8,219,689 total rows. At $283\cdot367=103{,}861$, the smaller prime has 366 such local inputs, yielding 49,162,218 product rows with a change. The tests directly enumerate the local plane here and the complete product planes at 35, 77 and 133. They also check the composite-exponent distinction at 67, where exponent 7 loses six rows and exponent 49 loses 48. [Bounded controls](../tests/test_cubic_power_ramification.py)

The full-width bound combines two separate costs in probability. On an exceptional product with $q<2p$, $L\le q-1$ gives $L/R_p<2/p$. The previously proved fraction of eligible products with any exception is below $2^{-1006}$. Multiplying the two bounds gives the population result. [Full-width transfer](../PrimeFactors/CubicPowerRamificationPopulation.lean)
