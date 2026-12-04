# When three product coefficients give a prime factor

The same 2,048-bit example on which the exponent tests almost always fail can be factored using **one integer square root and one gcd**. These operations need the public product and a radix. Using a binary block width of 683, obtained by dividing the product’s bit length by three and rounding up, gives the smaller 1,024-bit prime. We found this rule while examining this constructed example. Its success depends on long gaps in the binary digits of both factors. [Full-width construction](../PrimeFactors/BoundedMultiplierPrimeControl.lean) · [Limit of the exponent tests on this product](how-often-a-whole-interval-of-exponent-multipliers-can-split.md)

At radix $B$, write the prime factors as $aB+b$ and $cB+d$. Their product has coefficients $ac$, $ad+bc$, and $bd$. If the last two fit below $B$, division and remainders give all three from $N$ alone. The leading coefficient can extend across several radix positions. Calling the coefficients $A,S,C$, compute

$$U=\frac{S+\sqrt{S^2-4AC}}2,\qquad D=\gcd(N,AB+U).$$

The discriminant is $(ad-bc)^2$, so $U$ is the larger of $ad$ and $bc$. Consequently $AB+U$ equals either $a(cB+d)$ or $c(aB+b)$. With two prime factors and positive leading coefficients smaller than their corresponding primes, the gcd gives the corresponding prime exactly. The other factor is the quotient $N/D$. Outside the no-carry conditions the observed coefficients may come from different terms of the multiplication. [Coefficient identities and readout theorem](../PrimeFactors/CarryFreeRadixProduct.lean)

For a small example, take $N=99973$ and $B=128$. The three coefficients are $6,13,5$. The discriminant is 49, giving $U=10$. The gcd of $99973$ and $6\cdot128+10=778$ is **389**. Division gives **257**. [Independent small checks](../tests/test_carry_free_radix_product.py)

On the constructed 2,048-bit product, every binary block width from **520 through 996** gives the same smaller prime. At width 995, the square root is 1,357,751,005,556. A separate integer check tried every width from 1 through 2,048 and found these 477 successes. The breadth of this interval explains why the radix need not be supplied for this example. [Checked interval and public-width choice](../PrimeFactors/CarryFreeRadixWindow.lean) · [All-width reproduction](../tests/test_carry_free_radix_product.py)
