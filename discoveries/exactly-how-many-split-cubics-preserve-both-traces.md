# Exactly how many split cubics preserve both traces?

When all three roots lie in the same prime field and are distinct, three gcds give the exact number of norm-one cubics fixed by a positive exponent $q$. Put $m=p-1$, $g=\gcd(m,q-1)$, $h=\gcd(m,q^2-1)$ and $j=\gcd(m,q^2+q+1)$. Then

$$6C_{\rm split}=g^2+3h+2j-6g.$$

The previous upper bound counted any moved root as a possible witness. The exact count also requires the witness to return along a two-cycle or a three-cycle. It applies to every finite cyclic group and allows exponents sharing factors with its order. It costs three gcds when the prime modulus and exponent are available. At an unknown product the formula requires the local prime information. [Exact count](../PrimeFactors/CubicSplitExactCount.lean) · [Earlier upper bound](how-many-split-and-mixed-cubics-preserve-their-roots.md)

Let $t=\gcd(g,3)$. A fixed root satisfies $x^{q-1}=1$. Three distinct fixed roots have $g^2-3g+2t$ possible ordered listings, and every set has six listings. A moved root $x$ determines the entire set because $x$, $x^q$, and the inverse of their product must be its three members. In a transposition there are $h-g$ eligible moved roots and each set accounts for two of them. In a three-cycle there are $j-t$ eligible roots and each set accounts for three. Conversely every root counted in either group really does give the indicated cycle. The two appearances of $t$ cancel in the total. [Pointwise-fixed count](../PrimeFactors/CubicSplitExactFixed.lean) · [Two-cycle and three-cycle converses](../PrimeFactors/CubicSplitExactOrbits.lean)

For $p=113,q=137$, direct enumeration gives seven fixed pointwise, four with a transposition, and two with a three-cycle. The earlier upper bound allowed 61 split cubics and the exact count is 13. At $p=157,q=211$, the three counts are four, three and twelve. The replay enumerates every distinct norm-one triple at the primes through 31 and every exponent from 1 to twice the prime. [Independent census](../tests/test_cubic_split_exact.py)
