# The difference degree of a nodal cubic

A single fixed singular cubic gives an exact relation between the two primes of every balanced product. For the selected example `N=1961`, its last nonzero forward difference has order 21. Knowing that order leaves two numerical candidates, 43 and 37. Only 37 divides 1961. Getting the order from the defining polynomial took more work than evaluating an older Pascal formula on the same input. [Degree and inverse proofs](../PrimeFactors/CubicHasseNodalDegree.lean) · [Direct integer tests](../tests/test_cubic_hasse_nodal_degree.py)

## What is measured

Let `F(X)=X²(X+1)` and `H=(N−1)/2`. At each integer translation `c`, take the coefficient of `X^(2H)` in `F(X+c)^H`, reduced modulo `N`. The table of successive differences starts with consecutive readings and repeatedly subtracts adjacent entries. Define `D` as the largest order with a nonzero difference. For distinct odd primes `p<q<2p`, the same `D` is measured from every starting integer. The public window uses `J+1` translations, where `J=floor((isqrt(48N+1)−5)/12)`. [Public window theorem](../PrimeFactors/CubicHasseGeneralPeak.lean)

At an arbitrary half-index `h`, the coefficient of `c^j` in the translation polynomial is

```text
binomial(2h+j,j) · binomial(h,j).
```

This follows by expanding `F(X)^h=X^(2h)(X+1)^h` and translating each monomial. The constant term is 1. Modulo a prime `l>h`, the second binomial is a unit up to `j=h`. The first survives exactly when adding `j` to `2h mod l` produces no carry. Every coefficient through `min(h,l−1−(2h mod l))` therefore survives. [Coefficient and support](../PrimeFactors/CubicHasseNodalDegree.lean)

At the product index, Frobenius separates the two prime contributions. Each prime’s own constant is always 1; the other prime’s half-index sets the degree. The two local orders and the observed order are

```text
d_p = min((q−1)/2, 2p−q)
d_q = min((p−1)/2, q−p)
D   = max(d_p,d_q).
```

The raw translation polynomial before evaluation has its positive nonzero exponents at `p,2p,…,d_p p` and `q,2q,…,d_q q`. These lists do not overlap because their endpoints lie below `pq`. Thus the raw coefficients between 1 and `p−1` all vanish even when the evaluated function has many nonzero low-order differences. For 1961 the raw support has 38 terms and ends at 848; the last nonzero difference has order 21. [Frobenius identity](../PrimeFactors/CubicHasseFrobenius.lean) · [Nodal support](../PrimeFactors/CubicHasseNodalDegree.lean)

## What the supplied order gives

The smaller of the two minima can involve `q−p`, but that quantity can never exceed all three other candidates for the maximum. Consequently `D` equals `(p−1)/2`, `(q−1)/2`, or `2p−q`. In the first two cases a prime is `2D+1`. In the third case the smaller prime is `(D+isqrt(D²+8N))/4`, since `D²+8N=(2p+q)²`. A divisor test identifies a valid candidate if only the order is furnished. [Arithmetic alternatives](../PrimeFactors/CubicHasseNodalDegree.lean)

The terminal difference carries an extra piece of information. Its gcd with `N` gives the prime with lower local order whenever the orders differ. They tie precisely when `2q=3p+1`. On that family the gcd is 1 and `p=2D+1`. At `N=77=7·11`, the order is 3 and the terminal difference is 31 modulo 77. At `N=1961=37·53`, the two local orders are 21 and 16, and the terminal difference 1,431 has gcd 53 with the product. [Terminal gcd proof](../PrimeFactors/CubicHasseNodalDegreeTerminal.lean) · [Independent integer controls](../tests/test_cubic_hasse_nodal_degree.py)

## What it costs to obtain the order

The direct 1961 control uses the public index `H=980`. It generates 981 coefficients with 980 exact integer divisions, shares those coefficients across 26 translations, runs 25,480 modular Horner updates, then takes 325 modular differences. The same calculation on all 42 distinct odd-prime pairs with `p<q<2p` and `pq≤2000` gave five ties, 15 terminal gcds equal to the smaller prime and 22 equal to the larger prime. In five cases the order required the weighted candidate. The tests also compare the coefficient formula against literal repeated multiplication of the translated cubic at `N=15`. [Executable control](../tests/test_cubic_hasse_nodal_degree.py)

The earlier Pascal readout uses one coefficient. At 1961, the largest odd index below the square root is 43 and `binomial(1960,43) mod 1961 = 52`, so adding one gives 53. If both factor widths are supplied, a shorter calculation uses row 44, column 13 and one gcd. The observed order always satisfies `D≥(p−1)/2`. For two 1,024-bit primes, a plain table through the terminal difference therefore spans at least `2^1022+1` translations. Other representations may have different acquisition costs. The direct evaluator above already has `(N−1)/2` coefficient updates before accounting for its translations. [Earlier Pascal readout](pascal-readout.md) · [Shorter equal-width row](a-shorter-pascal-row-for-equal-width-primes.md)
