# How often independent Fermat powers collide

Choose uniformly among products of two distinct 1,024-bit primes whose product has 2,048 bits. For the chosen product `N`, draw `2^480` independent uniform units modulo `N`, with replacement. Raise each to `N−1`. The chance that **any two outputs agree modulo N is below 2⁻⁵¹⁷**. Even the chance of any agreement modulo **either** prime is below **2⁻³³**. Both probabilities include the choice of product and all draws. The second bound also covers a pair agreeing at exactly one prime. [Population proof](../PrimeFactors/FermatPowerBirthdayPopulation.lean)

## Exact probabilities for a fixed product

Write `N = pq`, `g = gcd(p−1,q−1)`, `L = (p−1)/g` and `R = (q−1)/g`. Each power is uniform on a rectangle of `L × R` outputs. Indeed, each prime coordinate is a cyclic unit group. Its power map has kernel size `g`, so every attainable output has the same number of preimages. The Chinese remainder theorem makes the two coordinates independent. For `m` draws, write `D(d,m) = d(d−1)…(d−m+1)/d^m`, taking the numerator to be zero when `m>d`. Counting which labels each draw can use now gives the following exact answers. [Conditional counting proof](../PrimeFactors/FermatPowerBirthday.lean) · [Uniform-fiber counting lemma](../PrimeFactors/UniformFiberBirthday.lean)

| Event | Probability given the product |
| --- | --- |
| Some pair agrees on both coordinates | `1 − D(LR,m)` |
| Some pair agrees on at least one coordinate | `1 − D(L,m)D(R,m)` |

For the small product `77 = 7 × 11`, the rectangle has size `3 × 5`. Direct enumeration of all `60³ = 216,000` ordered triples of actual unit seeds gave 41,280 triples with a full collision, 192,960 with a collision at either prime, and 168,960 with a pair agreeing at just one prime. The same triple may contain different kinds of pairs. [Independent enumeration](../tests/test_fermat_power_birthday.py)

## Why averaging gives a stronger bound

For two independent units, their quotient is uniform. Their powers agree precisely when the quotient passes the Fermat test. The existing average pass rate is less than `2⁻⁹⁹⁵`. A union bound over the fewer than `2^959` pairs of draws already gives `2⁻³⁶`. The sharper result accounts for the fact that a product hosting many collisions only counts once. [Average pass-rate theorem](../PrimeFactors/FermatPassPopulation.lean)

Set `X = 2^1023`, let `C` be the number of eligible prime pairs, and take `h = ⌈g/2⌉`. The project has unconditional bounds `X² < 21,000,000 C` and `2t · #{h > t} ≤ X²` for every integer `t ≥ 1`. Both predecessors are at least `X`. For one product the union bound gives at most `m²g²/(2X²)` for a full collision and `m²g/X` for a collision at either prime. Each probability is also at most one. [Eligible sample size](../PrimeFactors/ChebyshevPrimeSample.lean) · [Large-gcd tail](../PrimeFactors/CommonPredecessorTail.lean)

For a full collision take `T = 2^543`. The conditional probability is at most `2 min(h,T)²/T²`. Count these clipped squares by levels. The first level costs at most `C`. At each subsequent level `t ≥ 1`, the increment is `(2t+1) · #{h > t} ≤ 3X²/2`. After division by the population size, the probability is at most `(2 + 3T·21,000,000)/T² < 2⁻⁵¹⁷`.

For either prime take `T = 2^62`. The conditional bound becomes `min(h,T)/T`. Summing the increments of this clipped quantity introduces the harmonic sum `H_T ≤ 1 + log T < 44`. The resulting population probability is at most `(1 + 22·21,000,000)/T < 2⁻³³`. All these comparisons are finite, with no hypothesis about the distribution of primes in arithmetic progressions. [Truncated moments and constants](../PrimeFactors/FermatPowerBirthdayPopulation.lean)

The event covers every pairwise difference of the supplied powers, even when the pair inspected is chosen after seeing all outputs. The experiment assumes independent uniform units and the exponent `N−1`. A supplied product may have a different conditional rate. Results on specially prescribed deterministic bases use a different model. [Deterministic Fermat-power menus](when-two-public-fermat-powers-agree.md)
