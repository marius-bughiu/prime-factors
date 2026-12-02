# How many residues can a quadratic keep?

A quadratic equation modulo a prime has at most two roots when its leading coefficient is one. A composite modulus can have many more. For example, `x² ≡ 0 mod 36` has the six roots `0, 6, 12, 18, 24, 30`. A counting argument gives a uniform limit for every positive modulus and even lets the quadratic change from one modulus to the next.

## The discriminant controls the excess

For `x² + bx + c ≡ 0 mod d`, let `Δ = b² − 4c` and let `τ(d)` count the positive divisors of `d`. The number of roots in a complete set of residues is at most `τ(d) · s`, where `s` is the largest integer whose square divides both `d` and `|Δ|`. In particular the count is at most `τ(d) · ⌊√gcd(d,|Δ|)⌋`. A squarefree discriminant gives the simpler bound `τ(d)`, including when the modulus and discriminant have common prime factors. [Pointwise proof](../PrimeFactors/MonicQuadraticRootCount.lean)

To see what the divisors are counting, fix a root `u` if one exists. Put `z = x − u` and `k = gcd(d,z)`. Every other root satisfies `d | z(z + 2u + b)`. In the class indexed by `k`, the value of `z` is specified modulo both `k` and `d/k`. The two congruences together permit at most `t = gcd(k,d/k)` residues modulo `d`. Compatibility forces `t | 2u+b`; also `t² | d` and `(2u+b)² ≡ Δ mod d`. Hence `t² | Δ`. This reasoning works at the prime two directly. [Gcd partition of roots](../PrimeFactors/MonicQuadraticRootCount.lean)

For `Δ = 0` the count is exact. Write `d = s²a` with `a` squarefree. The quadratic is an integer square. After a translation, its zeros are precisely the multiples of `sa`, of which there are `s` modulo `d`. Across all positive moduli through `U`, the mean count for this repeated root is at most `H_{⌊√U⌋}`, where `H_j = 1 + 1/2 + … + 1/j`. [Exact count and harmonic average](../PrimeFactors/RepeatedQuadraticRootCount.lean)

## A bound even when the equation changes

Let `r(d)` be the root count for any chosen monic quadratic at modulus `d`. The gcd partition gives `r(d) ≤ Σ_{ke=d} gcd(k,e)`. For a given gcd `t`, write `k=th` and `e=tj`. Then `hj ≤ U/t²` whenever `d ≤ U`. Counting these ordered pairs under the hyperbola and summing their weight `t` gives

```text
Σ_{1 ≤ d ≤ U} r(d) ≤ U H_U H_{⌊√U⌋}.
```

This bound holds even if someone picks the coefficients separately at every modulus to maximize its root count. If a menu allows `M` equations at each modulus, adding their bounds gives an upper limit `M` times as large for the union. There is also a weighted tail, useful when each permitted residue is charged for all pairs of corresponding multiples. For every positive integer cutoff `T`,

```text
Σ_{T < d ≤ U} ⌊X/d⌋² r(d) ≤ (24 X²/T) (1 + log(2T))².
```

Here `log` is natural. The tail proof groups moduli between consecutive doublings of `T` and sums the resulting geometric series with quadratic weights. These are counts of possible residues. Applying them to a sample of prime products requires a separate result connecting a particular test to the congruence and weighting the eligible products. [Average and weighted tail proofs](../PrimeFactors/MonicQuadraticRootAverage.lean)

## Small independent check

The residue census enumerates all **707,264** coefficient pairs across the moduli 1 through 128. Maximizing the root count separately at each modulus and adding gives **668**. Adding the coefficient-independent divisor-sum bounds gives **986**. The harmonic-product upper bound is about **2,100.16** when rounded upward to two decimal places. For the zero discriminant, the actual sum is **270**, with a harmonic upper bound below **387**. The example uses finite residues only. [Reproducible census](../tests/test_monic_quadratic_root_count.py)
