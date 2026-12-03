# Which digits survive factorial scaling?

Multiplying the central trinomial recurrence by a factorial makes each update an integer multiplication and addition. It also erases both prime residues of the coefficient at the precision normally wanted. The loss can be counted exactly. [Lean precision theorem](../PrimeFactors/CubicHasseTrinomialPrecision.lean) · [Lean normalization theorem](../PrimeFactors/CubicHasseTrinomialPrecisionScaling.lean)

Let `T_j` be the coefficient of `X^j` in `(X²+3X+3)^j`. Suppose `N=pq`, where `p<q<2p` are distinct odd primes. Set `H=(N−1)/2`, `F=H!`, `s=(p−1)/2`, and `t=(q−1)/2`. Consider an observer given the residue of `F·x modulo N^e`. We can take `x=T_H`. The table counts compatible residues for an integer satisfying that one modular observation. An algorithm using the defining polynomial of `T_H` has additional information. [Original recurrence](../PrimeFactors/CubicHasseTrinomial.lean) · [Exact fiber and coordinate counts](../PrimeFactors/CubicHasseTrinomialPrecision.lean)

| Precision supplied | Digits of x fixed | Compatible residues of x modulo N |
| --- | --- | ---: |
| 0 ≤ e ≤ s | Neither prime digit | pq |
| s < e ≤ t | x modulo q | p |
| t < e | Both prime digits | 1 |

The identity `H=p·t+s=q·s+t` and the balance assumption put `H` below both prime squares. Among the factors in `H!`, exactly `t` supply one copy of `p` and exactly `s` supply one copy of `q`. Thus two integers give the same reading precisely when their difference is divisible by `p^max(0,e−t) q^max(0,e−s)`. The Chinese remainder theorem realizes every compatible pair of prime digits, even when the observation fixes higher digits at one prime. [Factorial valuations and lift proof](../PrimeFactors/CubicHasseTrinomialPrecision.lean)

The least `e` with `F ≠ 0 modulo N^e` is `s+1`. Knowing that exact integer threshold gives `p=2e−1`. An observation of `F·T_H` can stay zero longer. For `N=77=7·11` the bare factorial becomes visible at precision 4, while its product with the actual coefficient becomes visible at precision 5. For `N=35=5·7`, precision 3 leaves five residues, all equal to 4 modulo 7. Precision 4 fixes the answer 25 modulo 35. At `N=91, e=5`, the observation fixes `x≡136 mod 169`. None of the representatives from 0 to 90 satisfies that stronger congruence, yet seven digits modulo 91 have compatible integer lifts. The tests compute the coefficient from its multinomial expansion and enumerate a whole period of the scaled observation. [Small exhaustive controls](../tests/test_cubic_hasse_trinomial_precision.py)

## What a different normalization must change

Write `S_j=f_j T_j` with positive integer scales. To express the original recurrence as a monic update of `S_j` with an integer multiplying *each* previous state, the two ratios below must be integers at every index `j≥2`.

```text
3(2j−1) f_j / (j f_{j−1})       3(j−1) f_j / (j f_{j−2})
```

For every prime `r≠3`, any such scales satisfy `v_r(f_j) ≥ v_r(j!)`. Usually the first ratio passes the required valuation forward one index. When `r divides 2j−1`, both `j−1` and 3 are units modulo `r`, so the second ratio passes it forward two indices. No divisibility chain between the scales is assumed. The choice `f_j=j!` attains equality and gives the update below. [Integral coefficient conditions and proof](../PrimeFactors/CubicHasseTrinomialPrecisionScaling.lean)

```text
S₀ = 1,  S₁ = 3
S_j = 3(2j−1) S_{j−1} + 3(j−1)² S_{j−2}
```

At the full-width primes, the least common multiple of the integers through `H` contains each prime exactly once because its square exceeds `H`. Its valuations fall below the required ones. Already at `j=10`, the least common multiples through 9 and 10 are both 2,520, giving the noninteger first coefficient `57/10`. A block implementation of this same monic scalar recurrence still obeys the bound, including when it attempts to reset one scalar at a block boundary. A block transfer that changes state representation, performs exact divisions using additional data, or uses another identity requires a separate analysis. [Normalization hypotheses](../PrimeFactors/CubicHasseTrinomialPrecisionScaling.lean)

There is an exact benefit if the two unscaled values at `a` and `a+1` are already supplied. The least possible valuation at `n≥a+1` then becomes `v_r(n!)−v_r((a+1)!)`. The product `(a+2)(a+3)…n` attains it. At `N=35, H=17`, starting from the true values at 13 and 14 leaves a scale of 4,080 with one factor of 5. Starting from the true values at 15 and 16 leaves the invertible scale 17. These examples charge the pair of supplied boundary values separately. [Sharp block bound](../PrimeFactors/CubicHasseTrinomialPrecisionScaling.lean) · [Block controls](../tests/test_cubic_hasse_trinomial_precision.py)

If `N≥2^2047` and the smaller odd prime satisfies `p≥2^1023`, every nonzero literal residue of the scaled integer at its first informative precision is at least `N^s ≥ 2^(2047·2^1022)`. Its ordinary binary expansion takes at least `2047·2^1022+1` bits. This is a size statement for the supplied literal integer. A compressed threshold, a factored representation, and a direct computation of `T_H modulo N` have different costs. [Full-width integer bound](../PrimeFactors/CubicHasseTrinomialPrecision.lean)
