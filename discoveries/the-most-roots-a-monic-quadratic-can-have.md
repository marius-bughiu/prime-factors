# The most roots a monic quadratic can have

How many residues can survive a quadratic test if the coefficients are chosen as favorably as possible? For a positive modulus `d`, write `d=s²a` with `a` squarefree. Let `ω(a)` count its distinct prime factors. The exact maximum number of residues is **s · 2^ω(a)**. One polynomial always attains it, namely **x(x−s)**. This sharpens the earlier divisor-sum estimate at each individual modulus. [Exact maximum in Lean](../PrimeFactors/MonicQuadraticMaximum.lean) · [Earlier average and discriminant bounds](how-many-residues-can-a-quadratic-keep.md)

| Modulus | Squarefree decomposition | Maximizing example | Roots |
| --- | --- | --- | --- |
| 8 | `2²·2` | `x(x−2)` | 4 |
| 16 | `4²·1` | `x(x−4)` | 4 |
| 27 | `3²·3` | `x(x−3)` | 6 |
| 72 | `6²·2` | `x(x−6)` | 12 |
| 120 | `2²·30` | `x(x−2)` | 16 |

At a prime power `p^(2j+1)`, there are at most `2p^j` roots. Take any root `u` of `x²+bx+c` and subtract its equation from that of another root `x`. Their difference factors as `(x−u)(x+u+b)`. One of these two factors must be divisible by `p^(j+1)`, leaving at most two classes with `p^j` representatives each. At `p^(2j)`, either the two classes modulo `p^j` coincide, or both sharpen to classes modulo `p^(j+1)`. The first case admits at most `p^j` roots. The second admits at most `2p^(j−1) ≤ p^j` for `j≥1`. This reasoning works for `p=2` as written. [Prime-power bounds](../PrimeFactors/MonicQuadraticPrimePowerMaximum.lean)

The Chinese remainder theorem multiplies the local counts. To attain the bound, take `x=s·y`. Then `x(x−s)` vanishes modulo `s²a` precisely when `y(y−1)` vanishes modulo `a`. For each prime dividing `a`, choose `y≡0` or `y≡1` independently. Each resulting residue modulo `a` gives `s` distinct residues for `x` modulo `d`. The construction already meets the upper bound. [CRT, idempotents and attainment](../PrimeFactors/MonicQuadraticMaximum.lean)

There is also a sharp bound that needs only the supplied modulus. If a monic quadratic has `r` roots modulo `d`, then **3r² ≤ 8d**. Indeed, the square of the maximum divided by `d` is the product of `4/p` over primes dividing `a`. Only 2 and 3 increase this ratio, giving `(4/2)(4/3)=8/3`. The family `d=6s²` attains equality. For example, `d=24` permits exactly eight roots for `x(x−2)`. [Sharp universal bound](../PrimeFactors/MonicQuadraticMaximum.lean)

An independent test enumerated all **5,625,216** coefficient pairs modulo the integers 1 through 256. At every modulus it found the predicted maximum and checked every root of the displayed extremizer. Summing the 256 maxima gave **1,566**. Evaluating the exact formula at a supplied modulus requires its squarefree decomposition and the number of primes in its squarefree part; the bound `3r²≤8d` can be used directly from `d`. [Finite census](../tests/test_monic_quadratic_maximum.py)

The maximum number of roots of polynomial congruences has an established literature. Konjagin studies the normalized maximum across moduli for general degree and uses prime-power multiplicativity. The Lean results here give an independent proof for degree two with leading coefficient one. [S. V. Konjagin, *On the number of solutions of an nth degree congruence with one unknown*](https://www.mathnet.ru/links/e29bcb52f565b64898a2818fdfaac0b5/sm2363_eng.pdf)
