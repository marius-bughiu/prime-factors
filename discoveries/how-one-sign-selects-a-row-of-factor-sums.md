# How one sign selects a row of factor sums

The [square root of five](when-a-square-root-of-five-shrinks-the-sum-search.md) was useful on hand-picked inputs and extremely rare in a short search. We can instead work with a number chosen by the product itself. **Both 2,048-bit controls supplied a usable clue.** It let us skip exactly half the square tests in the sampled sections. Neither search found a factor. Even the shorter complete pass would take more than $2^{992}$ sign calculations.

## A small example

Take $N=137649271$. The search finds $D=217=7\cdot31$ and two checkable facts.

$$
85774895^2\equiv217\pmod N,\qquad 163^2\equiv N\pmod{217}.
$$

The first tells us each odd factor of $N$ has Jacobi symbol $+1$ modulo 217. Thus its signs at 7 and 31 must **match**. The second lets us read the sign from a guess for the sum of the two factors, before knowing either factor. The matching rule keeps 32 of 64 feasible sum residues modulo 217. Over the actual search interval, after the same filter modulo 60, we test 21 squares instead of 36. We get $9203\cdot14957$.

## How to get the two roots

The [experiment](../experiments/positive_norm_rows.py) takes the product and the common prime width. The width is half the product bit length on these fixtures. It walks the continued fraction of $\sqrt{4N}$ with a fixed budget. From a convergent $A/b$ above the root, remove every square of an odd prime through 251 that divides the positive difference.

$$
A^2-4Nb^2=c^2D.
$$

We keep odd $D\equiv1\pmod4$ coprime to $60N$ with $D=rh$, where $r$ is a small prime congruent to 3 modulo four occurring just once. Then $h\equiv3\pmod4$ and $\gcd(r,h)=1$. We choose the smallest qualifying $D$ seen. The two witnesses are $A/c$ modulo $N$ and $e=A/(2b)$ modulo $D$. The code verifies the inverses and both squares directly. No factorization of $h$ is required. There is no guarantee of finding such a modulus within the budget.

| Input | Steps | Qualifying steps | Replay | Small prime $r$ | Period $D$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 135,229 | 64 | 1 | 16 | 19 | 437 |
| 137,649,271 | 128 | 12 | 50 | 7 | 217 |
| Fresh 2,048-bit | 32,768 | 907 | 5,426 | 103 | 1,006 bits |
| Crossed 2,048-bit | 32,768 | 2,537 | 22,798 | 19 | 998 bits |

The replay recovers $A$ and $b$ modulo the chosen period. Fresh also used 582,051 small-square divisibility checks and 184,533 small-prime divisibility checks. Crossed used 580,264 and 122,527 respectively. These steps, gcds, inverses and table construction are additional work. On these small samples the setup alone took longer than the square tests it saved.

## Why the rule works

Let $N=pq$ with odd primes and write $S=p+q$. From the first witness and [quadratic reciprocity](../PrimeFactors/SquareClassProjection.lean), $(p\mid D)=+1$. By multiplicativity $(p\mid r)=(p\mid h)$. For the second witness,

$$
p(S-2e)\equiv(p-e)^2,\qquad p(S+2e)\equiv(p+e)^2\pmod h.
$$

When the minus offset is a unit we can therefore read $(p\mid h)$ by computing $(S-2e\mid h)$. Otherwise we collect the full prime powers of $h$ sharing a prime with the minus offset in $v=\gcd((S-2e)^{\operatorname{bitlength}(h)},h)$, using modular exponentiation. We multiply the minus symbol at $h/v$ by the plus symbol at $v$. [The existing sign theorem](../PrimeFactors/ReciprocalAdaptiveCharacter.lean) covers even the case where both offsets have nontrivial gcds.

For $h\equiv3\pmod4$, negating a feasible sum reverses its sign. Zero cannot be feasible. We use one reading for each pair $j,-j$, with $1\le j\le(h-1)/2$. At the small prime $r$ we precompute the sums $x+N/x$ for each sign of $x$. There are $(r+1)/4$ distinct sums of each sign since $N$ is a unit square at $r$. Negating either table gives the other. The Chinese remainder theorem combines each cofactor residue with just the matching table.

For any fixed selection of cofactor residues, the [new Lean proof](../PrimeFactors/PositiveNormRows.lean) shows that matching signs keeps exactly **half** the comparison table. It retains the true sum whenever the selection includes that sum modulo $h$. Keeping all nonzero cofactor residues guarantees this and gives $(h-1)(r+1)/4$ outputs. We can also discard residues where the Jacobi symbol of $S^2-4N$ is negative. At composite $h$ that screen may accept nonsquares. Lean proves both full screens retain the true sum. Choosing just eight pairs of residues for a sample gives no such guarantee.

The theorem also covers incomplete periods. Along a progression with step coprime to $D$ and length between $kD$ and $(k+1)D$, the selected count is at most $(k+1)/(2k+1)$ times the comparison count. For the six progressions modulo 60 on Fresh, each has at least 107 complete periods, giving at most $108/215$ of the comparison count. The corresponding cap on Crossed is $74402/148803$.

## What we actually searched

| Input | Small prime table → matching signs | With cofactor screen → matching signs |
| --- | ---: | ---: |
| 135,229, full interval | 2 → 2 | 2 → 2 |
| 137,649,271, full interval | 73 → 40 | 36 → 21 |
| Fresh, sample | 19,968 → 9,984 | 12,480 → 6,240 |
| Crossed, sample | 3,840 → 1,920 | 480 → 240 |

Counts include every discriminant square test in each indicated region, even after a hit. For the small products we independently enumerate all local pairs. The cofactor screen is exact there because $h$ is prime. At 135,229 the full-period reduction from 120 to 60 residues saves no square tests in the actual short interval. The factors are 271 and 499.

For the [two full-width controls](../benchmarks/reciprocal-anchors.json) we take only $j=1,\ldots,8$, their negatives, six progressions modulo 60 and four full periods of $60D$. Neither sample resolved its product. A complete generator would need a 998-bit count of cofactor readings on Fresh and a 993-bit count on Crossed. Filtering outputs in batches still leaves exponentially many batches in these examples.

Run `python3 -m experiments.positive_norm_rows` to reproduce the counts or add `--timings` for local CPU measurements. The independent certificate in the benchmark report verifies the factorization. It uses its own ordinary Fermat search, so its step count differs from the searches above.
