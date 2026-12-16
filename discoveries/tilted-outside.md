# Reserve a missing digit for each weighted sum

The [60-prime search](skip-half-the-starting-rows-again.md) leaves 17 out of the modulus used to guess factor residues. We can still use 17 to shrink the list of powers shared across all guesses. Every starting row rules out at least one of the 17 digits. A public shift makes **zero** the forbidden digit for every row, even when a weight is divisible by 17.

This lowers the [previous combined table bound](tilted-phases.md) by **1.45%**, from about $2^{402.849562}$ to $2^{402.828475}$ entries for a 2,048-bit product of two 1,024-bit primes. It uses no additional factor guesses. The remaining lists are still impractically large.

## Why the translation matters

We selected $N=2,675,009,059,502,771$ because the old search found the true weighted sum at index 9,979, a multiple of 17. Removing that digit without changing the shift would discard the answer.

Take $P=2^{26}$, $m=35$, $L=24m^2=29,400$ and the ordinary test at 7. The successful row uses $a=t=35$. For every nonzero $j\bmod17$, the weighted sum $35j+35N/j$ belongs to $\{1,2,4,6,11,13,15,16\}$. Zero is missing. The two versions recover the same integer,

$$
35(p+q)=3,329,123,700+29,400\cdot9,979
       =3,328,917,900+29,400\cdot9,986.
$$

The second bottom is zero modulo 17, and the new index leaves remainder seven. In both runs the gcd returned the whole product, then the quadratic recovered **50,000,017** and **53,500,163**.

| Count | Earlier | Add 17 |
| --- | ---: | ---: |
| Shared powers | 490 | 448 |
| Row powers | 261 | 270 |
| Order gcds | 14,119 | 14,280 |
| Pair gcds | 127,890 | 120,960 |
| Group lookups for the extra digit | 0 | 4 |

For this small control, choose one block count for every row using the public upper bound of fourteen oriented rows. All ordinary scores are admitted. The counts are 29 and 30 blocks respectively. Both runs generated six square tuples, four groups, four walks and nine rows. Each used 20 setup powers and five Gray-step products. Extra block products rose from 252 to 261. This controlled comparison isolates the additional digit and pays for the larger final block.

## One omitted prime

Write the original trace as $ap+tq=C+Li$, $N=pq$, $0\le i\le D$. Choose a prime $r$ coprime to the product, the stride $L$ and the existing sieve period $M$. A nontrivial gcd with $N$ already supplies a divisor. The public set

$$
\mathcal V=\{aj+tN/j\bmod r:j\in(\mathbb Z/r)^\times\}
$$

has at most $r-1$ elements and contains $ap+tq\bmod r$. Choose a missing digit $w$. The direction of this row has already been selected by the [reflection rule](let-each-row-choose-its-direction.md). For sign $\sigma$ and endpoint $h$ equal to $(1,0)$ or $(-1,D)$, impose the additional shift

$$
Z\equiv \sigma(C-w)L^{-1}-h\pmod r.
$$

Combine it with the previous shift modulo $M$ by the Chinese remainder theorem. The translated position $x=\sigma i+h+Z$ then satisfies $Lx\equiv\sigma(ap+tq-w)\ne0\bmod r$. Every matched position must have a nonzero digit. This proof includes both zero coefficients and does not depend on which tests at primes dividing $m$ failed.

For $a,tN$ both nonzero, replace $j$ by $y=aj$. The image becomes $y+atN/y$, so its missing digit can be looked up by $atN\bmod r$. If exactly one coefficient is zero, choose $w=0$. If both are zero, choose $w=1$. At 17 the lookup requires 16 inverses, 256 evaluations of the map, a search through at most 17 digits per nonzero product and a table of 17 entries.

## Reusing the direct sign walk

The [direct generator](tilted-direct.md) maintains $F=\sigma C-L(h+Z)$. The entire extra constraint is $F\equiv\sigma w\bmod r$, constant within each existing walk. Build the CRT basis modulo $rLM$ and add this coordinate when initializing $F$. This needs one extra CRT inverse and one missing-value lookup per group. Every moving bit has zero increment modulo $r$. The same two possible wrap increments in each direction still take a single modular product per Gray step. The number of walks and setup powers is unchanged. For multiple outside primes repeat the lookup for each one. The new exponent bounds must be checked for the enlarged period.

## The full-size price

Write $M'=rM$ and $D=2H-2$. Each original score shell of size $A_j$ has exactly $(r-1)A_j$ allowed residues per new period. Generate these directly by pairing each old residue with any nonzero new digit. Keep every failure bound unchanged. Use

$$
T'=\left\lceil(D+M')/M'\right\rceil
$$

periods to include all shifts $0\le Z<M'$, then [optimize the block counts](shorter-prefixes-for-rare-rows.md) again. At 17 there are 132,270 periods, $T'M'<2^{413}$, and eight rounded groups. The shared and row lists are bounded by about $2^{401.316}$ and $2^{402.206}$ entries respectively. The setup, order checks, joins and recovery still have to be performed.

| Additional modulus | Combined bound, base-two logarithm |
| --- | ---: |
| None | 402.849562 |
| 17 | 402.828475 |
| 41 | 402.862252 |
| 17 squared | 402.996536 |
| 17 times 41 | 403.202898 |
| 41 squared | 403.689334 |

The square comparisons keep all lifts of the permitted digits. If exactly one coefficient vanishes modulo $r$, the map fills all units modulo every $r^k$. For instance, if $a$ is a unit and $r\mid b=tN$, the difference at two units $x,y$ is $(x-y)(a-b/(xy))$ with a unit second factor. The map is injective on the units and lands in them. Thus the same uniform rule cannot discard more digits at higher powers. A separate count of exceptional coefficients could change this comparison.

[Lean](../PrimeFactors/TiltedOutside.lean) checks the general missing-digit argument, both reflected translations, the direct generator condition, shell multiplication, the example identities and rounded group arithmetic. The previous failure estimates, the choice of blocks and the control are separate mathematical and integer calculations. Run **python3 -m experiments.tilted_outside** to reproduce the [comparison](../experiments/tilted_outside.py). The [tests](../tests/test_tilted_outside.py) check every coefficient pair at four small primes and compare the [extended walk](../experiments/tilted_direct_shift.py) against the original rows.
