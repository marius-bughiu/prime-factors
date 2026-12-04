# Combining vertex sieving with shared collision powers

At a usable prime dividing the auxiliary modulus, the possible baby indices form a translated set of squares. Stănică's quadratic-image sieve chooses a translation so several rows can share a smaller baby table. We checked how to make that translation compatible with [CRT sharing of giant powers](how-sign-related-lanes-can-share-modular-powers.md). This changes the search within the classical algorithm. The number of factor-remainder classes remains a major cost. [Stănică, quadratic-image sieving](https://arxiv.org/html/2611.06580v1#S3)

## The extra intercept digit

Fix an integer quadratic $g(x)=ax^2+bx+c$ and an actual prime $p=j+mx$, where the integer baby label is $i=g(x)/p$. At an odd prime $r\mid m$ with $a,j$ invertible, completing the square gives
$$
i\equiv\frac{a}{j}\left(x+\frac{b}{2a}\right)^2+v\pmod r,\qquad
v=\frac{4ac-b^2}{4aj}.
$$
Adding $z(j+mx)$ to the polynomial shifts its label and vertex by $z$. Therefore one choice of $z\bmod r$ puts the vertex at any supplied target $\eta$.

Let $B=mb-2aj$, with the row encoding the second weight $t$. The integer identity $m^2(4ac-b^2)=4atN-B^2$ says that the shifted intercept $B'=B+m^2z$ hits the target vertex exactly when
$$
r m^2\mid 4atN-(B')^2-4aj\eta m^2 .
$$
For squarefree $m$ this fixes one further base-$r$ digit of the intercept. Lean proves local uniqueness modulo $r^3$ for rows with the same $j\bmod r$ and the same target, and constructs the digit from public data. At $4331=61\cdot71$, the two distinct lanes modulo 15 produce target intercepts both equal to 83 modulo 125. [Lean vertex, lift and numerical example](../PrimeFactors/CollisionVertexLift.lean)

If the product of the selected primes is $L$, combine the local target residues by CRT modulo $m^2L$. Two local signs can demand different target offsets. Use one starting residue plus one fixed difference for each sign toggle. Recenter the result by a multiple of $m^2L$. This changes the baby index by a multiple of $L$, preserving every targeted residue. Relative to an original centered intercept with $|B|<m^2$, the physical baby shift has size at most $\lceil L/2\rceil$. The implementation charges the extra multiplication whenever a giant needs a period correction. [Lean paired CRT and interval bound](../PrimeFactors/TranslatedCollisionWindow.lean)

## A complete comparison at a 34-bit product

On $16{,}000{,}580{,}003$ and $m=105$, all 48 optimized rows have nonzero quadratic coefficient at $r=7$. The two square classes of the leading coefficient can be translated so the union of possible labels is $\{0,1,2,4,6\}\bmod7$. This leaves 483 baby indices in the expanded interval from $-337$ through 337. The table counts every full-modulus multiplication and squaring in this fixed scan, including giant assembly, baby generation and batching.

| Generation and table | Giant operations | Baby entries | Complete modular products |
| --- | ---: | ---: | ---: |
| Centered, all indices | 963 | 669 | 33,708 |
| Signed CRT, all indices | 311 | 671 | 33,159 |
| Scalar powers, vertex sieve | 934 | 483 | 24,567 |
| CRT powers, vertex sieve | 384 | 483 | 24,017 |

All four searches found 100,003 and 160,001 from the product. The combined method used 28.75% fewer modular products than the unsieved centered scan. Compared with the same sieve and scalar powers, CRT removed 550 products, or 2.24%. The sieved runs were faster than the unsieved runs on the test machine. Repeated local timings changed which of the two sieved variants was faster. [Reproducible measurements](../experiments/collision_vertex_orbits.py)

## Recovering exact global collisions

When a giant and a baby are equal modulo all of $N$, the gcd of their difference with $N$ equals $N$. The integer label still matters. Undo the index shift, put $T=m^2i-B$, and test the discriminant of
$$
a p^2-Tp+tN=0.
$$
At a true label the discriminant equals $(ap-tq)^2$ and an exact root gives a divisor. This is the global-equality step in the published collision algorithms. At $15{,}998{,}379{,}937$, both powers equal 464,179,658 modulo the product. Centered index 118 gives $T=1{,}299{,}910$ and discriminant square root 299,880, recovering **100,003 and 159,979**. [Lean recovery proof](../PrimeFactors/GlobalCollisionRecovery.lean) · [Gao et al., Algorithm 4.3](https://arxiv.org/html/2512.19076v1#S4)

## A predeclared cohort

The cohort consists of every product of a prime strictly between 100,000 and 100,200 and a prime strictly between 159,900 and 160,100. Expected primes were used to check the output. For each of the 255 products we selected its rows from public input. The seven-residue sieve was available on all lanes of 125 products. The other 130 used the corresponding unsieved search.

All four policies recovered all **255** prime pairs. On the 125 fully usable products, gcds alone split 121, and the global-equality step recovered the remaining four. There were 19 equal-power tests per policy on that subset. For all 255, the centered policy used 8,201,136 modular products and the combined policy used 7,009,377, a reduction of **14.53%**. The unsieved signed policy used 8,068,388. Individual gcd counts were 133,433, 133,847, 112,849 and 113,131 for the four policies in table order. These comparisons use a small balanced population, a fixed base and a direct batched scan. [Cohort driver and exact counts](../experiments/collision_vertex_cohort.py)
