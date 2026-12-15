# Merge the tilted rows before visiting the individual remainders

Many starting remainders lead to the same weighted sum and the same search interval. Previously we computed each row and then discarded duplicates. We can now identify a whole group of related sums first and generate **each distinct row exactly once**. On a five-prime control, 1,440 choices of squares produced 1,185 groups. Expanding those groups gave exactly the 18,840 distinct rows obtained by the earlier scan of 23,040 remainders.

We can also prepare the local sieve shifts and modular powers for a whole group. Within each walk, moving to the next row then takes one modular multiplication. This changes the setup work. The previous bounds on the number of table entries still apply, and both setup and search remain far too large for a practical 2,048-bit factorization.

[Lean proofs](../PrimeFactors/TiltedDirect.lean) · [Row generator](../experiments/tilted_direct.py) · [Shifted powers](../experiments/tilted_direct_shift.py) · [Tests](../tests/test_tilted_direct.py)

## Group by signs

Take a squarefree product $m$ of $k$ primes coprime to $24N$, put $L=24m^2$, and use the [first unequal comparison](tilted-orbits.md) with the largest prime first. The hexagon search chooses the weights $a,t$ from $N$ and the square $j^2\bmod m$ alone. The following grouping works with any deterministic rule with that property and the same stationary congruence.

At prime $r\mid m$ take one root $x$ from $1,\ldots,(r-1)/2$. Its opposite is the other root of the same square. Form every tuple of these roots. For each tuple use the CRT to obtain the square, choose the original weights and compute

$$
c_r=ax+tN/x\pmod{r^2},\qquad
b_r=\min(c_r,(-c_r)\bmod r^2),
$$

where $c_r$ is represented between $0$ and $r^2-1$. The inverse is computed modulo $r^2$. The [lift identity](../PrimeFactors/TiltedOrbits.lean) makes the choice of lift immaterial because $ax^2\equiv tN\pmod r$. Changing the sign of the root negates its label. Sort the tuples by $(a,t,(b_r)_r)$.

For fixed weights the class modulo 24 is always $a+tN$. Hence each group has exactly one local sign bit for each nonzero $b_r$. Zero labels have no bit. Distinct sign words in a group give distinct CRT classes modulo $L$, and different groups cannot give the same triple. Each class has one prescribed representative $C$ in the interval $(U-LD-L,U-LD]$, where $U=\lfloor\max(aN+tP^2,aP^2+tN)/P\rfloor$ and $D=2H-2$. This is the bottom of the search interval.

### Which signs are allowed?

A comparison with $y=N/x\bmod r$ ties precisely when $x^2\equiv N\pmod r$. Thus the first unequal comparison is already known from the square tuple. At this prime select the root that makes $x<y$. It forces one output bit, unless its label is zero. In that case the orientation choice is invisible. All other root signs are free. If every comparison ties, all output bits are free too.

The group is a **union** of these possibilities over the tuples that produced its key. A word is allowed if it satisfies at least one of the one-bit requirements. An unrestricted tuple or two conflicting requirements on the same bit admit every word. Otherwise the only forbidden words fail every requirement at once. With $s$ active bits and $h$ distinct constrained bits, that leaves exactly $2^s-2^{s-h}$ outputs.

Place the constrained bits first, most significant, and choose the initial signs to fail all the requirements. In binary reflected Gray order $G(i)=i\mathbin{\mathrm{xor}}\lfloor i/2\rfloor$, the forbidden words occupy exactly the first $2^{s-h}$ positions. Start after those positions. For an unrestricted group start at zero. Each subsequent step flips the bit indexed by the number of trailing zeros in $i$. There is no scan of a rejected half and no set of previously emitted triples.

## Prepare the shifts before expanding the signs

Let $M$ be the product of the selected sieve primes. Use the [adaptive reflection](../experiments/tilted_pivot.py) with sign $\sigma\in\{1,-1\}$, endpoint $h=0$ or $D$ respectively, and CRT shift $0\le Z<M$. The shifted index is $x=\sigma i+h+Z$. Instead of computing all the local shifts again for each row, maintain

$$
F=\sigma C-L(h+Z).
$$

At a good selected prime $r$ use the local signed label $q$ modulo $r^2$. Put $w=m/r$ and

$$
d=\frac{q^2-4atN}{r^2},\quad z=d(w^2)^{-1}\bmod r,\quad
g=(48q)^{-1}\bmod r.
$$

The division defining $d$ is exact by stationarity. Let $\eta$ be zero when $g$ is a square and one otherwise. Use the lifted coordinate $q-L(zg+\eta)\bmod r^3$. Indeed, if $\sigma C=q+r^2e$ then $w^2(C^2-4atN)/m^2-d=2qe+r^2e^2$. The extra term in the quotient, multiplied by $Lg$, cancels $r^2e$ modulo $r^3$. The lifted coordinate is therefore independent of the chosen local representative.

For a failed selected prime any lift to $r^3$ is allowed because that coordinate already costs a failure. The resulting shift may differ there from the old arbitrary choice of zero. For an unselected prime keep the ordinary class modulo $r^2$. Combine these with $\sigma(a+tN)$ modulo 24. Choose the unique $F$ modulo $LM$ in $(V-LM,V]$ with

$$
V=U-LD\quad (\sigma=1),\qquad V=L-1-U\quad (\sigma=-1).
$$

These bounds give $0\le Z<M$ for either sign. The giant at offset $o$ is $u^{\sigma(a+tN)-F-Lo}$. If it matches baby label $y$, recover the original trace as $\sigma(F+L(o+y))$. For an equality modulo the entire product, check that this trace lies in $(U-L(D+1),U]$ before testing its quadratic. A proper gcd is itself a divisor even if the match is in the padding.

The largest good comparison prime equal to 3 modulo 4 depends only on $a$. The reflection decision therefore depends on one sign bit, or is always positive if there is no such prime. Split the group by that bit before starting the walk. Fixing a sign either satisfies a condition outright, in which case every remaining assignment works, or removes the condition. Keep every other condition. Skip a side with no surviving way to satisfy the union. There are at most two nonempty walks per group.

Each walk keeps a constant orientation. If the changed bit adds $d\bmod LM$ to $F$, the actual increment is either $d$ or $d-LM$, depending on whether the new label exceeds its upper endpoint. Multiply the running power by $u^{-d}$ or $u^{LM-d}$ accordingly. Precompute both possibilities in both directions for each moving bit. This costs one modular multiplication per Gray step. Each extra chunk needs one product with a common progression multiplier.

## Cost and checks

Write $S=\varphi(m)/2^k$ for the square tuples, $G\le S$ for the groups and $R$ for the distinct triples actually emitted. The preparation uses $S$ direction choices and $kS$ local label evaluations. The descriptor list holds $O(kS)$ integers before sorting. A balanced merge sort suffices in at most $S\lceil\log_2 S\rceil$ key comparisons, each on at most $k+2$ integers. The Python control uses its built-in sort. This is still substantial memory, and the approach requires the grouping pass before the first output.

| Setup count, base-two logarithm rounded up | $307\#/6$ | Through 311, omitting 2, 3, 17 and 41 |
| --- | ---: | ---: |
| Square tuples | 342.560932 | 342.515128 |
| Local label evaluations | 348.491669 | 348.422019 |
| Gauss quotient bound | 352.245681 | 352.196367 |
| Merge comparison bound | 350.982997 | 350.937193 |
| Initial powers and increments, at most $(4k+2)G$ | 350.503447 | 350.433992 |

There are $\sum_{r\mid m}(r-1)/2$ local root inverses, respectively 4,258 and 4,385. The shifted implementation needs another $2k+3$ inverses for slope and CRT constants, one per selected prime to normalize its quotient, and one inverse of the base. Per group it inspects at most $k$ coordinates and uses at most one more local inverse per good selected prime. With $W$ nonempty walks, $G\le W\le2G$, there are exactly $R-W$ steps and $R-W$ modular products after setup. Extra chunks, order certification, baby powers, joins, collision recovery and resulting divisor checks still cost work.

Run `python3 -m experiments.tilted_direct` for direct comparisons and `python3 -m experiments.tilted_direct_shift` for a [product-only replay](../benchmarks/tilted-direct.json). The latter uses $N=3{,}003{,}646{,}245{,}373{,}021$, $P=2^{26}$, $m=385$ and sieve primes 11 and 7. The input was chosen to exercise a merged row with a negative trace. Its 30 square tuples made 27 groups and 106 rows. The shifted walk used 29 walks, 241 setup powers, 77 modular products and 12 extra chunk products. The control also used 462 order gcds, 291 babies, 118 giants and 34,338 pair gcds.

The successful row combines remainders 2 and 107. Its weights are 11 and $-11$. The test at 11 fails, and 7 selects reflection. With $F=-317{,}317{,}044$ and shifted index 105 the trace is $-56{,}209{,}956$. A gcd returns **52,310,057**. Division gives **57,420,053**. Lean verifies primality, the product and both trace representations. This control uses more setup powers than outputs. The asymptotic accounting does not imply a speedup on a small example.

Lean also checks the local sign identities, the single-bit condition, splitting the union at the reflection bit and its complement, Gray-code injectivity and block coverage, the bit changed by a step, the power update, local lift invariance and the legal shift interval. The assembly of these arguments by the CRT, the Python traversal and its work counters are checked separately. The five-prime comparison above uses $N=2{,}605{,}801{,}920{,}100{,}037$ with primes 5, 7, 11, 13 and 17. Tests include overlapping requirements, zero digits, equal factor residues, negative weights and selections with no usable reflection prime.
