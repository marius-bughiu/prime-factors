# Under one seventh of the previous table budget

**The two search lists together now fit below $2^{404}$ entries in our calculation.** That is less than one seventh of the [earlier folded budget](tilting-the-factor-sum.md). Finding the two primes is still out of reach at this scale. Even building the public rows would take about $2^{403.56}$ iterations.

This is a comparison of two sufficient list sizes for a 2,048-bit product of two distinct 1,024-bit primes, with no supplied clues. It excludes the separate costs below. The new calculation uses a different modulus, merges repeated guesses and budgets the rare difficult cases separately. It does not show a sevenfold improvement in running time. No full-size search was run.

| Calculation | Base-two logarithm of combined list size |
| --- | ---: |
| [Folded search](tilting-the-factor-sum.md) | 406.778185 |
| [Shorter prefixes and merging](shorter-prefixes-for-rare-rows.md) | 404.116872 |
| [Finite smoothing](smoothing-the-tilted-row-count.md) | 404.042050 |
| Both limits on the omitted primes, below | 403.961195 |
| With the extra rounding used in the Lean check | 403.961196 |

## Where the last saving comes from

The search wants to know how many rows might lose many of their small-prime tests. To count those rows, the [rectangle argument](counting-exceptional-tilted-rows.md) keeps a prefix of primes and pays for two possible roots for every prime left out. A longer prefix costs more in the character-sum estimate. That trade-off is for the proof only. No hidden factor or prefix choice is an input to the search.

Use the [finite averaging argument](smoothing-the-tilted-row-count.md) with denominator 12 and 16 slices. Use the same letters $Z,W,C_0,R_k,R_r$ as in the count, including the smoothing adjustments. Write $z=Z$ for the area term, $x=C_0R_k$ for the error at the retained prefix and $A=C_0R_r$ for the error with all primes included.

Consider the case where the longest prefix with $x\le z$ leaves $s\ge1$ primes out and includes all primes below 128. Each omitted factor in the error product is at least 128. The first omitted factor would already push the error over $z$. Consequently

$$
A\ge128^s x,\qquad A\ge128^{s-1}z.
$$

Previously we replaced $z+x$ by $2z$ and used only the second inequality. That charged the largest possible error even when the first inequality forced it much lower. Use both at once. For $x\le z$ the key inequality is

$$
[64(z+x)]^7\le129^7 \max(x,z/128)\,z^6.
$$

For $x\le z/128$, use $64(z+x)\le129z/2$. For the other case, substitute $u=(128x-z)/127$ and $v=(z-x)/127$. Now $x=u+v$ and $z=u+128v$. Subtract the left side from the right and expand. All coefficients are nonnegative. The [Lean proof](../PrimeFactors/TiltedPrefix.lean) checks this polynomial and deduces

$$
2^s(z+x)\le\frac{129}{64}(A z^6)^{1/7}.
$$

Thus the multiplier of the second term in the four-term estimate falls from 4 to $129/64$. The endpoint cost, the case with no omitted primes and the case where even the small-prime prefix is too costly all retain their previous charges. The equality at $x=z/128$ explains why this particular interpolation leaves little room for rounding the multiplier down.

## What the numerical certificate checks

For $m=307\#/6$ use every prime from 19 to 307 in the sieve. The [shared table](shorter-prefixes-for-rare-rows.md) spans 2,410,320 complete periods. Let $A_j$ count positions in a period failing exactly $j$ tests and $G_j$ bound the number of records losing at least $j$ tests. If several consecutive levels have the same chunk count $c$, they can be priced together. Their cost is

$$
\left(\sum_{\text{group}}A_j\right)\left\lceil T/c\right\rceil
+ G_{\text{first level}}(c-c_{\text{previous}}).
$$

The first group starts with $c_{\text{previous}}=0$. Grouping leaves 17 rows. Round both counts **up** to multiples of $2^{360}$. Lean checks the span, all chunk sizes, the resulting total, the earlier totient plus height, and the strict factor of seven. The [replay](../experiments/tilted_prefix.py) independently regenerates the group inputs from the integer calculation and checks them against the Lean file.

The proof connecting the original row population to the four products still uses the paper derivation. The exact coefficient arrays and the schedule selection are computed outside Lean. The local shift, merged residue count, smoothed rectangle inequality, prefix inequality, schedule coverage and arithmetic comparison have separate Lean proofs. This version needs neither the Riemann hypothesis nor the external character-sum estimate used in the intermediate comparison.

## What the list sizes leave out

The [setup analysis](shorter-prefixes-for-rare-rows.md#what-setup-still-costs) still applies. All $\varphi(m)$ possible remainders must be generated, indexed and merged. Local tests, power construction, polynomial arithmetic, memory overhead and recovery also cost work. The order checks need fewer than $2^{215}$ power positions. Their alternative branch may use up to $2^{397}$ sum tests. A small replay at $3{,}237{,}567{,}400{,}261$ uses 88 shared entries and 24 giant records. It finds 1,750,009 and 1,850,029. This control uses direct comparisons and exercises a match in a second chunk.

Run `python3 -m experiments.tilted_prefix` to check the numbers and the control.
