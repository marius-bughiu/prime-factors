# Skip more than half of the starting rows

We can start with **51.56% fewer rows** by removing 17 and 41 from the list of primes used to guess a factor's remainder, and adding 311. Each row then has to cover a longer interval. After that cost is included, the combined size bound for the two search tables falls by **14.77%**. It still allows about $2^{402.92}$ entries for a 2,048-bit product of two distinct 1,024-bit primes.

The [Lean proof](../PrimeFactors/TiltedSwap.lean) compares the actual starting row counts for every input in scope. The 14.77% compares upper bounds. The small example below shows that reducing the number of rows can even increase the work of a direct comparison.

## Where the rows went

Let $N=pq$ be the only numerical input apart from the size promise. The old modulus $m_0$ was the product of the primes from 5 through 307. Set

$$
m=\frac{311m_0}{17\cdot41}.
$$

Check $\gcd(N,12m)=1$. All primes here are much smaller than the promised factors. The [initial traversal](tilted-orbits.md) tests one representative of each pair $j,N/j$ of invertible residues. With $k$ distinct odd primes the exact number of representatives is either $\varphi(m)/2$ or $(\varphi(m)+2^k)/2$. The extra term accounts for the possibility of equal residues.

The old modulus has 61 primes, the new one 60. The ratio of their unit counts is

$$
\frac{\varphi(m)}{\varphi(m_0)}=\frac{310}{16\cdot40}=\frac{31}{64}.
$$

Even adding every possible tie on the new side and none on the old side leaves less than 48.44% of the earlier starting rows. The new upper bound is about $2^{401.52}$. Each public direction still serves many rows. There are at most $\varphi(m)/2^{60}$ square remainders, down just 3.125% from the earlier slope allowance. Constructing the digit tables takes 8,770 local inverses and 60 CRT coefficients. The full traversal uses fewer than 1.004 digit choices per output at the upper bounds.

## Paying for longer intervals

Use the [same weight geometry](hexagonal-tilted-weights.md), now with $R=\lceil\sqrt{3m/16}\rceil$, $P=2^{1024}$ and $L=24m^2$. There are at most 821 Gauss divisions per slope. The signed search length is $2H-1$ where

$$
H=1+\left\lceil\frac{\lfloor103RP/(50L)\rfloor}{2}\right\rceil .
$$

Shortening $m$ makes $L$ much smaller, so this length **increases**. The 56 selected primes are now the primes from 19 through 311 except 41. Their product $M=m/(5\cdot7\cdot11\cdot13)$ is larger than before. After allowing the [adaptive reflection](let-each-row-choose-its-direction.md) and every shift below $M$, we need 2,248,560 complete periods. The padded length is below $2^{413}$ and above the old order limit.

The [order proof](../PrimeFactors/TiltedUnordered.lean) now accepts any stride with a checked decomposition and a matching test for short returns. For this stride use a rectangle with $2^{207}$ by $2^{206}$ positions, represented by two lists. Over the same 450 fixed prime bases this costs fewer than $2^{217}$ power positions and fewer than $2^{216}$ trial-divisor positions. Factoring the stride takes 124 known prime entries, and a return at most $2^{413}$ contributes at most 413 more. This keeps the stripping bound at 241,650 probes. A short return at every base still yields a proper gcd or a combined order restricting the ordinary sum search to at most $2^{397}$ values.

We recompute the [three estimates for exceptional rows](which-weights-can-the-search-return.md) and take their minimum at each failure threshold. The [six-prime correction](six-large-primes-in-the-error-bound.md) uses $312/128$ in place of $308/128$ for the largest possible loss per clipped prime. [Lean checks that the same discount still suffices](../PrimeFactors/TiltedClipping.lean). In particular the character bound is recomputed for the new list of primes. No sign of either unknown factor is supplied.

## Why these primes?

Here are three choices with the same 311 cutoff and 56 local tests. All numbers are base-two logarithms of upper bounds. The final column includes upward rounding of the groups checked in Lean for the chosen schedule.

| Prime list | Starting rows | Both lists |
| --- | ---: | ---: |
| Original, through 307 | 402.560932 | 403.152525 |
| Through 311 except 17 and 29 | 402.029701 | 402.978349 |
| Through 311 except 17 and 37 | 401.667131 | 402.920816 |
| Through 311 except 17 and 41 | 401.515128 | 402.921971 |

The choice with 37 gives a slightly smaller table estimate. We chose 41 because it saves roughly 10% of the starting traversal compared with 37 at a table cost of about 0.08%. No optimality claim is needed. The shared table itself grows from about $2^{401.01}$ to $2^{401.65}$ entries, while the row-dependent list drops from $2^{402.78}$ to $2^{402.15}$.

[Lean](../PrimeFactors/TiltedSwap.lean) checks the primes, totient ratio through the row comparison, geometry parameters, order alternatives, shared table counts and arithmetic on ten groups. The [integer calculation](../experiments/tilted_swap.py) and the earlier paper argument supply the exceptional-row bounds used as inputs. Multipoint evaluation, handling collisions, indexing, preparing powers and checking candidates still take work. No full-size tables were built.

## A small comparison that goes the other way

Use $N=644,000,024,055,000,209$, $P=2^{30}$ and selected primes 13 and 11. For this small analogue replace 5 and 7 by 17 in the original modulus 5,005. This gives 2,431. The same product-only search recovered both factors in both cases.

| Work | Modulus 5,005 | Modulus 2,431 |
| --- | ---: | ---: |
| Starting rows | 1,448 | 964 |
| Distinct weight calculations | 180 | 240 |
| Gauss divisions | 834 | 1,080 |
| Order checks | 286 | 572 |
| Shared powers | 203 | 391 |
| Row-dependent powers | 1,472 | 1,136 |
| Direct pairwise gcds | 298,816 | 444,176 |

The two lists shrink in total from 1,675 to 1,527 entries. The direct comparison multiplies the list sizes, and their product grows. This illustrates why a smaller table bound alone cannot establish a speedup. The new hit satisfies

$$
93\cdot800,000,011+15\cdot805,000,019=59,951,993,940+24\cdot2431^2\cdot187 .
$$

Run **python3 -m experiments.tilted_swap** for the [replay and group comparison](../experiments/tilted_swap.py). The standard benchmark certifies the factorization independently. [Tests](../tests/test_tilted_swap.py) include the larger order requirement and the tradeoff between the two prime choices.
