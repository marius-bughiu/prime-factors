# A shorter sign table for generating possible divisors

On 636,644,293,093, we generated exactly the same 2,700 allowed remainders with **114 direct Jacobi evaluations instead of 2,793**. The replacement uses 74 gcds, 74 modular inverses and 5,476 lifts using table lookups, including repetitions. The saving is in building the sign table. The output list remains large.

For the first modulus on each of the [two 2,048-bit examples](how-256-public-clues-bound-the-smaller-factor.md), the [earlier generator](generating-divisor-signs.md) would use more than $2^{989}$ direct Jacobi evaluations. The [Lean proof](../PrimeFactors/ShortJacobiTables.lean) bounds the new count by **less than $2^{511}$** on both. Even the square root of the modulus has at least 496 bits. Neither complete list was generated at that scale, and neither input was factored by this method.

## How to get all the allowed remainders

A public witness $U^2\equiv-d\pmod N$ with $d\equiv3\pmod4$ and $\gcd(d,N)=1$ forces every odd divisor $x$ of $N$ to have Jacobi sign $(x/d)=+1$. The problem is to enumerate all the positive classes modulo $d$, even when its factorization is unknown.

Write $B=\lfloor\sqrt d\rfloor$. Dirichlet approximation applied to $x/d$ gives integers $1\le b\le B$ and $t$ with $bx\equiv t\pmod d$ and $(B+1)|t|\le d$. Thus $|t|\le B$. For a unit $x$ the remainder cannot be zero since $b<d$.

The denominator $b$ might share factors with $d$. Set $g=\gcd(b,d)$, $h=d/g$ and $u=b/g$. Then $t=ga$ with $0<|a|\le B/g$ and $u$ is invertible modulo $h$. Each solution satisfies

$$
x\equiv u^{-1}a\pmod h,
\qquad
\left(\frac{x}{d}\right)=
\left(\frac{x\bmod g}{g}\right)
\left(\frac{u}{h}\right)
\left(\frac{a}{h}\right).
$$

This holds even if $g$ and $h$ have a common factor. For each distinct $g$ we need just two tables. One holds all signs modulo $g$ and the other holds signs through $\lfloor B/g\rfloor$ modulo $h$. We can use positive $a$ alone. For each of the $g$ lifts $y$ of $u^{-1}a$, emit $y$ when its sign is positive, emit $d-y$ when negative and skip zeros. Negation reverses the sign because $d$ is 3 modulo 4. Every allowed class occurs, possibly more than once.

## What the smaller tables cost

Group the $B$ denominators by their gcds and process them in increasing order of $g$. The sign tables for a group use at most $2B$ entries. Each denominator needs one inverse. Moving to the next numerator adds the inverse and conditionally subtracts $h$. Keep the remainder modulo $g$ in parallel by adding the corresponding precomputed remainders. Each subsequent lift adds $h$. After preparing the tables, the lift loops need only additions, comparisons, small sign operations and table lookups before collecting the outputs.

The sum of these table sizes is at most $2B\tau(d)$, where $\tau(d)$ counts positive divisors. We can do better for direct sign evaluations by sharing tables. Every positive divisor $g$ of $d$ up to $B$ occurs as a group, by taking $b=g$. If $g=ef$ is composite with $1<e,f<g$, both groups $e,f$ have already appeared. At the low modulus $g$, multiply the two earlier entries at $x\bmod e$ and $x\bmod f$. This includes repeated primes. Only modulus one and the prime groups need direct low tables. At $d=675$, sharing the tables for 9, 15 and 25 lowers direct calls from 100 to 51.

For $d<2^{1000}$ we have $B<2^{500}$, and $d$ has fewer than 1,000 different prime factors. This bounds direct calls at low moduli by $1+1000B$. At the high moduli the cost is at most $\sum_{g=1}^B\lfloor B/g\rfloor$. Grouping the indices by $2^j\le g<2^{j+1}$ gives at most $B$ calls in each of 500 groups. Lean proves $1+1500B<2^{511}$. The driver checks earlier groups to find a split and stores the low tables for reuse. There are at most $\tau(d)^2$ divisibility checks for splits and $B\tau(d)$ low entries, including the ones built by multiplication.

The first [archived moduli](../benchmarks/smoothed-character-witnesses.json) are 999 and 991 bits. The common cost of obtaining them was $2^{20}$ continued-fraction steps per input, followed by selection and the witness checks.

Each denominator visits $g\lfloor B/g\rfloor$ lifts. The total is at most $B^2\le d$ and more than $B^2/2$. This still takes linear work in the modulus. The [implementation](../experiments/short_jacobi_tables.py) removes duplicates in a set and sorts the surviving remainders for a search in increasing order. That extra storage can be linear too. No overall speedup over other factoring methods follows from reducing direct sign calls.

## A bounded search

We used 256 continued-fraction steps on $\sqrt{4N}$ with $N=636,644,293,093$ and the usual [modulus selector](../experiments/reciprocal_anchor.py). Step 129 supplied $d=5587$ and $U=368031214904$. The two gcd groups were 1 and 37. Their tables cost $74+1$ and $2+37$ symbols. Of 5,476 lifts, 5,328 emitted an answer, including 2,628 duplicates.

Assuming two 20-bit factors, the sorted classes led to 42,475 candidate integers before the first hit, counting the hit. Removing multiples of 2, 3 and 5 left 11,337 trial divisions, compared with 23,428 using that wheel alone. The older sign generator makes the same 11,337 divisions. The factorization is $695003\times916031$. The benchmark checks the two primes independently using ordinary Fermat search.

Run `python3 -m experiments.short_jacobi_tables` to reproduce the counts. The control compares the new classes with the old generator at every positive $d\equiv3\pmod4$ through 1,023 and at 5,587. The comparison work is excluded from both generators' operation counts.
