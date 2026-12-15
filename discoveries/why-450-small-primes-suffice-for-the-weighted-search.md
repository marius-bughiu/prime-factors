# Why 450 small primes suffice for the weighted search

The [polynomial search](skipping-the-full-weighted-table-scan.md) sometimes asks for a new random starting value. We can remove that uncertainty. For **every** product of two distinct 1,024-bit primes with 2,048 bits, try the 450 primes from 2 through 3,181 as starting values, in order. **At most one of them needs the full weighted search.** The proof uses the product and the size promise alone.

This does not bring general 2,048-bit factoring within reach. Even choosing a starting value can involve enormous tables. The main search still has about $2^{407}$ entries. The improvement is a finite deterministic guarantee for this construction.

## What a short cycle tells us

Let $N=pq$ with $p<q$. The weighted search uses a known stride $L=24m^2$ and a shared table of length $H=11\cdot2^{402}$, with $m=1705\cdot293\#/6$. The symbol $293\#$ denotes the product of primes through 293. Each small starting value $u$ is coprime to $N$. Put $v=u^L\bmod N$.

Suppose we find $1\le h\le2H$ with $v^h=1\bmod N$. The previous method found the order of $u^h$ by removing prime factors from $L$. This time **keep the multiplier $h$**. We know $u^{Lh}=1$ and can factor $h$ by trial division through $\lfloor\sqrt h\rfloor$. The 130 prime factors of $L$, counted with repetitions, are known already.

Start with $d=Lh$. For each prime factor $r$ in the list, calculate $\gcd(u^{d/r}-1,N)$. A proper gcd finishes the search. If the gcd is $N$, remove that copy of $r$ from $d$. A gcd of one means both local orders need the current power of $r$. After the [stripping procedure](../PrimeFactors/TiltedStripping.lean), either we have split $N$ or we know the exact same order $d$ modulo both primes.

Combine every such $d$ using the least common multiple $D$. Because $D$ divides both $p-1$ and $q-1$,
$$
D^2\mid(p-1)(q-1)=N+1-(p+q).
$$
Once $D\ge2^{310}$, check the at most $2^{405}$ sums $T<2^{1025}$ congruent to $N+1$ modulo $D^2$. The true sum makes $T^2-4N$ a square. Check the resulting divisors exactly.

## Why the list cannot run out

Suppose every starting value gave a short cycle and none of the gcds split the product. Then every one of the 450 primes raised to $D$ is 1 modulo $p$. Every product of 85 distinct primes from the list has that property too.

* Each product is at most $4096^{85}=2^{1020}<p$. Different subsets therefore give different residues, by unique prime factorization.
* The polynomial $X^D-1$ has at most $D$ roots in the field modulo $p$.
* There are $\binom{450}{85}>2^{310}$ such subsets.

Consequently $D>2^{310}$. The algorithm never constructs those subsets. The [prime list and counting proof](../PrimeFactors/TiltedPrimes.lean) specializes the project's [earlier product count](../PrimeFactors/WideModulus.lean). The [combined theorem](../PrimeFactors/TiltedDeterministic.lean) proves that a list of short returns must supply enough information, even if no individual order reaches the threshold.

## How to avoid 450 full searches

Use baby steps and giant steps **modulo the whole product** before testing local matches. Take $s=2^{203}$ and $t=11\cdot2^{200}$, so $st=2H$. Store $v^k$ for $0\le k<s$ and look up $v^{sj}$ for $1\le j\le t$. A match gives $h=sj-k$. Every integer in $[1,2H]$ has this form. Keeping the largest $k$ for a repeated key gives the smallest positive return in that block.

If there is no such match, a gcd with $v^h-1$ can no longer equal $N$ anywhere in the interval. Any nonunit difference immediately gives a proper divisor. If all differences are units, the [batched search](skipping-the-full-weighted-table-scan.md) is guaranteed to work. In either case we stop with this starting value.

The [power table proof](../PrimeFactors/TiltedBSGS.lean) also checks an alternative to the linear local scan. Evaluate $\prod_{k=0}^{s-1}(X-v^k)$ at the $t$ giant powers. If all values are units, the linear checks would all pass. Otherwise scan the $s$ differences for any flagged giant to obtain a proper divisor. This last guarantee uses the exact rectangular coverage, so no extra out-of-range match can interfere.

## Costs at the target width

| Work | Bound or measured setup |
| --- | ---: |
| Generating the 450 primes by trial division | 24,935 small trial tests |
| Whole-product power positions per attempted base | $38\cdot2^{199}$ |
| Total positions over all 450 attempts | Less than $2^{214}$ |
| Trial divisor cutoff for any returned $h$ | Less than $2^{204}$ |
| Prime factors to strip from one $Lh$, with repetitions | At most 536 |
| Power and gcd probes for stripping across all attempts | At most 241,200 |
| Ordinary sum checks if the combined order is large | At most $2^{405}$ |
| Full weighted searches | At most one |

Table positions count powers to generate and store or look up. There is also one stride exponentiation per attempted base, plus comparisons, sorting or dictionary operations, divisions to remove repeated factors of $h$, and gcds and divisions to update the least common multiple. Space for the power table can be reused. The first base with no short return requires up to $2H$ local checks or the polynomial alternative above. The subsequent weighted search has its own [row setup and polynomial costs](skipping-the-full-weighted-table-scan.md). The bounds apply before any user-imposed budget. No such full-sized tables were built.

## Small examples and checks

For **11,645,436,241**, take $m=7$, $P=2^{17}$ and $u=2$. Then $L=1176$, $H=30$ and $h=37$. The previous search obtained order 24 for $u^{37}$ and requested a retry. The full order of $u$ is 888 at both primes. Now $888^2>2P$, and the only possible sum is
$$
(N+1)\bmod 888^2=218450.
$$
One sum test gives $92,353\times126,097$. The selector made 51 scalar modular multiplications and 15 gcds in total. The independent Fermat benchmark takes 1,311 steps.

For **6,541**, a deliberately loose cap of $2^{17}$ and a shifted list starting at 19 demonstrate the combination step. The two consecutive prime bases 19 and 23 give orders 15 and 10. Neither reaches the small test threshold 27. Their least common multiple is 30. The sum 242 gives $31\times211$. A different control, $1,082,401$, starts at 2 and splits by gcd at the second base.

Run `python3 -m experiments.tilted_deterministic`. The [small driver](../experiments/tilted_deterministic.py) uses $\lceil\sqrt{2P/H}\rceil$ as the small-scale threshold, a square power table with a checked final partial block, and the direct local scan after a whole-product miss. It checks all 7,660 bounded power tests against direct enumeration on the specified small ranges and verifies the recovered orders independently using the known factors afterwards.

On the same 168 equal-width products as before, 13 were squares. All 155 nonsquares went straight to the batched search at base 2. There were 58 exact matches and 97 polynomial splits. Choosing the base added **4,513 scalar modular multiplications and 1,395 gcds**, including deliberately repeated setup. The combined totals were 68,576 scalar modular multiplications, 17,239 packed integer products and 15,500 gcds. These samples show the cost of the guarantee. They provide no evidence of a general elapsed-time advantage.
