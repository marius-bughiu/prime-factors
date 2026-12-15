# How 256 public clues bound the smaller factor

On two 2,048-bit examples, **less than 1%** of the starting integers can pass all 256 tests. Lean checks the bounds without listing those integers. Neither example was factored by this method. The bottleneck is finding the survivors, even when we can prove there are relatively few of them.

The [lower bound on false positives](how-many-composites-pass-all-256-tests.md) shows that even removing all perfect squares still leaves at least $2^{726}$ composites on both inputs. A separate calculation there explains why this upper bound cannot identify empty blocks.

Assume $N=pq$ with $p\le q\le M=2^{1024}-1$ and $N$ coprime to 60. Count every integer from $\lceil N/M\rceil$ through $\lfloor\sqrt N\rfloor$ that is coprime to 60. This removes multiples of 2, 3 and 5, but includes composites. Every percentage in the table uses this same starting count for its column.

| Upper bound on the share passing | Fresh | Crossed |
| --- | ---: | ---: |
| [Previous estimate with 16 tests](sixteen-tests-for-the-smaller-factor.md) | 8.5580% | 6.1590% |
| New estimate with the same 16 tests | 6.0243% | 5.9136% |
| All 256 tests, counting 16 progressions | 2.4213% | 1.0780% |
| **All 256 tests, counting two longer progressions** | **0.8864%** | **0.6521%** |

The middle rows are integer calculations showing the separate effects of smoothing and adding tests. The last row has two complete Lean proofs. Its ceilings still allow roughly $4.46\times10^{304}$ and $5.84\times10^{304}$ integers. These are upper bounds. They give neither a measured density nor a running-time guarantee.

## What the product tells us

Each clue consists of two integers $D,U$ such that $D\equiv3\pmod4$, $\gcd(D,60N)=1$ and $U^2\equiv-D\pmod N$. The same congruence holds modulo the unknown factor $p$. [Quadratic reciprocity](../PrimeFactors/ReciprocalDivisorClasses.lean) then forces the Jacobi symbol $(p/D)$ to be $+1$. A negative or zero sign eliminates an integer. A positive sign alone cannot certify that it divides $N$.

For each [input](../benchmarks/reciprocal-anchors.json) we used $2^{20}=1,048,576$ continued-fraction steps of $\sqrt{4N}$. The [selector](../experiments/reciprocal_anchor.py) checks negative norms, tests gcds, divides out squares of odd primes through 251, and stores eligible distinct moduli. It sorts these and takes the first 256 that are coprime to all earlier choices. Modular inverses adjust the witnesses for removed squares. The search used no factors or supplied remainders. There is no guarantee this budget will produce enough small moduli on another product.

## Why the upper bound improves

Suppose a progression has length $L$ and step $s$ coprime to the moduli. Let $h$ count positions that pass all $k$ tests. Instead of cutting each character sum off sharply, count pairs $0\le x<A$, $0\le y<B$ at the argument $\mathrm{first}+s(x+y-B)$. Choose an integer $C\ge2$, $B=\lceil L/(C^2-1)\rceil$ and $A=L+B$. Each original index $j$ appears exactly $B$ times, once at $(j+B-y,y)$ for each $y$. Extra positions around the ends contribute nonnegative weight to the squared sum below.

1. For the proof only, [remove all square factors](../PrimeFactors/SquarefreeCharacter.lean) from each $D_i$. Each remaining $d_i$ is odd, squarefree and still 3 modulo 4. Every original positive sign remains positive. No factorization of $D_i$ is needed to evaluate the bound.
2. For an odd squarefree modulus $d>1$, [the complete correlation calculation](../PrimeFactors/JacobiEnergy.lean) proves that the Jacobi character $\chi$ has mean zero and satisfies
   $$
   \sum_{v\bmod d}\left(\sum_{u\bmod d} f(u)\chi(v+u)\right)^2
   \le d\sum_{u\bmod d} f(u)^2.
   $$
   At a prime the correlation between different shifts is $-1$ and a shift with itself contributes $d-1$. The Chinese remainder theorem carries the inequality through coprime products.
3. [Discard complete periods and apply Cauchy–Schwarz](../PrimeFactors/SmoothedJacobi.lean). The absolute character sum on the rectangle is at most $\sqrt{dAB}$. This works for individual moduli and for every pair because the reduced moduli remain pairwise coprime.
4. Sum $(1+\sum_i\chi_i)^2$ over the rectangle. Every passing position contributes at least $B(1+k)^2$. Write $r_i=\lceil\sqrt{D_i}\rceil$, $S=\sum_i r_i$ and $T=\sum_i r_i^2$. Expanding, using $A\le C^2 B$, and dividing by $B$ gives the [checked inequality](../PrimeFactors/SmoothedCharacterWindow.lean)
   $$
   h(1+k)^2\ \le\ (1+k)A+C(2S+S^2-T).
   $$

This avoids a statistical independence assumption and proves the needed character bound inside Lean. Every separate progression incurs a copy of the second term. Covering the 16 allowed remainders modulo 60 by the two remainders 1 and 5 modulo 6 admits some extra multiples of five into the estimate. Paying the second term only twice more than offsets that cost here. We round each length up to $\lfloor(\mathrm{hi}-\mathrm{lo})/6\rfloor+1$ and try integer $C$ from 2 through 64. The final choices are 2 and 3. Lean checks the resulting inequalities against the exact count of starting integers, including both endpoints.

## How much work remains

In an ordinary scan we may need up to 256 Jacobi evaluations per starting integer before trying division on survivors. A failure lets us stop early for that integer. Even one Jacobi evaluation may cost more than an ordinary divisibility check. The argument does not tell us how to jump directly to a passing integer.

A smaller example makes that distinction visible. At $N=163,364,025,289$ with a 19-bit factor cap, 2,048 continued-fraction steps supplied 24 clues. Testing each remaining integer in turn took 48,981 Jacobi evaluations. Of 24,692 starting integers, 17 passed. Any square coprime to all the moduli passes automatically. Checking the 17 survivors removed 16 squares, leaving 330,017. One division gave 495,017. The separate benchmark uses ordinary Fermat search and certifies the two primes and their product in Lean.

## Reproduce the result

After `lake build`, run `python3 -m experiments.smoothed_character_window --verify` to check the [saved roots](../benchmarks/smoothed-character-witnesses.json), both exact interval bounds and the small example. Add `--refresh` to repeat the two million-step searches from the products. The [generator](../experiments/smoothed_character_window.py) publishes the checked Lean files under `build/site/proofs/`. Each proves that the true smaller factor belongs to the filtered set and that the stated fraction bounds its size. The progress page links both proofs.
