# When a square outside the factor block splits the product

The first square that splits the 46-bit holdout occurs in **block 617**. The smaller prime lies in block **3,410**. The earlier block covers 4,989,784 through 4,990,161, over a million integers below the smaller factor. A residue filter that required the factors to have the block's chosen weights discarded this square. A filter that allows the weights to be redistributed kept it and reduced the integer square-root calls through that hit from **1,082 to 59**. These are zero-based block indices in an ascending scan. [Complete comparison](../benchmarks/quotient-strip-global-squares.json) · [Earlier weighted comparison](../benchmarks/quotient-strip-prime-sieve.json)

## How the square gives a factor

A block chooses positive coprime weights $u,v$ and a short interval of candidate sums $z$. If $xy=N$ and $ux+vy=z$, then $\Delta=z^2-4uvN=(ux-vy)^2$. The converse gives something more general. Any square $\Delta=t^2$ gives integers $A=(z-t)/2$ and $B=(z+t)/2$ with $AB=uvN$. The two numerators are even because $z^2-t^2$ is divisible by four. The primes of $N$ can split between $A$ and $B$ even if the chosen weights also split differently. For odd $N$, taking $\gcd(z-t,N)$ is equivalent to taking $\gcd(A,N)$. The search checks the recovered divisor by dividing the original product. This is the classical difference-of-squares step on a multiple of the input, used by Lawrence and Lehman. Here the block geometry chooses the multiplier and the candidate sums. The experiment asks which of those candidates can be discarded without delaying recovery. [Lehman's 1974 paper](https://doi.org/10.1090/S0025-5718-1974-0340163-2) · [Gcd proof, local sums and normalization](../PrimeFactors/QuotientStripGlobalSquare.lean) · [Global square search](../experiments/quotient_strip_global_squares.py)

For $N=45{,}249{,}671{,}261{,}437$, block 617 chooses $(u,v)=(189,104)$. Its label $z=1{,}886{,}189{,}322$ gives $\Delta=71{,}886^2$. Here $A=943{,}058{,}718=126\cdot7{,}484{,}593$ and $B=943{,}130{,}604=156\cdot6{,}045{,}709$. The weights have changed from $(189,104)$ to $(126,156)$ while their product stays 19,656. The original weighted test requires $\gcd(z,24)=\gcd(u+vN,24)$, but these two values are 6 and 1. The unrestricted pair $(A,B)$ passes. [46-bit input and expected primes](../benchmarks/modular-hyperbola.json) · [First factor events](../benchmarks/quotient-strip-global-squares.json)

The next useful square is in block 1,277. It passes the original weighted test modulo 24. Its assigned weights are $(150,91)$ and its actual multipliers on the prime factors are 105 and 130, which share a factor of 5. Requiring the original weighted sum modulo 5, or requiring $\gcd(z,uv)$ to divide $N$, discards this hit. Both requirements hold when $z=ux+vy$ with $xy=N$. With these extra filters the first square giving a divisor is in block 3,409, one block before the smaller prime. [Comparison of both stopping rules](../benchmarks/quotient-strip-prime-sieve.json) · [Weight gcd identity](../PrimeFactors/QuotientStripWeightPrimes.lean)

Both hits reduce to the **same multiplier and sum**. Dividing the first sum and its square root by 6, and the second pair by 5, gives $z=314{,}364{,}887$ and $t=11{,}981$ in both cases. The multipliers reduce to $19{,}656/6^2=13{,}650/5^2=546$. In fact $(z-1)^2<4\cdot546N\le z^2$, so the first sum above the square-root threshold at multiplier 546 already gives the factor. This explains how two widely separated blocks can produce the same factorization. [Checked arithmetic](../PrimeFactors/QuotientStripGlobalSquare.lean) · [Earlier proof about repeated multipliers](removing-scaled-multiplier-traces.md)

## Which residue checks preserve every square?

Write $K=uvN$. A table indexed by $(K\bmod24,z\bmod24)$ records whether any residue pair satisfies $A+B=z$ and $AB=K$ modulo 24. Of the 576 possible table entries, 168 admit a pair. Merely requiring $z^2-4K$ to be a square modulo 24 admits 288. At each of the odd primes 5, 7, 11 and 13, a square discriminant suffices for a pair because two is invertible modulo the prime. The search packs these four tests into one lookup. Every true integer square gives a pair and passes all five moduli, even when a prime divides one of the weights. [Table construction and independent enumeration](../experiments/quotient_strip_global_squares.py)

The same ascending scan ran on 99 products selected by prime ratio, 64 deterministically generated holdouts, and two previously certified controls. The scan took only $N$ as input. A separate check compared the ordered list of every perfect square and its gcd result with the raw scan, including results after the first recovered factor. All four square-preserving variants kept every such event. The original weighted modulo-24 filter missed two square occurrences on the 41-bit input and one on the 46-bit input. The latter changed the first factor block. [Cohort definitions](../experiments/quotient_strip_localization.py) · [Full operation counts](../benchmarks/quotient-strip-global-squares.json)

| Products | Raw roots through first hit / complete | Unrestricted pair modulo 24 | Pair modulo 24 and four odd primes |
|---|---:|---:|---:|
| 99 ratio-selected | 2,947 / 4,266 | 1,215 / 1,702 | 250 / 336 |
| 64 holdouts | 659 / 990 | 296 / 414 | 82 / 108 |
| 41-bit control | 202 / 2,463 | 77 / 957 | 13 / 140 |
| 46-bit holdout | 1,082 / 7,193 | 449 / 2,929 | 59 / 395 |

On the 46-bit input the four-prime version examines 618 blocks, makes 1,082 label lookups modulo 24 and applies the packed four-prime test 449 times through the first split. Of its 59 square-root calls, 56 have different discriminants. The complete scan examines 5,213 blocks and takes 395 roots on 353 different discriminants. All versions also compute block directions and bounds. For context, direct odd trial division in the same interval takes 644,576 remainder tests through the factor. These counts measure different arithmetic operations. [Global counters](../benchmarks/quotient-strip-global-squares.json) · [Direct remainder counts](../benchmarks/quotient-strip-prime-sieve.json)

For comparison, we ran the same residue checks on the 46-bit input in increasing multiplier order, using the sum intervals and parity conditions from Lehman’s theorem with $r=\lfloor N^{1/3}\rfloor=35{,}634$. That search visits 546 multipliers and reaches the same primitive square. Of its 801 candidate sums, 479 pass the ordinary pair test modulo 24 and **59** pass the four remaining primes. Both searches therefore take 59 discriminant square roots. Their other work differs. The reference implementation takes 1,092 square roots to construct the multiplier intervals. The block search uses 1,236 endpoint divisions and 2,589 comparisons to select directions. Both use the balanced-factor assumption to omit small-factor trial division. These counts establish no elapsed-time advantage over the classical method. [Exact endpoints and counters](../benchmarks/quotient-strip-global-squares.json) · [Lehman, Section 2](https://doi.org/10.1090/S0025-5718-1974-0340163-2)

## Independent products at four bit widths

We froze the draw rule for another 96 products, 24 at each width. Two separately labelled SHA-256 streams propose odd numbers of equal bit width. Exact trial division checks primality. The generator rejects equal primes, duplicate pairs and products short of the indicated width. The solver receives only the product. The table counts all blocks and discriminant square roots through the first recovered factor. The square-preserving filter tests ordinary factor sums modulo 24 and square residues modulo 5, 7, 11 and 13. [Generator and validation](../experiments/quotient_strip_width_holdout.py) · [All inputs, factors and first-hit positions](../benchmarks/quotient-strip-width-holdout.json)

| Product bits | Blocks, first global gcd | Roots, raw → square-preserving | Blocks until an in-block factor | Inputs with an earlier global recovery |
|---:|---:|---:|---:|---:|
| 24 | 444 | 642 → 53 | 485 | 5 / 24 |
| 30 | 1,719 | 2,442 → 138 | 2,018 | 4 / 24 |
| 36 | 6,769 | 9,860 → 463 | 9,037 | 13 / 24 |
| 42 | 27,522 | 40,318 → 2,206 | 32,802 | 10 / 24 |

The square-preserving filter kept every square and every successful gcd in the raw scan, including their order, on all 96 products. The first gcd recovered the factors earlier than the in-block rule on 32 products and in the same block on the other 64. Requiring the original weighted image modulo 24 delayed the first gcd on 13 products. These counts describe this sample. In particular they give no estimate of how soon a 2,048-bit input will yield a square. [Per-policy comparisons](../benchmarks/quotient-strip-width-holdout.json)

### How does the order compare with Lehman’s method?

Using the same 96 products and the same five residue filters, ascending multipliers took **2,063 discriminant square roots** through the first factor. Ascending blocks took **2,860**. The block search used fewer on 30 products, tied on nine and used more on 57. The starting multiplier and the placement of the sum interval both mattered. [Individual comparisons](../benchmarks/quotient-strip-width-holdout.json) · [Lehman’s sum intervals](https://doi.org/10.1090/S0025-5718-1974-0340163-2)

| Product bits | Discriminant roots, blocks | Discriminant roots, multipliers | Fewer with blocks / tie / fewer with multipliers |
|---:|---:|---:|---:|
| 24 | 53 | 36 | 5 / 6 / 13 |
| 30 | 138 | 117 | 10 / 1 / 13 |
| 36 | 463 | 299 | 7 / 1 / 16 |
| 42 | 2,206 | 1,611 | 8 / 1 / 15 |

On 59 products the two first hits reduced to the same multiplier and sum after removing a common scale. On seven products the first block hit gave a smaller reduced multiplier than the first Lehman hit. Its sum lay above Lehman’s interval at that multiplier on all seven. For example, on $8{,}523{,}649=2{,}287\cdot3{,}727$, the block search found a square at multiplier 15 and sum 22,616. The increasing-multiplier search reached its first square at multiplier 104 and sum 59,547. The two searches took three and one filtered discriminant square roots respectively. [Inputs, stopping positions and search rules](../experiments/quotient_strip_width_holdout.py)

There was also a cost to locating the sums. Over the 96 products the reference multiplier search used 204,482 square roots to construct its intervals. The block search made 72,908 endpoint divisions and 85,521 divisions to update its neighboring fractions. The measured counts do not establish a running-time advantage for either order. [Recorded setup work](../benchmarks/quotient-strip-width-holdout.json)

## Removing a common scale

A further check uses $c=\gcd(z^2,K)$. If $A+B=z$ and $AB=K$, writing $A=ga$ and $B=gb$ with $\gcd(a,b)=1$ gives $c=g^2$, since $a+b$ is coprime to $ab$. A nonsquare $c$ rejects the candidate. For square $c$, testing $\Delta/c$ can use smaller operands. Through the first 46-bit hit this costs 59 gcds, 31 square roots to check $c$, and 37 remaining discriminant roots. That is 68 total root calls compared with 59 before adding the gcd step. Over the complete scan the corresponding totals are 476 and 395. The receipt records arithmetic counts for this trade-off. An elapsed-time comparison would also need the operand sizes and the cost of the added gcds. [Content check and counters](../benchmarks/quotient-strip-global-squares.json)

These experiments improve the stopping rule on bounded products. The existing lower bounds for blocks strictly below the smaller prime concern a search that accepts a factor in the current block. With the ordinary start, a separate proof shows that the first $2^{333}$ blocks contain no square when the factor ratio is at most 5/4. The same holds if the larger factor has at most 1,024 bits and $2^{2047}+2^{1702}\le N<2^{2048}$. An implementation given the factor widths can choose a later starting point. The cost of reaching the first square after that stretch remains open. The experiments provide no runtime estimate for finding such a square on a 2,048-bit input. Replay with `python3 -m experiments.quotient_strip_global_squares` and `python3 -m experiments.quotient_strip_prime_sieve`. [What stronger sieves leave](how-many-false-squares-survive-small-prime-tests.md) · [Scope of the sweep bounds](how-many-square-tests-survive-a-factor-interval-sweep.md)
