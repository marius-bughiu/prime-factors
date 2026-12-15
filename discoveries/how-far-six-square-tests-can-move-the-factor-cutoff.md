# How far six square tests can move the factor cutoff

For **2,551,993**, the first 45 Fermat midpoints can be skipped. The product tells us that the only possible offsets in the first block of 72 are 46, 54, 64 and 72. At the first one, $1643^2-2{,}551{,}993=384^2$. Subtracting and adding 384 gives **1,259 × 2,027**. Ordinary Fermat needed 46 square tests. A parity check alone reduced that number to 23.

This is a small modular sieve. The point of the [Lean result](../PrimeFactors/FermatGeometry.lean) is a guarantee about the **factor interval after a miss**, including all rounding. It combines the project's [local midpoint tests](counting-local-midpoints.md) and its [exact exclusion rule](what-a-missed-square-test-removes-from-the-factor-interval.md).

## Which positions to test

Let $N=pq$ for odd $p<q$ with $3\nmid N$. Testing divisibility by 2 and 3 checks the coprimality assumption. The true midpoint $h=(p+q)/2$ satisfies $h^2-N=((q-p)/2)^2$. Therefore $h^2-N$ must be a square modulo both 16 and 9.

* Modulo 16, $h^2$ repeats after eight steps. Exactly two of the eight midpoint residues survive for every odd product.
* Modulo 9, either two or three of the nine midpoint residues survive when $3\nmid N$.

For a surviving pair of residues $a$ modulo 8 and $b$ modulo 9, use $9a+64b$ modulo 72. Shift to the first position in the search interval, sort the four or six offsets and add 72 for each later block. This takes 17 small residue checks at setup with fixed square tables, followed by at most six combinations. The search directly visits the selected positions. Lean proves that a fully missed collection of blocks is equivalent to missing all the corresponding ordinary Fermat tests. This sieve is one small choice among many possible modular filters.

## Why this removes more than three times as many integers

Put $s=\lfloor\sqrt N\rfloor$. For a nonsquare product start at $s+1$. If the first $j\ge1$ consecutive positions have been ruled out, the true midpoint must be at least $s+j+1$. Thus the following number of consecutive integers above $s$ can be excluded as the larger factor.

$$
E(j)=j+1+\left\lfloor\sqrt{(s+j)^2-N+2(s+j)}\right\rfloor .
$$

This costs one extra square root to evaluate the final cutoff on either side of the comparison. The quantity inside the root is one below the next discriminant, so we keep a factor found at the next midpoint.

For **any** integer multiplier $a\ge1$, the proof gives

$$
k\ge a^2(j+1)\quad\Longrightarrow\quad E(k)>aE(j).
$$

Indeed, the expression inside the root at $j$ lies between $2sj+j^2$ and $2s(j+1)+(j+1)^2$. The lower bound at $k$ is at least $a^2$ times the upper bound at $j$. The floor of the later root is therefore at least $a$ times the earlier one. The term $k+1$ makes the final inequality strict.

With $b\ge1$ complete blocks the budget is at most $6b$ square tests. We cover $72b$ positions. Since $72b\ge9(6b+1)$ and $72b\ge4(12b+2)$, the resulting exclusion count is **more than triple** that after $6b$ ordinary misses and **more than double** that after even $12b+1$ positions. The latter allows a parity-only scan every free skip through its next possible test. These are counts of integers before applying other filters.

## Checks at two scales

The [experiment](../experiments/fermat_geometry.py) checks all 48 eligible product classes modulo 144 at all 72 starting phases against direct square residues. Across 204 pairs of primes $31<p<q\le251$ of the same bit width whose product fills twice that width, the ordinary, parity-only and filtered searches used 444, 297 and 206 discriminant roots. The first filtered test found the factors for 202 pairs.

For the [synthetic 2,048-bit product](../benchmarks/sparse-product-positions.json) the offsets from $s$ are 11, 25, 43 and 65, repeated every 72. All four searches below missed.

| Method | Discriminant roots | Positions covered | Exclusion count relative to ordinary |
| --- | ---: | ---: | ---: |
| Consecutive | 252 | 252 | 1 |
| Parity only | 252 | 504 | 1.414 |
| 42 filtered blocks | 168 | 3,024 | 3.461 |
| 63 filtered blocks | 252 | 4,536 | 4.239 |

The last row removes about $2.46\times10^{-152}$ of the integers from $s+1$ through $2^{1024}-1$. The remaining count still needs 1,022 bits. The earlier cutoff comparison counted only odd integers coprime to five auxiliary primes. Here all integers in the interval are counted. The extra setup and root counts give no elapsed-time guarantee.

Run `python3 -m experiments.fermat_geometry` to reproduce the measurements. The independent replay of all 4,536 positions is excluded from the search counts.
