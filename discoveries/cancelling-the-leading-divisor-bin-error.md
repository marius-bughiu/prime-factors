# Can two bins cancel the average error and reveal the prime sum?

Two bins chosen from the product alone can cancel the largest term in their average divisor sums while retaining the desired sum $p+q$. At $77$, one such rule gives $121/7$, whose nearest even integer is $18=7+11$. On all **903** products of distinct nine-bit primes, the same rule rounded to the wrong sum. Its median absolute error was **38.69 times the true prime sum**, even with exact readings. The cancellation tells us which bins are compatible. A bound on the remaining error would be needed to recover factors reliably. [Lean classification](../PrimeFactors/UnitBinBias.lean) · [Exact measurements](../benchmarks/divisor-bin-bias.json)

## What we subtract from a bin

A bin collects the divisor sums $\sigma(d)$ for degrees $d\le X=4N$ with a chosen residue modulo $m$. If the available measurement uses $\sigma(d)-d-1$ for $d\ge2$, one can restore the sum of $d+1$ over those degrees by an arithmetic progression and include $\sigma(1)=1$ where appropriate. [Fourier bin identity](../PrimeFactors/DivisorGridControls.lean)

Write each degree as $d=hu$, where $h=2^i3^j$ contains all its factors of two and three. Then $\sigma(d)=\sigma(h)\sigma(u)$. Subtract the reference $\sigma(h)(u+1)$ for $u>1$, or $\sigma(h)$ for $u=1$. Every prime $u$ now contributes zero without a primality test. At $u=N=pq$ with distinct primes above three, what remains is $\sigma(h)(p+q)$. Each other composite contributes $\sigma(h)(\sigma(u)-u-1)$. [Divisor-sum multiplicativity](https://dlmf.nist.gov/27.3.E1) · [Reference and measurement implementation](../experiments/divisor_bin_bias.py)

The reference can be computed from the cutoff and the bin alone. For a residue $r$ coprime to $m$, enumerate $h=2^i3^j\le X$ coprime to $m$. For each $h$, the possible $u$ satisfy $u\equiv r/h\pmod m$. Inclusion–exclusion over $1,2,3,6$ removes multiples of two and three. This takes at most four arithmetic-progression sums per $h$, with $O((\log X)^2)$ choices of $h$. Compute the correction at $u=1$ once per eligible $h$. At 77 the chosen two bins used 232 progression sums in total. Their full divisor sums differed by 300 and their references differed by 179, giving 121. [Exact reference checks](../tests/test_divisor_bin_bias.py)

Lean also checks that these progression sums give exactly the same reference as visiting every degree, including the special term at $u=1$. At cutoff $D=4N$ for a 2,048-bit input, at most 16,810,000 progression evaluations suffice for one bin. Computing the true divisor mass in that bin is a separate cost. [Exact evaluation and operation bound](../PrimeFactors/UnitBinReference.lean)

## Two rules chosen before measuring

* **Opposite residues modulo 13.** Add the bin at $4N$ and subtract the one at $-4N$. For $N$ coprime to 78, the coefficient on $p+q$ is seven.
* **Periods 13 and 26.** Give the bin at $4N$ modulo 13 weight three and the bin at $-N$ modulo 26 weight minus eight. The coefficient on $p+q$ is 21. [Target weights and cancellation identities](../PrimeFactors/UnitBinBias.lean)

Divide each exact centered measurement by its target coefficient to estimate $p+q$. At 77 the target contributed $7\cdot18=126$ to the first measurement. The other composites contributed $-5$. The observed 121 therefore missed the true sum by $-5/7$ after division. Rounding selected the right integer here. The input alone supplied no bound placing that error below one. [Worked values](../benchmarks/divisor-bin-bias.json)

| Product population | Rule | Unique nearest even integer equals $p+q$ | Median absolute error divided by $p+q$ |
| --- | --- | ---: | ---: |
| 28 small products | Opposite residues modulo 13 | 1 of 28 | 0.97 |
| 28 small products | Periods 13 and 26 | 0 of 28 | 2.54 |
| 903 nine-bit prime pairs | Opposite residues modulo 13 | 0 of 903 | 38.69 |
| 903 nine-bit prime pairs | Periods 13 and 26 | 0 of 903 | 522.02 |

The small group contains every pair of distinct primes from 5 through 31 whose product is coprime to 13. The larger group contains every pair of distinct primes from 257 through 509 and was evaluated with the same fixed rules. All readings here are exact unrounded integers. To obtain them for the comparison, a shared sieve performed **14,331,119 additions** through degree 1,024,108, including the target degrees. The fast reference computation only pays for the part being subtracted. [Census, work counts and exact fractions](../benchmarks/divisor-bin-bias.json)

An earlier experiment selected residues 6 modulo 13 and 7 modulo 12 after inspecting actual divisor sums at $437=19\cdot23$. Its off-target sum of **uncentered** composite divisor sums was exactly zero. Applied to the same bins, the reference described here gives a **centered** off-target sum of $+1244$ in weighted divisor-sum units, before division by the target coefficient seven. Applying the original uncentered rule unchanged gave a nonzero off-target sum on all 429 nine-bit products where it retained the target, including all 20 with the same residues as 437. [Original worked example](when-uncancelled-divisor-terms-sum-to-zero.md) · [Fixed-rule comparison](../benchmarks/divisor-bin-bias.json)

## Why the leading terms cancel

For a fixed positive modulus $m$ and a fixed unit residue, the centered bin mass divided by $X^2$ tends to $(\zeta(2)A(m)-B(m))/2$, where

$$
A(m)=\frac1m\prod_{p\mid m}(1-p^{-2}),\qquad
B(m)=\frac1m\prod_{p\in\{2,3\},\ p\nmid m}(1-p^{-2})^{-1}.
$$

For the full divisor sum, write $d=ab$ and sum the divisor $b$. Each $a$ coprime to $m$ selects one residue $b\equiv r/a\pmod m$. Its progression sum divided by $X^2$ tends to $1/(2ma^2)$, with the summable upper bound $1/a^2$. Summing over $a$ coprime to $m$ gives $\zeta(2)A(m)/2$. For the reference, fix an eligible $h$. Its allowed $u$ have density $m^{-1}\prod_{p\in\{2,3\},\,p\nmid m}(1-1/p)$. Their sum of $u+1$, weighted by $\sigma(h)$ and divided by $X^2$, is bounded by $2\sigma(h)/h^2$. This is summable over $h=2^i3^j$. Summing the limits via the two geometric series gives $B(m)/2$, including the vanishing effect of the correction at $u=1$. These progression arguments derive the asymptotic formula on paper. [Euler product for the zeta series](https://dlmf.nist.gov/27.4.E3) · [Divisor-sum multiplicativity](https://dlmf.nist.gov/27.3.E1)

Lean proves the finite algebraic classification for this coefficient with any irrational real in place of $\zeta(2)$. A rational weighted sum can vanish only when its $A$ and $B$ parts vanish separately. For two bins at periods $m,n$ with nonzero rational weights $u,-v$, this holds exactly when $uA(m)=vA(n)$ and the periods have the same prime divisors above three. Indeed, $B(m)/A(m)$ equals $3/2$ times the product of $p^2/(p^2-1)$ over those primes. After canceling shared primes, the largest prime occurring on just one side divides its numerator. It cannot divide a smaller odd prime or either neighbor of that smaller prime. Thus different remaining sets give different ratios. Periods 13 and 26 satisfy the criterion with weights $3,-8$. Periods 13 and 12 admit no nonzero rational choice. [Lean classification and examples](../PrimeFactors/UnitBinBias.lean) · [Beukers’ proof that ζ(2) is irrational](https://doi.org/10.1112/blms/11.3.268)
