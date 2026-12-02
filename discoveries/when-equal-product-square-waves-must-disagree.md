# When equal-product square waves must disagree

Give two different unordered factorizations of the same positive integer, $ab=ce$. Write $s_m(t)=(-1)^{\lfloor 2mt\rfloor}$. The row for $a,b$ reads $s_a(t)s_b(t)$. **The two rows disagree on at least one fifth of the unit interval.** If the reduced parameters share a prime across the two ratios described below, they disagree on at least one third. The example $1\times12$ versus $3\times4$ has distance exactly one third. Proving one third for every pair remains open. [Universal one-fifth proof](../PrimeFactors/EqualProductWaveFifth.lean) · [Earlier one-third example and conjecture](how-far-apart-are-equal-product-square-waves.md)

The input consists of *both supplied pairs*. One direct exact calculation divides the phase interval into $2ab$ equal half-open cells and counts the disagreements. For cell $i$, the bit is $(\lfloor i/a\rfloor+\lfloor i/b\rfloor+\lfloor i/c\rfloor+\lfloor i/e\rfloor)\bmod 2$. The complementary slopes in each row exchange places because $ab=ce$. The lower bound describes a uniformly random continuous phase. Obtaining the corresponding reading for an unknown factorization remains a separate cost. [Cell definition and scale invariance](../PrimeFactors/EqualProductWaveFifth.lean)

## A bound from the common divisors

Remove the common scale and write the two pairs as $(hu,kv)$ and $(hv,ku)$, where $\gcd(h,k)=\gcd(u,v)=1$. These parameters come from ordinary gcds of supplied coordinates. Set $G=\gcd(hk,uv)$. If $D$ is the fraction of cells that disagree, then

$$
|1-2D|\le\frac{G\bmod 2}{G}.
$$

Thus an even $G$ forces exactly half the cells to disagree. An odd $G\ge3$ confines the distance to $[(G-1)/(2G),(G+1)/(2G)]$. The cases still open for the proposed universal one-third bound have $G=1$. [Individual shift orbits](../PrimeFactors/SquareWaveSharedDivisor.lean) · [Combined gcd bound](../PrimeFactors/SquareWaveOrbitProduct.lean)

For example, consider $21\times75=45\times35$. Take $(h,k)=(3,5)$ and $(u,v)=(7,15)$. Three and five occur in different coordinates. Together they give $G=15$, so the distance must lie between $7/15$ and $8/15$. A count of the 3,150 phase cells gives 1,568 disagreements, or $112/225$. [Independent literal-cell check](../tests/test_equal_product_wave_bounds.py)

To see the source of the bound, take $d=\gcd(h,v)$. On the orbit $t,t+1/d,\ldots,t+(d-1)/d$, three of the four slopes are divisible by $d$, so their signs stay fixed. The remaining slope $ku$ is coprime to $d$, and its phases form an equally spaced grid. If $d$ is even the signs balance perfectly. Otherwise one sign occurs exactly once more than the other, including when a phase is an endpoint. There are four such divisors, one for each choice of a coordinate from each pair. The shifts for the other three divisors preserve the sign varied by a given shift. Summing over the four shift indices therefore factors into a product of four one-sign sums. The four divisors multiply to $G$. [Orbit count and endpoint convention](../PrimeFactors/SquareWaveSharedDivisor.lean) · [Product of the four sums](../PrimeFactors/SquareWaveOrbitProduct.lean)

## Why one fifth holds even without a common divisor

With all parameters reduced, compare two copies of $F=s_hs_k$, at phases $ut$ and $vt$. Shifting $t$ by $j/v$ preserves the second copy. If the first copy changes, it must disagree with the second at one or both ends of the shift. Averaging this observation gives $4D\ge1-C$, where $C$ is the mean product of the first copy before and after the shift. [Translation and disagreement](../PrimeFactors/SquareWaveDisagreement.lean)

For one sign shifted by a fraction $x$ of its period, the mean product is the triangular wave $\tau(x)=1-4\operatorname{dist}(x,\mathbb Z)$. For the two signs together, $C$ differs from $\tau(huj/v)\tau(kuj/v)$ by at most $1/(hk)$. The proof subdivides a cell into $v$ parts. A fine-grid shift rounds to one of two consecutive coarse-grid shifts, in the same direction for both waves. On each coarse grid the Chinese remainder theorem makes the two residues independent. Writing $s=2hkuj$, $q=\lfloor s/v\rfloor$ and $z=(s\bmod v)/v$, the exact signed correction is $\epsilon\,4z(1-z)/(hk)$, where $\epsilon=(-1)^{\lfloor q/h\rfloor+\lfloor q/k\rfloor}$. [Exact discrete correlation](../PrimeFactors/SquareWaveShiftCorrelation.lean)

When $v\ge3$, one of the two frequencies has additive order at least three modulo $v$. A shift near a quarter of that period gives one triangular value of absolute value at most $1/3$. Either that shift or its double gives a product of the two triangular values of at most $1/9$. The doubling identity is $\tau(2x)=2|\tau(x)|-1$. This yields $D\ge2/9-1/(4hk)$, which exceeds one fifth when $hk\ge12$. Exchanging the base and the dilation gives the same bound in the opposite direction when $k\ge3$. A half-period choice handles the ratio $1:2$, and Lean checks the remaining finite list directly. [Choice of shift](../PrimeFactors/SquareWavePhaseSelection.lean) · [Finite exceptions and general deduction](../PrimeFactors/EqualProductWaveFifth.lean)

## What happens at a finite prime grid

For *every odd width* $\ell$, let $H$ count the modular disagreements on all $\ell$ sites, including the agreeing site zero. Write $Q=2ab$ and let $C=QD$ be the number of differing phase cells. Lean proves
$$
|QH-\ell C|\le QC,\qquad \ell\le5H+Q.
$$
At the doubled site $2j\bmod\ell$, the parity of each least residue agrees with the parity of its quotient at $2j$, since $\ell$ is odd. Together the four quotients are exactly the cell test at $\lfloor Qj/\ell\rfloor$. Doubling permutes all sites. Each selected cell contains either $\lfloor\ell/Q\rfloor$ or $\lceil\ell/Q\rceil$ samples, which gives the error bound. In particular, at $\ell\ge6Q$ at least one sixth of all sites distinguish the two rows. Seventeen independent uniform full-grid readings then miss all differences with probability at most $(5/6)^{17}<1/20$. Computing a reading from an unknown input has its own cost. [Finite transfer, counts and sampling inequality](../PrimeFactors/EqualProductWaveFiniteGrid.lean)

At an odd prime width $\ell$ larger than all four slopes, each nonzero mismatch has a matching negative site, so the first half-grid contains exactly $H/2$ mismatches among $(\ell-1)/2$ sites. The counts at fixed width can fall outside the continuous interval. At width 17 the supplied rows $3\times15$ and $5\times9$ disagree on 2 of 8 sites, while their continuous distance is $4/9$ and $G=3$. For the two proposed rows $21\times75$ and $45\times35$, one supplied reading at site 2 of width 101 distinguishes them. Their respective predicted bits there are 1 and 0. [Kernel-checked controls](../PrimeFactors/EqualProductWaveFiniteGrid.lean) · [Direct modular replay](../tests/test_equal_product_wave_bounds.py) · [Half-grid symmetry](../PrimeFactors/OddPrefixSineSites.lean)

| Supplied rows | Continuous distance | Width 101 | Width 1,009 | Width 65,537 |
|---|---:|---:|---:|---:|
| $21\times75$ and $45\times35$ | $112/225$ | 24/50 | 252/504 | 16,318/32,768 |
| $1\times12$ and $3\times4$ | $1/3$ | 16/50 | 168/504 | 10,922/32,768 |

The bounded replay also compares two independent phase counts on all 289 combinations of increasing coprime parameter pairs with entries at most seven. Of these, 207 have $G>1$. Reproduce the counts using the command below. The finite-grid controls compute both readings from the supplied factor pairs. [Replay](../tests/test_equal_product_wave_bounds.py)

    python3 -m unittest discover -s tests -p test_equal_product_wave_bounds.py

At width 149, two chosen inputs are $7{,}627{,}769=2{,}683\cdot2{,}843$ and $4{,}677{,}271=2{,}089\cdot2{,}239$. They share public remainder 161 modulo 298. Their endings are $(1,12)$ and $(3,4)$, with the same integer product 12. Among all 149 sites, exactly 48 actual prefix parities distinguish the products. The first such site is 13, where direct scans would visit 665,510 and 408,084 terms. Each ordinary midpoint benchmark takes two tests. [Actual prime-product control](../PrimeFactors/EqualProductWaveFiniteGrid.lean)
