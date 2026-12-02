# How far apart are equal-product square waves?

The two candidate factorizations $1\times12$ and $3\times4$ disagree on **one third** of their normalized parity readings in the limit of large prime grid width. This example belongs to a whole family with an exact answer. For positive coprime $u\ne v$, the rows $(u,3v)$ and $(3u,v)$ have limiting disagreement fraction

$$
\frac49\left(1-\frac{\chi_3(u)\chi_3(v)}{uv}\right),
$$

where $\chi_3$ takes the values $0,1,-1$ on residues $0,1,2$ modulo three. It is at least one third, with equality exactly for $\{u,v\}=\{1,4\}$. Lean checks the count, the equality case and a finite-width error bound for the actual modular row readings. Whether every distinct pair of positive integer factorizations has limiting distance at least one third remains open here. [Checked theorems](../PrimeFactors/ThirdRatioSquareWaveDistance.lean) · [Earlier finite-width distance bound](a-stronger-distance-between-odd-grid-rows.md)

## Why the ratio three gives an exact count

A site $j$ for the candidate row $(a,b)$ records the parity of $[ja]+[jb]$, where brackets denote least residues at odd prime width ℓ. For the ratio-three family there are $Q=3uv$ equal half-open phase cells. Set $k=\lfloor Qj/\ell\rfloor$. The two readings differ exactly when one of the conditions $u\le k\bmod(3u)<2u$ and $v\le k\bmod(3v)<2v$ holds. The outer thirds give zero because a triple wraps either zero times or twice there. [Cell-to-site equivalence](../PrimeFactors/ThirdRatioSquareWaveDistance.lean)

Each middle-third test covers $uv$ cells. To count the intersection, fix $r=k\bmod 3$. The Chinese remainder theorem pairs residues in $[u,2u)$ and $[v,2v)$ whenever their residues modulo three agree. The number of integers in $[w,2w)$ with residue $r$ is $(w+c_r\chi_3(w))/3$, with $(c_0,c_1,c_2)=(-1,2,-1)$. Summing the three products gives $(uv+2\chi_3(u)\chi_3(v))/3$ common cells. Subtracting twice the overlap gives the displayed distance. [CRT and interval counts](../PrimeFactors/ThirdRatioSquareWaveDistance.lean)

If $C$ cells differ and $H$ of all ℓ modular sites differ, Lean proves $|QH-\ell C|\le QC$. Each selected cell contains at most one more or one fewer whole sample than its length predicts. For primes exceeding all four slopes, site zero agrees and opposite nonzero sites have the same discrepancy, so the half-grid distance fraction is $H/(\ell-1)$. Multiplying all four slopes by any common unit permutes the full sites and preserves the count. The limiting proportion can coexist with smaller proportions at finite widths. [Finite grid estimate](../PrimeFactors/ThirdRatioSquareWaveDistance.lean) · [Reflection and the half-grid](../PrimeFactors/OddPrefixSineSites.lean)

## A finite test for each fixed ratio

Every pair of positive integer factorizations $ab=ce$ can, after dividing out a common scale, be written $(hu,kv)$ and $(hv,ku)$ with $\gcd(h,k)=\gcd(u,v)=1$. This follows by reducing $a/c$ and substituting in the product equality. For two distinct unordered pairs, $h\ne k$ and $u\ne v$. The following argument on paper gives a finite calculation for all positive coprime $u,v$ once $h,k$ are fixed. [Integer implementation and replay](../experiments/equal_product_wave_distances.py)

Let $s_j(t)=(-1)^{\lfloor 2jt\rfloor}$ and put $F=s_hs_k$. The limiting disagreement fraction is $(1-C(u,v))/2$ with $C(u,v)=\int_0^1 F(ut)F(vt)\,dt$. For fixed slopes, the modular sign identity and ordinary equally spaced sums of these piecewise constant functions give the limit. The mean $\mu=\int F$ is zero when one of $h,k$ is even and is $1/(hk)$ when both are odd. In particular $\mu^2\le1/9$. [Modular sign identity](../PrimeFactors/OddPrefixSineSites.lean) · [Two-wave integral by elementary CRT](when-two-early-parity-readings-agree.md)

Write $M=2hk$ and let $F(q)$ denote the sign on base cell $q$, for $0\le q<M$. For $a\ge0$, let $R_a(c)$ sum $F(q)$ over all integers $x$ with $aq\le x<a(q+1)$ and $x\equiv c\pmod M$. Each residue has $a$ contributors. On $Muv$ equal cells the two dilations give residues modulo $Mu$ and $Mv$. Since $u,v$ are coprime, each pair of residues agreeing modulo $M$ occurs once. Consequently

$$
C(u,v)=\frac{1}{Muv}\sum_{c=0}^{M-1}R_u(c)R_v(c).
$$

A full additional block gives $R_{a+M}(c)=R_a(c)+M\mu$. For $0\le a\le M$ the complementary residue interval gives $R_{M-a}(c)=M\mu-R_a(M-1-c)$. Write $d_a$ for the distance from $a$ to the nearest multiple of $M$. The centered vector $R_a-a\mu$ is a permutation, possibly with its sign reversed, of $R_{d_a}-d_a\mu$. At a residue with $d_a>0$, convexity bounds the squared mean of its $d_a$ centered signs by the mean of their squares. Averaging over residues gives a mean square at most $d_a^2(1-\mu^2)$, also valid at zero. Cauchy–Schwarz now gives the uniform bound

$$
|C(u,v)-\mu^2|\le (1-\mu^2)\frac{d_ud_v}{uv}.
$$

The number of arcs gives a stronger cutoff. The function $F$ has $B=h+k-2$ negative arcs on the circle. Its two square waves have $2h$ and $2k$ sign changes, with exactly two shared positions since $h,k$ are coprime. At both shared positions the sign of the product stays the same. The remaining $2B$ transitions alternate. On residue $c$, the $v$ terms whose sum is $R_v(c)$ come from the shifted grid $(j+c/M)/v$ for $0\le j<v$. Each negative arc contains either the floor or the ceiling of its length times $v$, for every shift. A wrapping arc has the same property by lifting it to a single half-open interval of the periodic grid on the real line. Thus the range of $R_v(c)/v$ has width at most $2B/v$. [Checked interval rounding and signed range](../PrimeFactors/SquareWaveArcCovariance.lean)

Set $X=R_u/u$ and $Y=R_v/v$. Both have mean $\mu$. Subtract the midpoint of the range of $Y$ when computing their covariance. Since $|X|\le1$, the chord inequality $|X-\mu|\le1-\mu X$ gives $\mathbb E|X-\mu|\le1-\mu^2$. Interchanging the roles of $u$ and $v$ if needed now gives
$$
|C(u,v)-\mu^2|\le(1-\mu^2)\frac{h+k-2}{\max(u,v)}.
$$
Because $\mu^2\le1/9$, **distance is at least one third whenever $\max(u,v)\ge4(h+k-2)$**. Thus, for each fixed base, testing the one-third conjecture requires checking only the remaining finitely many coprime dilations. Lean checks the covariance and one-third deductions under their stated range and mean hypotheses. The CRT and arc decomposition for a general base are the paper argument above. [Finite covariance and one-third deduction](../PrimeFactors/SquareWaveArcCovariance.lean)

The pair $(1,M+1)$ attains $C=\mu^2+(1-\mu^2)/(M+1)$ exactly because its two centered residue vectors are identical. Therefore the exact minimum distance for the fixed base occurs by $\max(u,v)\le B(M+1)$, including the control itself. A better finite control can reduce the search further. The other coprime pair $h,k$ can still grow arbitrarily. This use of dilated periodic functions is related to the general GCD-sum literature. The finite reduction here uses the rational endpoints and the exact arc counts of this family. [Exact finite range and residual checks](../tests/test_equal_product_wave_distances.py) · [Aistleitner, Berkes and Seip on systems of dilated functions](https://arxiv.org/abs/1210.0741)

## What the bounded tests found

The finite calculation gives the following **global minima for each listed base**. It compares all coprime $u<v$ below the cutoff and bounds every larger $v$ by the preceding inequality. For example, with base $(5,6)$ it checks 963 pairs through $v=56$. The 11 base calculations together check 2,703 pairs. These minima use the paper reduction and exact Python arithmetic. The ratio-three formula above has a separate unconditional Lean proof. [Calculation](../experiments/equal_product_wave_distances.py) · [Replay tests](../tests/test_equal_product_wave_distances.py)

| Base $(h,k)$ | Minimum distance | Base $(h,k)$ | Minimum distance |
|---|---:|---|---:|
| (1,2) | 2/5 | (1,5) | 2/5 |
| (1,3) | 1/3 | (2,5) | 2/5 |
| (2,3) | 8/21 | (3,5) | 2/5 |
| (1,4) | 1/3 | (4,5) | 23/55 |
| (3,4) | 11/27 | (1,6) | 2/5 |
| (5,6) | 82/195 | | |

A separate enumeration uses the original four floor parities on all $2ab$ uniform cells. Through product 16,384 it checks **238,689** unordered pairs after removing common integer scales. Only $(1,12)$ versus $(3,4)$ reaches one third. The next distance is $8/21$. The default bounded replay stops at product 1,800 and checks 13,802 comparisons. The larger run is reproducible with `python3 experiments/equal_product_wave_distances.py --product-cap 16384 --base-cap 6`. These comparisons measure how well readings separate supplied candidate rows. They neither supply a reading of an unknown product nor estimate the time to obtain one. [Independent floor-cell enumeration](../experiments/equal_product_wave_distances.py)
