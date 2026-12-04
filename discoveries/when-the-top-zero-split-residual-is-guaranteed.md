# When the top zero-split residual is guaranteed

A factor's distance from a power of two can explain exactly why the greatest zero-split guess succeeds. We proved a family on which this guess needs one square test while the matched descending Fermat scan takes a growing number. A second public formula is a stronger comparison. On a fresh 2,048-bit member it uses an **86-bit** square root in place of the submask rule's **2,008-bit** square root and finds the same two primes. [Family theorem](../PrimeFactors/BinarySplitDeficitFamily.lean) · [Comparison theorem](../PrimeFactors/BinarySplitDeficitScale.lean) · [Checked factorization](https://marius-bughiu.github.io/prime-factors/proofs/binary-split-deficit-family-2048.lean)

## A sufficient family, and two exact prices

Take binary powers $H,B$ and write $p=AB+1$, $q=CB-1$, with $A=H-x$, $C=H-y$, $0<C<A$ and $2A<B$. The positive integers $x<y$ describe the two normalized deficits. The sufficient conditions are as follows.

- $xy\le H$.
- $D=y-x$ is odd.
- $D$ and $2x$ have no common one-bit.

Set $M=HB-1$. Given $N=pq$ and this factor-width cap, the residual upper endpoint is $U=M+\lfloor N/M\rfloor-2$. Among integers $r\le U$ congruent to 6 modulo 8 whose one-bits all occur in $N-1$, the **greatest** is $R=p+q-2$. Taking the square root of $((R+2)/2)^2-N$ recovers the factors. To form the guess the calculation uses just $N$ and the cap. The coefficients and their bit patterns certify when it works. Their weights can be arbitrarily large. [Greatest-submask theorem](../PrimeFactors/BinarySplitDeficitFamily.lean)

The true residual is the last candidate in its binary block. Let $c_0$ be that block's split cost and $c_1$ the cost in the following block. Reflecting the low $\log_2 B$ bits around their all-ones value gives the exact identities

$$c_0=v_2\binom{2A-1}{D},\qquad c_1=v_2\binom{2A}{D},\qquad
c_1+v_2(A+C)=c_0+v_2(2A).$$

The no-common-bit condition is equivalent to $c_0=0$. Odd $D$ makes $c_1>0$. The endpoint excess is exactly $\lfloor (xB-2)yB/(HB-1)\rfloor$. Under $xy\le H$ it is smaller than one block and at least $\lfloor B/H\rfloor$. Thus the greatest admissible submask returns the true residual, while a stride-eight decreasing Fermat scan can require many trials. For the explicit family $(7B+1)(6B-1)$ with $B=32\cdot2^t$, the descending Fermat position of the stated decomposition is **exactly $2^t$** for every $t\ge0$. This last statement is about integer factors. The factoring interpretation applies at each pair of prime values. [Cost identities and exact rank](../PrimeFactors/BinarySplitDeficitFamily.lean)

## A stronger one-square comparison

For odd $D$, the largest power of two dividing $N+1$ is exactly $B$. Set $g=(N+1)/B$. Since $g=ACB-D$ and $0<D<B$, the product determines $D=(-g)\bmod B$ and $AC=(g+D)/B$. The square root of $D^2+4AC$ is $A+C$, giving both coefficients and both factors. This calculation needs neither the supplied width nor the zero-split assumption. [Normalized readout](../PrimeFactors/BinarySplitDeficitScale.lean)

There is also a converse comparison for **every** greatest-submask hit in the model $0<C<A$, $2A<B$, including even $A-C$ and hits outside the three sufficient conditions. If $U-R<8$, the first descending Fermat trial with the full dyadic congruence already reaches $R$. Otherwise $R+8$ is available and must fail the zero-split test. The next block therefore costs strictly more. The exact cost jump forces $v_2(A+C)<v_2(2A)$. Both coefficients are divisible by $2^{v_2(A+C)}$, and their difference becomes odd after removing it. Absorbing that common power into $B$ gives exactly the scale that the public normalized readout uses. These two public trials together cover every submask success under the stated model. [Dominance and complete dichotomy](../PrimeFactors/BinarySplitDeficitScale.lean)

## Certified example and complete comparisons

For the new example, $H=2^{42}$, $B=2^{982}$, $x=62,614$ and $y=8,190,743$. The ordinary binary complements $2^{1024}-p$ and $2^{1024}-q$ have weights 991 and 17. The costs of the two consecutive blocks are zero and two. Matched descending Fermat has a **976-bit trial count**. Ordinary ascending Fermat has a 983-bit count. Both counts were calculated from the checked factors. The two one-square trials each ran on the public product. [Fixture with exact input and prime factors](../benchmarks/binary-split-deficit-family.json) · [Reproducible calculation](../experiments/binary_split_deficit_family.py)

The example was deliberately constructed. At fixed $H,B$, the selector tried $x$ in increasing order from $2^{16}-3001$, requiring at least seven one-bits and a predecessor-order primality witness. It then tried nonzero submasks of the permitted 23-bit difference mask in decreasing order, requiring an odd difference, $xy\le H$, at least eight one-bits in both $D$ and $y$, and a successor-order witness. Replay with `python3 -m experiments.binary_split_deficit_family --reselect --check`. The factor trial reads the stored decimal $N$ alone, then Lean independently checks both recovered primes and their product. [Selection, readout and certificate](../experiments/binary_split_deficit_family.py)

The following census fixes $B=4H$ for all five grids. Each row includes **every** choice $0<x<y<H/2$ with both indicated factors prime and $N$ occupying twice the factor width. The final column uses only the public scale and the normalized square root.

| $\log_2 H$ | Eligible prime products | Meet the sufficient conditions | Greatest-submask hits | Normalized-scale hits |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 14 | 2 | 3 | 10 |
| 7 | 50 | 4 | 12 | 39 |
| 8 | 103 | 1 | 4 | 61 |
| 9 | 554 | 3 | 21 | 356 |
| 10 | 1,632 | 5 | 18 | 1,086 |
| **Total** | **2,353** | **15** | **58** | **1,552** |

All 15 guaranteed cases passed, and the normalized trial recovered all 58 submask hits. At $H=128$, dropping just one sufficient condition allows a concrete miss. The pair $(x,y)=(2,41)$ has overlapping bits, $(2,58)$ has even difference, and $(30,31)$ has $xy>H$. These counts describe the displayed normalized grids. [Independent small primality and arithmetic checks](../experiments/binary_split_deficit_family.py)
