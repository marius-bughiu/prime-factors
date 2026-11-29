# Where the two negative-eighth values first differ

For $N=pq\equiv1\pmod 8$ with distinct odd primes, let $G_4=L(-8,\chi_{-4N})-h(-4N)$ and $G_8=L(-8,\chi_{-8N})-h(-8N)$. Here $h$ is the ordinary imaginary quadratic class number. **Each gap is divisible by 64, and their sum is divisible by 256.** Both bounds are sharp at $N=33$. The two gaps need not contain the same power of two. At $N=1457=31\cdot47$, their valuations are 11 and 12. [Lean proof on the two original periods](../PrimeFactors/NegativeEightTamePair.lean) · [Exact numerical receipt](../benchmarks/negative-eight-tame-pair.json)

| $N$ | $h(-4N),h(-8N)$ | $v_2(G_4),v_2(G_8)$ | $v_2(G_4+G_8)$ |
| ---: | ---: | ---: | ---: |
| 33 | 4, 8 | 6, 6 | 8 |
| 217 | 8, 24 | 8, 8 | 9 |
| 1457 | 24, 24 | 11, 12 | 11 |

For the finite moment theorem, Lean allows every nonsquare $N\equiv1\pmod8$, including nonsquarefree inputs. Interpreting the moments as the displayed $L$-values and class numbers uses the fundamental discriminants $-4N,-8N$ for squarefree $N>1$. The analytic inputs are $L(1-m,\chi)=-B_{m,\chi}/m$ and the finite Dirichlet class-number formula at zero, with two roots of unity. The special values here are integers. Equation (3) in Kanemitsu and coauthors gives an ordinary Kummer comparison modulo 16 at index spacing eight. The stronger powers below follow from the actual dyadic characters in the finite sum. [Generalized Bernoulli values, integrality and change of conductor](https://matwbn.icm.edu.pl/ksiazki/aa/aa71/aa7137.pdf) · [Finite class-number formula, Eq. (1.2)](https://arxiv.org/abs/2307.16775) · [Kummer comparison, Eq. (3)](https://www.impan.pl/shop/en/publication/transaction/download/product/83787)

## Why six and eight bits agree

Write $J(a)=(a/N)$ for the Jacobi symbol and $c$ for the real character of discriminant $-4$ or $-8$. Refine the period to $D=TN$ with $T=512$, retaining the same periodic coefficients $c(a)J(a)$. Lean proves directly that doubling a period doubles the two unnormalized moments. Both normalized values are unchanged. Define an integer for each residue $j$ by $B_j=\sum_{0\le t<N}tJ(j+Tt)$. Multiplication by $T$ permutes the residues modulo $N$, so this progression has unweighted character sum zero. Reversing $t$ gives $B_{T-j}=-B_j$ because $J(-a)=J(a)$. [Dyadic period refinement](../PrimeFactors/NegativeEightMoments.lean) · [Progression and reflection proofs](../PrimeFactors/NegativeEightTamePair.lean)

Let $P_D(a)=-10D^9B_9(a/D)$, the integer polynomial in the moment at $-8$. For $a=j+Tt$, the terms in $P_D(a)+90a$ that are linear in $Tt$ reduce modulo $T^2$ to $90Tt(1-j^8)$. All terms constant in $t$ cancel in the progression. After summing this gives, for some integer $u$,
\[
45N G_c=256u-45\sum_{j<T}c(j)B_j(j^8-1).
\]
The multiplier $45N$ is odd, so every power of two in this congruence passes to the gap. The initial denominator in the $-8$ formula is $90TN$. The proof accounts for its factor of two before using the displayed modulus. [Scaled numerator and odd-denominator identity](../PrimeFactors/NegativeEightTamePair.lean)

Pair $j$ with $T-j$. The two signs $c$ and $B$ both reverse, and the eighth powers agree modulo 256. For odd $j$, $32\mid j^8-1$, giving the factor 64 after pairing. In the sum $c_4+c_8$ the terms at $j\equiv3,5\pmod8$ cancel. At $j\equiv1,7\pmod8$ the characters agree, and $64\mid j^8-1$. The doubled character and the reflected pair together give 256. In particular, $128\mid G_4-G_8$, and if either gap has valuation six or seven then the other has that same valuation. Lean checks this argument on the two original periods, including the integer divisibilities used for the dyadic residues. [Paired moment congruences](../PrimeFactors/NegativeEightTamePair.lean)

## The first surviving bits on two-prime inputs

For $N=pq$ with distinct primes, Lean identifies **the seventh bit of either gap** directly from its finite Bernoulli moment. Since $p,q$ have the same residue $r$ modulo eight,
\[
(G_4/64)\bmod2=(G_8/64)\bmod2=
\begin{cases}
1,&r=3,5,\\
0,&r=1,7.
\end{cases}
\]
Thus either exact gap modulo 128 determines whether 2 is a quadratic residue at both primes. The public product residue alone allows both outcomes. [Seventh-bit theorem on both native periods](../PrimeFactors/NegativeEightSeventhBit.lean) · [Exhaustive small-product replay](../experiments/negative_eight_tame_pair.py)

To derive this, divide the paired expression by 64 and reduce modulo two. Only $j<T/2$ with $j\equiv3,5\pmod8$ survive. All signs can now be reduced modulo two. In $B_j$, the Jacobi symbol becomes the indicator that $j+Tt$ is coprime to $N$, and only odd $t$ count. For $m=p,q,N$, let $u_m$ be the unique residue $0\le u_m<m$ with $m\mid j+Tu_m$. The list of $t<N$ divisible in this sense is $u_m,u_m+m,\ldots$, of odd length $N/m$. Its count of odd terms is $\lfloor (N/m)/2\rfloor+(u_m\bmod2)$. Inclusion–exclusion for $p,q$ and the even number of selected $j$ cancel all constant terms. What remains is the sum modulo two of three contributions $I_T(p)+I_T(q)+I_T(N)$.

To evaluate $I_T(m)$, solve $j+Tu_m=mk$ with $0<k<T$. The residue is $k=jm^{-1}\bmod T$. Exchanging $k$ and $T-k$ preserves the parity of $\lfloor mk/T\rfloor$. Thus one can sum $\lfloor mk/T\rfloor$ over the odd $k<T/2$ satisfying $mk\equiv3,5\pmod8$. To halve $T=2U$, pair $k$ with $U-k$. The two floors have sum congruent to $(m-1)/2+\lfloor mk/U\rfloor$ modulo two. For $U\ge16$ a power of two there are $U/8$ such pairs, an even number, so the constant drops out. At $T=16$ only two floors remain. Checking odd $m$ modulo 16 gives $I_T(m)\equiv\lfloor m/2\rfloor+\lfloor m/8\rfloor\pmod2$. Substitution of $p=8u+r$, $q=8v+r$ reduces the triple sum to $\lfloor r^2/8\rfloor\bmod2$, proving the rule.

There is also a two-floor expression for **the ninth bit of the sum**. In the same integer expansion take $T=1024$ to retain the sum modulo 512. After dividing by 256, exactly $j\equiv7,9\pmod{16}$ survive. The preceding halving calculation now has $U/16$ pairs and stops at $T=32$. Consequently, with
\[
K(m)=\sum_{\substack{1\le k<16,\ k\text{ odd}\\mk\equiv7,9\pmod{16}}}\lfloor mk/32\rfloor\pmod2,
\qquad (G_4+G_8)/256\equiv K(p)+K(q)+K(N)\pmod2.
\]
Each $K$ has two terms. The two selected residues are $k,16-k$. Their sum of floors is congruent to $(m-1)/2+\lfloor mk/16\rfloor$ modulo two, so adding 16 to $m$ toggles $K$ by the odd number $k$ modulo two. This makes the final triple sum depend only on $p,q$ modulo 16. Both leading-bit deductions have independent residue-table checks. Lean verifies the reduction of the inverse-defined floor sum and its full connection to the seventh bit. The ninth-bit formula is a paper deduction. [Floor-sum proof](../PrimeFactors/NegativeEightFloorParity.lean) [All tame residues in the two floor identities](../tests/test_negative_eight_tame_pair.py)

## What the observations cost

The census covers all 70 eligible semiprimes up to 1457. It evaluates the two Bernoulli moments directly from the product, using 315,828 odd summands in total. Independent enumeration of reduced quadratic forms confirms all 140 class numbers. Of those products, 54 gave valuations $(6,6)$, 13 gave $(7,7)$, two gave $(8,8)$, and 1457 gave $(11,12)$. The direct method uses $6N$ odd summands per input for the two native periods. An independent quarter-period evaluation reproduced all 140 integers. [Integer quarter-period formula](quarter-periods-at-minus-eight.md) The short formulas above use the prime residues to predict what the gaps contain. Obtaining those residues from a supplied product still requires acquiring equivalent information. [Exact gaps, census and cost](../benchmarks/negative-eight-tame-pair.json)
