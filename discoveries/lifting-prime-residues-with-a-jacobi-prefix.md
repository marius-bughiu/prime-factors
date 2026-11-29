# Lifting known prime residues by one bit

The products **57** and **473** both leave remainder 9 modulo 16. Suppose we also know that both prime factors are 3 modulo 8. Then the factors are either both 3 or both 11 modulo 16. The sum of the Jacobi symbols through $\lfloor N/16\rfloor$ distinguishes them. For $57=3\times19$ it is **2**, even. For $473=11\times43$ it is **3**, odd. For $185=5\times37$ and $377=13\times29$, the common starting residue is 5 modulo 8, and the corresponding sums are **3** and **4**. Here the odd answer selects the lower lift. The decoder requires the starting prime residues as a clue. [Constructive lift theorem](../PrimeFactors/JacobiResidueLift.lean) · [Acquiring the initial residues](one-weighted-reading-for-the-prime-classes.md)

## Reading the next residue

Let $N=pq$ for distinct odd primes. Suppose their remainders $a,b$ modulo $H=2^k$ are known, with $k\ge2$. Write $m=2H$. The two possible next residues for each prime are $a$ or $a+H$, and $b$ or $b+H$. Let $e,f$ denote their respective lift bits, and put $g=e\mathbin{\mathrm{XOR}}f$. The public product already gives $g$. It is zero when $N\equiv ab\pmod{2H}$ and one otherwise, since the product of the lifted representatives is $ab+Hg$ modulo $2H$. This leaves just two possibilities. [Public XOR and true candidate](../PrimeFactors/JacobiResidueLift.lean)

For lifted representatives $A=p\bmod m$, $B=q\bmod m$, the first-prefix parity is

$$\sum_{1\le t\le\lfloor N/m\rfloor}\left(\frac tN\right)
\equiv \left\lfloor\frac{AB}{m}\right\rfloor\pmod2.$$

Every nonzero Jacobi symbol is odd, so its sign disappears in this calculation. The nonunits in the interval are the disjoint multiples of $p$ and $q$. Expanding $p=A+mu$ and $q=B+mv$ cancels the unknown quotient terms modulo two. The two candidate parities differ **exactly when** $\lfloor(a+b)/2\rfloor\bmod2$ differs from $g$. [Parity identity and separation test](../PrimeFactors/JacobiResidueLift.lean) · [Nonunit interval counts](../PrimeFactors/FractionalNonunitPrefix.lean)

When the starting residues are equal, **the unordered lift is always determined**. If $g=1$, the public product already specifies the pair $\{a,a+H\}$. If $g=0$, both primes share one representative $A$. The measured parity is $\lfloor A^2/(2H)\rfloor\bmod2$, and the two choices give opposite answers. The complete table at $H=8$ follows. [Common-remainder proof and checked table](../PrimeFactors/JacobiResidueLift.lean)

| Common starting remainder | Parity when both take the lower lift | Parity when both take the upper lift |
| ---: | --- | --- |
| 1 | Even for 1,1 | Odd for 9,9 |
| 3 | Even for 3,3 | Odd for 11,11 |
| 5 | Odd for 5,5 | Even for 13,13 |
| 7 | Odd for 7,7 | Even for 15,15 |

## Choosing another prefix

For distinct lower remainders, a failed first prefix can sometimes be replaced before doing any character summation. For odd $1\le j<2H$, the parity through $\lfloor jN/(2H)\rfloor$ on candidate $(A,B)$ equals

$$\left\lfloor\frac{jAB}{2H}\right\rfloor-
\left\lfloor\frac{jA}{2H}\right\rfloor-
\left\lfloor\frac{jB}{2H}\right\rfloor \pmod2.$$

Set $\delta_j(a)=\lfloor ja/H\rfloor\bmod2$. This says which half of the residues modulo $2H$ contains $ja$. Relative to numerator one, discrimination of the two candidates changes by $\delta_j(a)+\delta_j(b)$ modulo two. The missing cases therefore have an exact classification. [General cutoff and multiplier-difference proofs](../PrimeFactors/JacobiResidueLift.lean)

- If $a+b=H$, both half indicators agree for every odd $j$. When the two common-bit lifts collide at $j=1$, every proper odd numerator gives the same parity on the two candidates.
- If $a\ne b$ and $a+b\ne H$, some proper odd $j$ separates the lifts. The choice of $j$ uses the known lower remainders alone. One can decide which prefix to read before paying for it.

For example, $323=17\times19$ and $451=41\times11$ are both 67 modulo 128. Their starting remainder pairs are both $(1,3)$ modulo 8. Their sums through the first sixteenth are $-2$ and 4, both even. Through the first **three** sixteenths, the sums are 2 and $-3$. The parities separate $(1,3)$ from $(9,11)$ modulo 16. For $119=17\times7$ and $1271=41\times31$, both products are 119 modulo 128 and the starting residues $(1,7)$ are complementary. All eight proper odd numerators give even sums on both products. Their signed sums can still differ. The obstruction concerns parity at this denominator. [Checked residue controls and all-odd obstruction](../PrimeFactors/JacobiResidueLift.lean)

To find $j$ in the separating case, first replace $b$ by $H-b$ if the remainders differ modulo four. Reflection preserves each half indicator, and the resulting two distinct residues agree modulo four. Let $v$ be the highest power-of-two exponent dividing their difference, and put $E=2^{k-v}$. At each squaring, the new difference is the old difference multiplied by the sum of the two previous powers. That sum is twice an odd number. Thus $a^E$ and $b^E$ differ by $H$ modulo $2H$ and lie in opposite halves. Among the successive values $a^{E-i}b^i$, some consecutive pair changes halves. Bisection keeps endpoints with different values and needs one new half evaluation per level, even when the sequence repeatedly changes direction. The common factor $j=a^{E-i-1}b^i\bmod 2H$ of the final neighboring terms is the desired odd numerator. Modular repeated squaring gives $O(k^2)$ modular multiplications for the selector. [Repeated-squaring, bisection and existence proofs](../PrimeFactors/JacobiResidueLift.lean)

The selector’s cost covers only choosing the observation. A direct reading still evaluates $\lfloor jN/(2H)\rfloor$ Jacobi symbols, or the equivalent coprimality parity. For a 2,048-bit product, even a first-sixteenth scan contains at least $2^{2043}$ positions. The starting residues and a competitively priced way to obtain the chosen parity are separate inputs to any proposed use at that size. The numeric examples above use complete direct sums on small products. [Full-width term count](../PrimeFactors/JacobiResidueLift.lean) · [Cost of a related first-eighth reading](what-the-first-eighth-of-a-character-sum-reads.md)
