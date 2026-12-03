# How many trinomial readings are near the product?

For distinct primes $p,q>3$, let $N=pq$ and let $T_n$ be the coefficient of $X^n$ in $(X^2+3X+3)^n$. Two supplied residues determine the entire short window around $N$. Two more determine the window around $H=(N-1)/2$, the index used in the Hasse reading. Even those last two residues obey a polynomial relation. The contribution here is to identify exactly which neighboring observations can be reconstructed and the range where the reconstruction is guaranteed. [Product and midpoint proofs](../PrimeFactors/CubicHasseWindowProduct.lean) · [Central anchor relation](../PrimeFactors/CubicHasseWindowNeighbor.lean)

## Around the product

For every $0\le j<\min(p,q)$,

$$
 T_{N+j}\equiv T_N T_j,\qquad
 (-3)^j T_{N-1-j}\equiv T_{N-1} T_j\pmod N.
$$

Given $T_N,T_{N-1}\pmod N$, the only other inputs are $N$ and the small public index $j$. The coefficients $T_0,\ldots,T_j$ can be generated with the published three-term recurrence. Each divisor used by that recurrence lies between 1 and $j$ and is invertible modulo $N$. The multiplier $(-3)^j$ is invertible because both primes exceed three. For a window of radius $r<\min(p,q)$, postprocessing thus uses $O(r)$ modular arithmetic operations and $O(r)$ modular inversions with a direct implementation. The identities also hold in their displayed, multiplication-only form when one prime is three. [Trinomial recurrence](../PrimeFactors/CubicHasseTrinomial.lean) · [Product congruences](../PrimeFactors/CubicHasseWindowProduct.lean)

The local ingredients are classical. A base-$p$ digit contributes one multiplicative factor $T_j$ to $T_{pm+j}\bmod p$. Reflecting a digit across $(p-1)/2$ introduces a power of the discriminant $3^2-4\cdot3=-3$. Our Lean proof obtains the first identity from polynomial Frobenius and the second from the three-term recurrence, then combines the two prime reductions. No analytic hypothesis enters. [Tony D. Noe, *On the Divisibility of Generalized Central Trinomial Coefficients*](https://cs.uwaterloo.ca/journals/JIS/VOL9/Noe/noe35.html) · [Henningsen and Straub, Corollary 3.1](https://arminstraub.com/downloads/pub/generalized-lucascongruences.pdf) · [Lean digit and reflection proofs](../PrimeFactors/CubicHasseWindowReflection.lean)

## Around the Hasse index

Write $A=T_H$, $B=T_{H+1}$ and $U_t=T_{H+t}$. For every odd $N$, substituting $2H+1=N$ into the recurrence gives

$$
 (2t+1)U_{t+1}\equiv12tU_t+3(2t-1)U_{t-1}\pmod N\qquad(t\ge1).
$$

For $2r<\min(p,q)$, the two anchors determine $U_t$ through $t=r$ using invertible odd denominators. They also determine the other side because $T_{H+t}\equiv(-3)^tT_{H-t}\pmod N$. Lean checks an integral version of the recurrence at every nonnegative offset, including beyond this interval. At offset $t$, that version computes the scaled reading $(2t-1)!!\,U_t$, with scale 1 at $t=0$. Recovering the residue $U_t$ from this scaled reading by division requires an invertible scale. [Midpoint recurrence and reflection](../PrimeFactors/CubicHasseWindowProduct.lean)

There is a stronger constraint on the anchors themselves,

$$
 A(A-B)\equiv0\pmod N.
$$

At each prime $p\mid N$, Lucas' congruence multiplies both central readings by the same partner coefficient. For $p\equiv1\pmod3$, the local readings at $h=(p-1)/2$ and $h+1$ agree, so $A=B\pmod p$. For $p\equiv2\pmod3$, $T_h=0\pmod p$, so $A=0\pmod p$. The local companion $T_{h+1}$ is nonzero for **every** prime $p>3$. A zero partner coefficient can still make both composite readings vanish modulo that prime. If one knows that both primes are 1 modulo 3, $B=A\pmod N$. If one knows both are 2 modulo 3, $A=0\pmod N$. Each specified case needs only one supplied central anchor. Knowing $N\equiv1\pmod3$ permits both cases. [Prime-field classification and product constraint](../PrimeFactors/CubicHasseWindowNeighbor.lean)

For the explicit companion formula, put $s=\lfloor(p-3)/3\rfloor$. Then

$$
 T_{h+1}\equiv3(h+1)(-1)^{h-1-s}\binom{h-1}{s}\pmod p.
$$

To see why just one binomial survives, rewrite $T_{h+1}$ as the coefficient of $X^{p+1}$ in $((X+1)^3-1)^{h+1}$ and differentiate. For $m<2p$, the coefficient of $X^p$ in $(X+1)^m$ is 0 for $m<p$ and 1 modulo $p$ for $m\ge p$. The derivative contributes a difference of two such terms at degrees $i+5,i+2$, with $i$ divisible by three. Precisely one such $i$ satisfies $i+2<p\le i+5$, namely $3s$. [Lean companion formula](../PrimeFactors/CubicHasseWindowNeighbor.lean)

## A boundary that really occurs

For $N=35=5\cdot7$, direct integer coefficients give $T_{34}=11$ and $T_{35}=20\pmod{35}$. Those two anchors determine the ten successive readings at indices 30 to 39 as $4,2,30,24,11,20,25,20,10,10$. At $j=5$, the forward and backward congruences fail by 28 and 21 modulo 35. Around the midpoint, $A=25$ and $B=11$, so $A(A-B)=350$. The midpoint reflection holds through offset 2 and fails at offset 3 by 14. The tests compute each coefficient directly from its multinomial expansion and check the stated windows for all 21 products of two distinct primes chosen from 3 through 19. [Independent bounded checks](../tests/test_cubic_hasse_windows.py)

At $2,491=47\cdot53$, both primes are 2 modulo 3. Direct evaluation gives $A=0$, $B=2,149$, with $B$ a unit modulo the product. [Exact integer check](../tests/test_cubic_hasse_windows.py)

For two 1,024-bit primes the forward and backward window is guaranteed for every offset below $2^{1023}$. This width counts redundant readings. The formulas take the large-index anchors as inputs. Even writing the full integer $T_H$ takes more than $H$ bits because $T_H\ge3^H$. That output-size argument concerns exact integers and supplies no lower bound for computing residues. The remaining computational question is the cost of obtaining the anchors modulo $N$ from the product alone. [Integer growth bound](../PrimeFactors/CubicHasseTrinomial.lean)
