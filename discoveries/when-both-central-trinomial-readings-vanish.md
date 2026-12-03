# When both central trinomial readings vanish

At $64,367=191\cdot337$, the central trinomial reading is zero but the next reading is 4,718 modulo the product. At $3,089,771=59\cdot52,369$, **both readings are zero**. Each example uses one prime that is 2 modulo 3 and one that is 1 modulo 3. The second example disproves a general nonvanishing rule. Whether the two readings can both vanish when the larger prime is less than twice the smaller remains open. [Lean certificates for both examples](../PrimeFactors/CubicHasseTwoAnchorsControl.lean)

## What the two readings measure

Write $p$ for the prime that is 2 modulo 3 and $q$ for the prime that is 1 modulo 3, in either size order. Set $N=pq$, $H=(N-1)/2$, $s=(p-1)/2$, and $h=(q-1)/2$. The sequence $T_n$ is the coefficient of $X^n$ in $(X^2+3X+3)^n$. The readings discussed here are the residues of the genuine integer coefficients $A=T_H$ and $B=T_{H+1}$. The following table describes them in the two prime fields. [Proof of the local formulas and both zero criteria](../PrimeFactors/CubicHasseTwoAnchors.lean) · [Local nonvanishing of the neighbor](../PrimeFactors/CubicHasseWindowNeighbor.lean)

| Reading | Modulo $p$ | Modulo $q$ |
| --- | --- | --- |
| $A$ | 0 | $T_s T_h$ |
| $B$ | $T_h T_{s+1}$ | $T_s T_h$ |

Here $T_h$ is nonzero modulo $q$, and $T_{s+1}$ is nonzero modulo $p$. Therefore $A=0\pmod N$ exactly when $q\mid T_s$. If this happens, the extra reading vanishes precisely when $p\mid T_h$ as well. At 64,367 the two cross coefficients are $T_{95}=0\pmod{337}$ and $T_{168}=183\pmod{191}$. They give $B=134\pmod{191}$ and $B=0\pmod{337}$. At the unbalanced example $T_{29}=0\pmod{52,369}$ and $T_{47}=0\pmod{59}$. The latter kills $T_{26,184}$ modulo 59 because 47 is the lowest base-59 digit of 26,184. [Kernel-checked integer controls](../PrimeFactors/CubicHasseTwoAnchorsControl.lean)

## A guarantee at a fixed gap

Let $d=|p-q|/2$. Suppose $d\le\min(s,h)$, as holds when the larger prime is less than twice the smaller. Define two integer sequences with initial values $U_0=U_1=1$, $V_0=0$ and $V_1=1$. Both obey the same recurrence,

$$
 W_{k+2}=12(k+1)W_{k+1}+3(2k+1)^2 W_k.
$$

Then **both readings vanish exactly when $p\mid V_d$ and $q\mid U_d$**. For $d>0$, $0<V_d\le U_d\le15^d d!$. Consequently, for each fixed gap only finitely many prime pairs can give two zero readings. The determinant $U_d V_{d+1}-U_{d+1}V_d=(-3)^d((2d-1)!!)^2$ gives a further restriction. A prime greater than $\max(3,2d)$ cannot divide both $U_d$ and $V_d$. Simultaneous vanishing requires the two *different* primes to divide their respective terms. [Gap criterion, size bound and determinant](../PrimeFactors/CubicHasseTwoAnchors.lean) · [Split-prime solution](../PrimeFactors/CubicHassePairedTwistsGap.lean)

For **every eligible mixed pair with $|p-q|\le26$** in this band, at least one of the two readings is nonzero. The central reading alone can already vanish at gap 26. At this half-gap the only split primes large enough to matter that divide $U_{13}$ are 3,823 and 2,097,133. Their required partners are 3,797 and 2,097,107, neither of which divides $V_{13}$. This upgrades the guarantee for that first failing gap without assuming an upper bound on the prime sizes. [Two-reading proof](../PrimeFactors/CubicHasseTwoAnchorsControl.lean) · [First single-reading failure](../PrimeFactors/CubicHassePairedTwistsGapControl.lean)

If a balanced pair ever gives two zeros, every reading across a full run of $\min(p,q)$ consecutive indices centered at $H$ will be zero modulo $N$. The entries immediately before and after the run will be nonzero. The reason is that each prime's block is a scalar times the same digit sequence. A zero scalar wipes out its entire block, and two consecutive digit scalars cannot vanish inside the first prime block. [Exact zero-run theorem](../PrimeFactors/CubicHasseTwoAnchors.lean)

## What the bounded census covers

We checked all **348,864** mixed pairs with both primes between 5 and 14,999 and with larger prime less than twice the smaller. The exact integer recurrence generated each coefficient through index 7,500. Each eligible pair then required two modular remainders against the known primes. The larger census is optional. The ordinary regression uses the 966 eligible pairs below 500, direct coefficients at 64,367, and a separate test of the unbalanced counterexample. [Independent recurrence and census](../tests/test_cubic_hasse_two_anchors.py)

| $p\mid T_h$ | $q\mid T_s$ | Pairs |
| --- | --- | ---: |
| No | No | 348,743 |
| Yes | No | 65 |
| No | Yes | 56 |
| Yes | Yes | 0 |

All 56 zero central readings in this finite sample had a nonzero neighbor. The census supplies no full-size success probability. Its inexpensive cross checks use both prime labels. Given only $N$, acquiring either $T_H$ or $T_{H+1}$ involves a coefficient at an index near $N/2$. A direct integer recurrence can compute both in one scan, with one additional step for the neighbor. The intermediate integers grow to at least $H$ bits. The recurrence reduced modulo $N$ can lose divisibility information, and these identities supply no cheap way to obtain the missing anchors. [Acquisition and recurrence limits](what-the-trinomial-recurrence-forgets.md) · [Reconstructing nearby observations after acquiring the anchors](how-many-trinomial-readings-are-near-the-product.md)

To reproduce the larger census from the repository root, run `PYTHONPATH=tests python3 -c 'from test_cubic_hasse_two_anchors import census; print(census(15000))'`.
