# What naming the three cubic roots reveals

Choosing the roots in advance changes what can be observed. Draw two units $x,y$ modulo $N=pq$ and set $z=(xy)^{-1}$. Retain draws for which all three remain distinct at each prime. If powering by $N$ preserves both cubic coefficients, each prime permutes the three named positions. Comparing the powered roots with the originals tells whether a single permutation works at the product. If the permutations differ, the global comparison alone leaves the two individual local labels unspecified. All six possible global matches use the same two ordinary powers $x^N,y^N$; the powered third root is forced by the product. The extra distinction therefore comes from supplying the roots. [Two-comparison theorem](../PrimeFactors/CubicOrderedSplit.lean) · [Global matching theorem](../PrimeFactors/CubicOrderedSplitCRT.lean)

At $17\cdot19=323$, there are 57,960 retained ordered draws. Both coefficients stay fixed on 864 draws. In 576 of them the local permutations differ, although their parities agree in every case. This is about 0.99% of all initially distinct draws and exactly two thirds of the stationary draws. [Direct enumeration](../tests/test_cubic_ordered_split.py)

## Count for each named permutation

In a cyclic group of order $m$, let $k>0$ be the exponent. Set $g=\gcd(k-1,m)$, $c=\gcd(g,3)$, $h=\gcd(k^2-1,m)$ and $j=\gcd(k^2+k+1,m)$. There are $m^2-3m+2\gcd(m,3)$ ordered choices with distinct roots before testing stationarity. The count for each specified permutation is as follows. [Finite-group proof](../PrimeFactors/CubicOrderedSplit.lean)

| Specified permutation | Number of such permutations | Ordered choices per permutation |
| --- | ---: | ---: |
| Identity | 1 | $I=g^2-3g+2c$ |
| A specified transposition | 3 | $T=h-g$ |
| A specified three-cycle | 2 | $C=j-c$ |

Each unordered fixed set has six orderings. If its power action fixes every root, all six orderings have the identity label. A transposition appears under two orderings for each of its three labels. A three-cycle appears under three orderings for each of its two labels. This also applies when some types have count zero. [Unordered count](../PrimeFactors/CubicSplitExactCount.lean) · [Ordered counts](../PrimeFactors/CubicOrderedSplit.lean)

At prime $p$, the exponent $pq$ acts as $q$ on its units. Take $(I,T,C)$ at $(m,k)=(p-1,q)$ and $(i,t,c')$ at $(q-1,p)$. CRT multiplies the counts for a chosen pair of labels. The count with opposite parities is $3T(i+2c')+3t(I+2C)$. Counting every pair of unequal permutations adds $6Tt+2(Ic'+Ci+Cc')$. The first extra term counts different transpositions. The other terms count different even permutations. [CRT counts](../PrimeFactors/CubicOrderedSplitCRT.lean)

| Selected product | Initially distinct | Stationary | Unequal labels | Opposite parities |
| --- | ---: | ---: | ---: | ---: |
| $5\cdot7$ | 144 | 72 | 48 | 0 |
| $11\cdot13$ | 8,208 | 0 | 0 | 0 |
| $13\cdot17$ | 23,940 | 540 | 408 | 216 |
| $17\cdot19$ | 57,960 | 864 | 576 | 0 |
| $11\cdot19$ | 19,872 | 288 | 192 | 0 |
| $23\cdot43$ | 690,480 | 1,440 | 1,200 | 720 |

For twin primes $q=p+2$ with $p\ge5$, the larger prime sees exponent $p\equiv-1\pmod{q-1}$. It can only transpose two roots, with $q-3$ choices per transposition. The smaller prime sees exponent $3\pmod{p-1}$. Its count per transposition is $\gcd(8,p-1)-2$, and per three-cycle is $\gcd(13,p-1)-1$. Thus a parity difference at twins requires $13\mid p-1$. Different transpositions can occur even when that condition fails. The non-twin example $13\cdot17$ exhibits both sources of disagreement. The six product rows were counted from actual modular powers and both symmetric coefficients. [Reproducible tests](../tests/test_cubic_ordered_split.py)

The choice of distribution can reverse what the parity reading shows. At $209=11\cdot19$, zero of the 288 stationary ordered split draws have opposite parities. When the coefficients instead range over the full regular plane at the same product, 36 of the 81 stationary coefficient pairs have opposite parities. The deliberately split sample makes the individual positions available while excluding all mixed and irreducible local spectra. [Full coefficient-plane comparison](how-many-stationary-cubics-exchange-two-roots.md) · [Ordered split replay](../tests/test_cubic_ordered_split.py)
