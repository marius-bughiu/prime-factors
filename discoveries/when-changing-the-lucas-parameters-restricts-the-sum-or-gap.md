# When changing the Lucas parameters restricts the factor sum or gap

Two modular readings of a Lucas sequence can restrict the sum or gap of the prime factors, including on products for which the fixed trace-three reading fails. In two selected examples the surviving integers are **6,482 among 51 possible sum candidates** and **102 among 27 possible gap candidates**. Even after an independent square test modulo 256, the public interval still contained six and four candidates, respectively. Lean verifies the unique lifts using only the two observations, the product and the factor widths. [General readout and checks](../PrimeFactors/VariableLucasReadout.lean) · [Independent replay](../tests/test_variable_lucas_readout.py)

## What the two readings measure

Assume $N=pq$ for distinct odd primes. Choose integer parameters $P,Q$, form $D=P^2-4Q$, and check that $Q$ and $D$ are each coprime to $N$. The integer sequence has $U_0=0$, $U_1=1$ and $U_{j+2}=P U_{j+1}-Q U_j$. The public Jacobi symbol $s=(D/N)$ fixes the index $E=N-s$. Choose a known prime power $H=r^k$ dividing $E$. The readings required are $U_E=0\pmod N$ and $U_{E/r}\ne0\pmod N$. When both hold, the allowed classes are as follows. [Readout theorem](../PrimeFactors/VariableLucasReadout.lean)

| Public symbol | Quantity | Allowed residues modulo $H^2$ |
| --- | --- | --- |
| $+1$ | $p+q$ | $N+1$ and $-(N+1)$ |
| $-1$ | $q-p$ | $N-1$ and $-(N-1)$ |

Write $s_p=(D/p)$ and $s_q=(D/q)$. Each prime has a local rank, the least positive index where the recurrence vanishes modulo that prime. The public pass at $E$ places both ranks inside $\gcd(p-s_p,q-s_q)$. A miss at $E/r$ forces the least common multiple of the ranks to contain the entire known $r$-power $H$. Thus $H^2$ divides $(p-s_p)(q-s_q)$. Expanding gives $s_q\,p+s_p\,q\equiv N+s\pmod{H^2}$. Moreover, if the missed residue has gcd one with $N$, **each** local rank contains $H$. In that case the failed reading itself yields no proper factor by a gcd. [Local ranks](../PrimeFactors/VariableLucasRank.lean) · [Unit miss and signed congruence](../PrimeFactors/VariableLucasReadout.lean)

## Two measured products

| Quantity | Sum example | Gap example |
| --- | ---: | ---: |
| $N$ | 10,084,177 | 37,399 |
| Factor widths | 12 bits each | 8 bits each |
| $(P,Q)$ and $D$ | $(2,-1)$, $8$ | $(1,-3)$, $13$ |
| $s$ and $E$ | $+1$, 10,084,176 | $-1$, 37,400 |
| $r$ and $H$ | $3$, $3^4=81$ | $5$, $5^2=25$ |
| $U_E\bmod N$ | 0 | 0 |
| $E/r$ and $U_{E/r}\bmod N$ | 3,361,392 and 3,761,229 | 7,480 and 15,741 |
| Fixed $(3,1)$ at its own index | 5,279,340 | 31,043 |
| Allowed classes | 79, 6,482 modulo 6,561 | 102, 523 modulo 625 |
| Factors checked afterward | $2,593\times3,889$ | $149\times251$ |

All four nonzero entries in the two residue rows have gcd one with the corresponding product. Both parameter choices are regular in the sense that their positive-index integer terms never vanish identically. The examples were selected by a bounded search over small parameters and prime pairs. [Checked products and observations](../PrimeFactors/VariableLucasReadout.lean) · [Classification of integer zeros](which-lucas-parameters-always-pass.md)

For an upper factor bound $U=2^b-1$, the product gives $\lceil2\sqrt N\rceil\le p+q\le\lfloor U+N/U\rfloor$ and $0<q-p\le U-\lceil N/U\rceil$. Odd factors also give $p+q\equiv N+1\pmod4$ and $q-p\equiv N-1\pmod4$. The sum candidates therefore run from 6,354 to 6,554 by fours, and the gap candidates from 2 to 106 by fours. For the independent dyadic check, $(p+q)^2/4-N$ and $(q-p)^2/4+N$ must be squares. Enforcing this modulo 256 leaves the six sum candidates $6{,}370,6{,}382,6{,}418,6{,}430,6{,}482,6{,}498$, or the four gap candidates $22,90,102,106$. Only one in each list has the measured Lucas residue. These are counts of arithmetic candidates before a full integer square check. [Candidate sets and exact filter](../tests/test_variable_lucas_readout.py)

The checked evaluator carries $(U_j,U_{j+1})$ modulo $N$ and takes one doubling step per index bit, with one optional advance when the bit is set. Evaluating the two variable readings separately costs 46 bit steps on the sum input and 29 on the gap input. The fixed-parameter comparisons take another 24 and 16 steps. Computing the Jacobi symbol, identifying $r^k\mid E$, taking gcds and testing the remaining lift are additional work. On these small inputs a parity-aware Fermat search already finds the factors after 33 and four midpoint square tests. These operation counts use different primitives. [Binary recurrence and certified sample values](../PrimeFactors/VariableLucasReadout.lean) · [Fermat baseline](../tests/test_variable_lucas_readout.py)

A checked population bound places these examples in context. Among all products of two distinct 1,024-bit primes that have 2,048 bits, fewer than one product in $2^{482}$ passes even the first test for *any* regular integral pair with $|P|,|Q|\le256$. A smaller successful example establishes that changing the parameters can supply additional information, while the finite bound limits how often this route is available at the target width. [Bound for the entire parameter box](../PrimeFactors/VariableLucasHeightPopulation.lean)
