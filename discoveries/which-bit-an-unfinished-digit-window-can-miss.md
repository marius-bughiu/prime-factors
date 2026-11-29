# Which sum bit can an unfinished digit window miss?

For 2,993 = 41 × 73 and 25,009 = 89 × 281, the primes in each pair agree in all five lowest binary digits. Both products are 433 modulo 512. Their sums are 114 and 370. Thus the known agreement through five digits guarantees the lowest eight bits of the signed sum, while the ninth can differ.

For 65 = 5 × 13 and 17,473 = 101 × 173, the primes in each pair differ only at position 3 among their six lowest digits. Both products are 65 modulo 512 and their sums are 18 and 274. Again the ninth bit can differ. The corresponding ordinary Jacobi prefix parities agree throughout each specified window. [Prime witnesses and the general bound](../PrimeFactors/IncompleteDyadicSharpness.lean) · [Direct character comparisons](../tests/test_incomplete_dyadic_precision.py)

## Why more public product bits need not settle the next bit

Two prototype residue pairs, $(1,uv)$ and $(u,v)$, have the same integer product. Their sums differ by $(u-1)(v-1)$. Choose any finite precision for the public product. Dirichlet's theorem supplies distinct, arbitrarily large primes at both positions of each pair in the specified odd residue classes. This also works when the two prototype residues coincide.

* If all the lowest $h\ge3$ digits match, take $u=v=1+2^{h-1}$. Both prototype pairs have zero XOR modulo $2^h$, and their sums differ by exactly $2^{2h-2}$.
* If the only differing bit in the window is $a$ with $3\le a<h$, put $d=\max(a+1,h-1)$, $u=1+2^d$ and $v=u+2^a$. Both XORs are $2^a$ modulo $2^h$. The difference of their sums is $2^d(2^d+2^a)$. Because $d>a$, it is an odd multiple of $2^{a+d}$.

These examples prove sharpness for a specified finite window together with as many low product bits as desired. Taking a new parity outside the window can improve the answer. Both factors and the full product can differ between the two inputs. [Construction with actual primes and measured readings](../PrimeFactors/IncompleteDyadicSharpness.lean) · [Positive precision theorem](../PrimeFactors/IncompleteDyadicPrecision.lean)
