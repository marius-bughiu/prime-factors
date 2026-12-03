# How often does a second Lucas reading give a unit or a factor?

For $N=37{,}399=149\cdot251$, exactly 577 norm residues pass the first Lucas test with negative public Jacobi sign, at any fixed trace coprime to $N$. The second test at index 7,480 gives **a unit for 400, a proper factor by gcd for 160, and another zero for 17**. Thus 400 of those 577 first passes supply the stronger unit reading. Among *all* 36,603 admissible norm residues, the fraction producing this pair of public readings is $400/36{,}603$. These counts describe the selected product exactly. [Second-reading theorem](../PrimeFactors/LucasSecondReadingCounts.lean) · [First-test population and denominator](how-many-lucas-norms-pass-at-a-fixed-trace.md)

## A count for any second index

Fix distinct odd primes $p,q$, put $N=pq$, and fix an integer trace $P$ coprime to $N$. Each norm $0\le Q<N$ with $\gcd(Q(P^2-4Q),N)=1$ is counted once. Write $D=P^2-4Q$, $s=(D/p)$ and $t=(D/q)$. First require that the Lucas term $U_E(P,Q)$ vanishes modulo $N$ at the public index $E=N-st$. Within this first-test class let
$$
G=\gcd(p-s,q-t),\qquad C=\left\lfloor\frac{G-1}{2}\right\rfloor.
$$
There are $C^2$ choices with those two local signs. Pick any positive second index $j$ and set $c=\lfloor(\gcd(G,j)-1)/2\rfloor$. The second observation has the following exact counts. [First-test count](../PrimeFactors/UniformLucasNormExact.lean) · [Four cells and their measured gcds](../PrimeFactors/LucasSecondReadingCounts.lean)

| $\gcd(U_j,N)$ | Norm residues |
| --- | ---: |
| 1 | $(C-c)^2$ |
| $p$ | $c(C-c)$ |
| $q$ | $c(C-c)$ |
| $pq$ | $c^2$ |

Among the $C$ first-pass roots in each prime field, exactly $c$ also vanish at $j$. Their local ranks divide both $G$ and $j$, equivalently $\gcd(G,j)$. The exact one-field count at that index gives $c$. The Chinese remainder theorem pairs any first-field norm with any second-field norm exactly once. This gives all four entries, including zero-sized classes. The formulas use the factors for counting. An actual reading requires the trace, norm, modulus, index and ordinary modular recurrence evaluation. [Local root counts](../PrimeFactors/LucasNormExactCount.lean) · [Modular recurrence and readout costs](when-changing-the-lucas-parameters-restricts-the-sum-or-gap.md)

## What happens at 37,399

A negative public sign gives $E=37{,}400$. Take $j=E/5=7{,}480$. The 577 negative-sign first passes split as follows. [Lean check of the larger class](../PrimeFactors/LucasSecondReadingCounts.lean) · [Independent replay over all 37,399 norms at trace one](../tests/test_lucas_second_reading_counts.py)

| $(s,t)$ | $G$ | First passes | Gcd 1 | Gcd 149 | Gcd 251 | Gcd 37,399 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $(+,-)$ | 4 | 1 | 0 | 0 | 0 | 1 |
| $(-,+)$ | 50 | 576 | 400 | 80 | 80 | 16 |

In the second row, $C=24$ and $c=4$, so the unit fraction conditional on *these particular local signs and the first pass* is $400/576=25/36$. Only the sign product is directly public. Conditioning on the negative public sign and first pass gives $400/577$. Four further admissible norms pass the first test with a positive public sign. Their first index is 37,398, which five does not divide. [All-sign first-test counts](how-many-lucas-norms-pass-at-a-fixed-trace.md)

The earlier example uses $P=1,Q=-3$, represented here by $Q=37{,}396$. It has $D=13$ for the integer representative $-3$, local signs $(-,+)$ and $U_{7{,}480}\equiv15{,}741\pmod N$, a unit. The original signed congruence restricts the factor gap using $5^2\mid E$. The count here explains exactly how often that kind of reading occurs when the norm varies over this one product. It covers the full norm residue space, including first passes whose integer terms are zero. [Checked example and interpretation](when-changing-the-lucas-parameters-restricts-the-sum-or-gap.md)
