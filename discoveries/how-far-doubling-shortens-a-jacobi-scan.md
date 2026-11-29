# How far doubling shortens a Jacobi scan

For a nonsquare $N$ congruent to 1 modulo 8, all even-order readings of the two dyadic characters already follow from Jacobi prefixes through the first quarter of the period. Every symbol in that quarter can be reconstructed using direct samples through $3N/17$ when $N>5$. Further reductions lower the fraction to about 17.5092% for a 2,048-bit input. A forward table still processes a number of indices proportional to $N$. [Quarter-grid reconstruction](../PrimeFactors/QuarterJacobiPrefixGrid.lean) · [Jacobi descent](../PrimeFactors/DyadicJacobiPrefixDescent.lean)

## The first fifth needs only one residue class

Write $J(t)=(t/N)$. Both $J(2t)=J(t)$ and $J(N-t)=J(t)$ hold. If $N/5<t\le N/4$, the index $s=N-4t$ lies between zero and $N/5$ and has the same symbol. As $t$ increases, the replacement indices decrease in steps of four. To obtain any prefix through $X\le N/4$, sum the consecutive symbols through $\min(X,\lfloor N/5\rfloor)$. Then add the previously sampled symbols congruent to $N$ modulo four between $N-4X$ inclusive and $N-4\lfloor N/5\rfloor$ exclusive. [Exact change of index and cutoff](../PrimeFactors/FifthJacobiPrefixScan.lean)

The fraction $1/5$ is sharp if the only known properties of an integer weight are periodicity, evenness, invariance under doubling, a zero at the origin, and zero total over the period. Set $N=15h$ with $h=7+72b$. On one period, give weight $+2$ to $5h,10h$ and $-1$ to $3h,6h,9h,12h$. All other weights are zero. Doubling and negation preserve each of those sets. The total is zero, and all observations at indices strictly below $N/5$ coincide with the zero weight. Yet the quarter prefix equals $-1$. At the one-eighth and three-eighths endpoints the prefixes are 0 and 1, so even the two signed order-zero combinations at modulus 8 differ from those of the zero weight. This example applies to abstract integer weights. Its exceptional positions have a common divisor with $N$, where a genuine Jacobi symbol vanishes. [Infinite counterexample family](../PrimeFactors/FifthJacobiPrefixScan.lean)

## Smaller cutoffs for the Jacobi symbol

Suppose $3N/17<t<N/5$. Then $|16t-3N|<t$. Multiplying the argument by 16, subtracting a multiple of $N$ and taking the absolute value preserve $J(t)$. If $5t=N$ and $N>5$, then $t$ shares a nontrivial divisor with $N$ and $J(t)=0$. Together with the first-fifth rule, this gives either an explicitly known zero or an earlier table entry at every index above $3N/17$ through $N/4$. [Verified predecessor and decoder](../PrimeFactors/DyadicJacobiPrefixDescent.lean)

The construction iterates. If the current cutoff is $a/(d+1)$ with $d$ a power of two, the next cutoff is $a(d-1)/(d^2+1)$. Strictly between them, $|d^2t-a(d-1)N|$ is smaller than $t$. At equality with the older cutoff, $(d+1)t=aN$. A nonzero Jacobi symbol would make $t$ coprime to $N$ and hence $N$ would divide $d+1$. The required hypothesis for this step is $N>d+1$. [Finite induction and boundary proof](../PrimeFactors/DyadicJacobiPrefixDescent.lean)

| Direct samples through this fraction | Condition on $N$ |
| --- | --- |
| $1/5$ | $N\equiv1\pmod8$ |
| $3/17$ | Also $N>5$ |
| $45/257$ | Also $N>17$ |
| $11475/65537$ | Also $N>257$ |

These fractions are the thresholds of known periodic orbits of the doubling map. The associated limit is $1-2\tau$, approximately $0.175091932719785$, where $\tau$ is the Thue–Morse constant. The Lean result uses finite stages. For every eligible $N\ge2^{2047}$ it certifies the tenth fraction strictly between $0.175091932719$ and $0.175091932720$. This bound does not establish optimality for genuine Jacobi characters. [Finite precision certificate](../PrimeFactors/DyadicJacobiPrefixDescent.lean) · [Ermann, §3.2, equations (4)–(5)](https://arxiv.org/html/2611.28242v1#S3.SS2) · [Nilsson on the limiting threshold](https://arxiv.org/abs/1002.4614)

At $N=1769$ the quarter ends at 442. The $45/257$ cutoff asks for 309 direct positive samples. A forward table fills the remaining 133 positions by index calculations and earlier lookups. For example, $311$ maps to $|256\cdot311-45\cdot1769|=11$ and both symbols are 1. At $N=105$ the exceptional index $21$ gives a zero. Reusing a table entry takes space. Recomputing an individual entry recursively can repeat work when many prefixes are requested. These are reductions in direct Jacobi calls within a linear scan, with no measured factoring speedup. [Checked controls](../PrimeFactors/DyadicJacobiPrefixDescent.lean)
