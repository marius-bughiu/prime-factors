# Two exact negative values from one quarter of each period

For every integer $N>1$ equal to one modulo eight, the ninth Bernoulli moments for the two characters of periods $4N$ and $8N$ are integers. Each equals a weighted sum over the first quarter of its period. At $N=33$, these sums give $5{,}595{,}126{,}468{,}736{,}708$ and $2{,}025{,}654{,}230{,}869{,}749{,}320$. Both can be evaluated using the same 16 Jacobi-symbol evaluations. For squarefree $N$, the classical generalized Bernoulli formula identifies the moments with quadratic Dirichlet values at $-8$. The finite identities also apply to imprimitive characters. [Lean proof](../PrimeFactors/NegativeEightQuarterPeriod.lean) · [Exact example](rounding-the-reflected-integer-at-minus-eight.md) · [Analytic identification and denominator theorem, p. 273](https://people.mpim-bonn.mpg.de/zagier/files/acta/71-3/fulltext.pdf)

Write $d=4N$ or $8N$, $m=d/2$ and $\chi(a)=(a/N)\chi_{-4}(a)$ or $(a/N)\chi_{-8}(a)$, respectively. Define
\[
W(m,a)=a^8-4ma^7+14m^3a^5-28m^5a^3+17m^7a.
\]
Then the exact finite value is
\[
V=\sum_{0\le a<d/4}\chi(a)W(m,a).
\]
In the original formula, pair $a$ with $a+m$. The character changes sign. Subtracting the two ninth Bernoulli numerators leaves $90mW(m,a)$. After division by $90d$, the result has a factor of one half. Pairing $a$ with $m-a$ preserves both the character and the Euler weight and removes this half. For $d=8N$ the midpoint $2N$ is even, and for $d=4N$ its Jacobi symbol is $(N/N)=0$. At the exceptional $N=1$ the second argument fails and the $-4$ character gives the half-integer $1385/2$. [Polynomial and both reflections](../PrimeFactors/NegativeEightQuarterPeriod.lean) · [Euler polynomial symmetry](https://dlmf.nist.gov/24.4.E4)

When only the low bits matter, $W(2N,a)$ is always 9 modulo 16 at odd $a$, and $W(4N,a)$ is always 17 modulo 32. These constant weights follow from $a^8\equiv1\pmod{32}$ and the displayed polynomial. The finite sum therefore gives an independent route to low-order residues using only signed counts. [Weight congruences](../PrimeFactors/NegativeEightQuarterPeriod.lean)

For both values together, take the odd integers $1\le a<N$. In the longer quarter, use $a$ and $2N-a$. Their Jacobi symbols coincide because $N\equiv1\pmod4$. The odd center $N$ has zero symbol. Each of the $(N-1)/2$ symbol evaluations thus supplies all the weights involving that residue. Over the 70 selected products through 1,457, the implementation made 26,284 such evaluations. All 140 resulting integers agreed with an independent pair of complete-period sums using 315,828 odd summands. The counts describe different operations. The full-period implementation also reuses Jacobi symbols within each period. At 2,048 bits even the shorter calculation still visits at least $2^{2046}$ odd positions for an eligible input. [Reproducer](../experiments/negative_eight_tame_pair.py) · [Census and operation counts](../benchmarks/negative-eight-tame-pair.json)
