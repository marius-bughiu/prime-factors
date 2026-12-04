# Which digit assignments can be skipped before taking a square root?

Given the signed digits of $N$, each digit can go into a first group $S$, a second group $T$, or the remainder. The square test uses $D=(N-S-T)^2-4ST$. Reducing $D$ modulo small primes lets the search skip many integer square roots. Lean gives an exact count for modulus three from the digits of each individual input. [The square certificate](when-a-square-from-two-digit-bands-certifies-a-factor.md) · [Exact count for a given word](../PrimeFactors/SignedBandResidueSieve.lean)

## The count for the actual input

Suppose $N$ has $h$ occupied digits and $3$ does not divide $N$. The number of ordered assignments rejected by the modulo-three sieve is exactly

$$3^{h-1}+\varepsilon\,3^{\lfloor(h-1)/2\rfloor}.$$

To find the sign, reduce each signed digit contribution $+2^i$ or $-2^i$ modulo three. Count the occurrences of $+1$ and subtract the occurrences of $-1$. Reduce that difference modulo twelve. At remainders 1, 2, 10 and 11, $\varepsilon=-1$. At 4, 5, 7 and 8, $\varepsilon=1$. The excluded multiples of three cannot occur under the assumption on $N$. If three divides $N$, every assignment passes. Empty groups always pass the modular check, so excluding them from the search leaves the same number of rejections.

For an odd prime $\ell$ that does not divide $N$, the entire grid of ordered residues $(S,T)$ has exactly $\ell(\ell+1)/2$ passing pairs out of $\ell^2$. The map $(S,T)\mapsto(S-T,D)$ is a bijection on that grid. At primes dividing $2N$ every residue pair passes. Counts on whole grids multiply across the primes of any squarefree modulus by the Chinese remainder theorem. The signed digits of a fixed integer visit the grid with unequal frequencies. The experiment keeps those multiplicities when combining primes. [Residue-grid theorem](../PrimeFactors/SignedBandResidueGrid.lean)

## Cost on all 120 prime pairs in a fixed interval

The search separates the last four digits, groups their assignments by the residues of their two sums and reuses the groups at every compatible prefix. This avoids applying an integer square root to each rejected assignment. The baseline also skips negative discriminants.

| All distinct prime pairs from 127 through 199 | Integer square roots | Modular tests on pairs of residue groups | Exact squares retained |
| --- | ---: | ---: | ---: |
| Direct | 137,832 | 0 | 304 |
| Modulo 3 | 85,964 | 7,002 | 304 |
| Modulo 15 | 49,224 | 94,275 | 304 |

Each exact square in this table is an ordered assignment, so a group swap counts separately. On the eleven-digit example $14{,}767{,}691=3{,}691\cdot4{,}001$, the modulo-three test rejects 59,292 of the 177,147 assignments, including the empty-group assignments in the denominator. The direct search takes 145,656 integer roots. Using modulus 15 takes 57,004 roots and 14,112 modular tests on pairs of residue groups. The same two ordered square hits survive. The number of assignments remaining after the modulo-three test still grows exponentially with $h$. [Reproduce the controls and optional timings](../experiments/signed_band_residue_sieve.py)

## Composites where every assignment misses

For $m\ge2$, $2^m+1$ has no passing pair. The two positive terms exhaust the digits, leaving a negative discriminant. For $2^m-1$ the signs are opposite, and a square exists exactly when $m$ is even. The two readouts are then $2^{m/2}-1$ and $2^{m/2}+1$. This gives infinite families of composites that every choice misses. For instance, $2^{2k+3}+1$ is divisible by three, and $2^{6k+9}-1$ is divisible by seven. The first family includes the 2,048-bit input $2^{2047}+1$.

For three positive nonadjacent digits $1+2^i+2^j$ with $2\le i\le j-2$, a passing pair exists exactly when $j+2=2i$. In that case the input equals $(1+2^{i-1})^2$ and the readout recovers its square root. Examples distinguish the boundary. The test finds 9 at 81, yet misses both $21=3\cdot7$ and $529=23^2$. Even knowing an input is a square does not guarantee this digit test has a passing assignment. [Classifications and checked examples](../PrimeFactors/SignedBandObstruction.lean)
