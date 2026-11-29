# Predicting 32-bit quadratic readings from a 235-bit seed

For each of $N=33$ and $N=161$, a **235-bit seed** recovered the first seven pairs of quadratic readings and predicted every tested pair through order 64. Across the two products all 104 held-out 32-bit residues agreed with exact calculations. Each pair consists of $F_t=L(-2t,\chi_{-4N})$ and $G_t=L(-2t,\chi_{-8N})$. The replay starts from $t=0,\ldots,6$ and checks every subsequent index through 32 against independent exact Bernoulli sums on the two native character periods. Each prediction feeds the next step. The exact reference values also satisfy both signed recurrences modulo $2^{34}$ at every tested index. [Replay](../experiments/degree_seven_moment_replay.py) · [Recorded inputs and checkpoints](../benchmarks/degree-seven-moment-replay.json)

| Product ($F$ / $G$ in each cell) | $t=7$, order 14 | $t=16$, order 32 | $t=32$, order 64 |
| --- | --- | --- | --- |
| $33=3\cdot11$ | (1,431,563,156 / 91,960) | (1,008,265,988 / 919,152,904) | (2,856,277,508 / 10,015,240) |
| $161=7\cdot23$ | (4,133,332,592 / 695,850,472) | (2,510,807,568 / 337,271,304) | (3,061,236,752 / 3,612,455,944) |

## What the seed stores

Each raw pair uses two 32-bit words. To encode seven such pairs, first form the signed quarters $A=(F+G)/4$ and $B=(F-G)/4$. On the grid with roots $1+16i$, store $A$ at 30-bit precision and reconstruct an integer representative $A_0$ at each index. On the grid with roots $9+16i$, store $B^*=B+(A-A_0)$ at 31-bit precision. The original branch residues are $2(A_0+B^*)$ and $2(A_0-B^*)$ modulo $2^{32}$. The encoder can obtain the correction from the original branch words by computing $B^*=F/2-A_0$. [Encoding and reconstruction proof](../PrimeFactors/PairedGridEncoding.lean)

For each grid the entry at index $r$ uses the coefficients of the monic polynomial with the first $r$ roots. Its leading coefficient is one, so subtracting the terms involving earlier samples recovers the next sample. Each stored entry omits $e_r=4r+v_2(r!)$ guaranteed zero bits. For $r=0,\ldots,6$ the omitted counts are 0, 4, 9, 13, 19, 23 and 28. The two encodings take 114 and 121 bits respectively. This storage bound applies to the finite quadratic readings for nonsquare $N\equiv1\pmod8$. The work of acquiring the initial branch words remains separate. [Grid divisibility on the actual readings](../PrimeFactors/QuadraticMomentGridRecurrence.lean) · [Exact word count](../PrimeFactors/PairedGridEncoding.lean)

The carry occurs in the actual second seed pair for $N=161$. With the original unsigned branch representatives, $A=2{,}147{,}209{,}590$, $A_0=1{,}073{,}467{,}766$ and $B=185{,}186$. The correction adds $2^{30}$ to $B$. Omitting it changes both branch residues by $2^{31}$. The receipt stores one seed per product, in 59 hexadecimal digits with the unused high bit clear. [Recorded carry and packed seeds](../benchmarks/degree-seven-moment-replay.json)

## Why halving a wrapped value loses a bit

Let $u_i$ and $v_i$ be the negated lower coefficients of the two monic polynomials with roots $1+16j$ and $9+16j$, respectively, for $0\le j<7$. These give recurrences on the branch sum and branch difference. To recover each branch modulo $2^{32}$ by halving, the signed recurrences must hold modulo $2^{33}$. The grid bound gives up to $4\cdot7+v_2(7!)+2=34$ bits for the signed sums on a sufficiently large common grid. The two polynomials agree modulo two, so their coefficients can be combined into integers $a_i=(u_i+v_i)/2$ and $b_i=(u_i-v_i)/2$. One step for the branches uses only the seven stored pairs,

$$
F_{t+7}\equiv\sum_{i=0}^6(a_i F_{t+i}+b_i G_{t+i}),\qquad
G_{t+7}\equiv\sum_{i=0}^6(b_i F_{t+i}+a_i G_{t+i})\pmod {2^{32}}.
$$

For $N=161$ at $t=7$, the predicted signed sum and difference reduced to 32 bits are 534,215,768 and 3,437,482,120. Averaging those two representatives gives 1,985,848,944 for the first branch. The true residue is 4,133,332,592, exactly $2^{31}$ higher. A perturbation test flips bit 31 in both coordinates of the last input pair. The two 32-bit signed outputs stay identical while both correct branch outputs change in bit 31. This perturbed seed tests the arithmetic of the update. The original seed comes from the actual quadratic fields. [Paired recurrence and lost bit](../PrimeFactors/PairedMomentRecurrence.lean) · [Grid divisibility](../PrimeFactors/EvenMomentFactorialBounds.lean) · [Wrapped-half control](../benchmarks/degree-seven-moment-replay.json)

At fixed 32-bit precision the update needs 28 coefficient multiplications per predicted pair as implemented. It adds no factor information beyond the starting measurements. The two checked products are small, and the data counts give a sufficient encoding. The smallest possible code for actual products remains open. [Exact-rational reference calculation](../experiments/even_moment_pair_bounds.py)

Run `python3 -m experiments.degree_seven_moment_replay --check` from the repository root to reproduce the comparison.
