# What the first eighth of a character sum reads

For $33=3\cdot11$, the Jacobi symbols at 1 through 4 are $1,1,0,1$. Their sum is odd, and 2 has no square root modulo 33. For $161=7\cdot23$ the first 20 symbols sum to six, and $18^2\equiv2\pmod{161}$. **An even sum is equivalent to a square root of 2 for every product of two distinct odd primes equal to one modulo eight.** This equivalence has an elementary proof in Lean. [Parity and full-width term count](../PrimeFactors/JacobiEighthParity.lean)

Write $N=pq$ and $B=\sum_{1\le t\le\lfloor N/8\rfloor}(t/N)$, using the Jacobi symbol. Each summand is odd exactly when $t$ is coprime to $N$. The missing positions in this interval are the multiples of $p$ and $q$, with no overlap. Consequently,

$$
 B\equiv \lfloor N/8\rfloor-\lfloor p/8\rfloor-\lfloor q/8\rfloor\pmod2.
$$

The two primes have the same remainder $a$ modulo eight. Substituting $p=8u+a$, $q=8v+a$ leaves $\lfloor a^2/8\rfloor$ modulo two. This is even for $a=1,7$ and odd for $a=3,5$. The supplementary law of quadratic reciprocity and the Chinese remainder theorem give precisely the same division for the square question about 2. A reading for $-1$ distinguishes the two classes within each pair. Together the two answers determine the prime sum modulo 64 or 128. [Count of missing positions](../PrimeFactors/FractionalNonunitPrefix.lean) · [Conversion to sum bits](../PrimeFactors/DyadicSquareDecisionReadout.lean)

## Why two class numbers give the same answer

Let $h_4$ and $h_8$ be the ordinary class numbers of the imaginary quadratic fields with fundamental discriminants $-4N$ and $-8N$. The exact identity is

$$
 h_4+h_8=4B.
$$

Divisibility of this sum by eight therefore answers the square question. The identity also holds for every squarefree $N>1$ equal to one modulo eight. Lean takes the two classical full-period Dirichlet class-number formulas as explicit premises. It proves the reduction to the first eighth. The proof of the **parity** criterion above uses only elementary arithmetic and quadratic reciprocity. [Finite transformation](../PrimeFactors/EighthClassNumberTransform.lean) · [Composition using the actual fields](../PrimeFactors/JacobiEighthParity.lean) · [Tomé, equation (1.2)](https://arxiv.org/abs/2307.16775)

To see the reduction, group the terms of each full period by their remainder $s$ modulo $N$. After twice the unnormalized period for $-4N$ is added to the period for $-8N$, the coefficient of $(s/N)$ is $-12N$ at $s\equiv0,1\pmod8$ and $4N$ elsewhere. The complete Jacobi sum is zero. Multiplication by eight identifies the mass in the zero lane with $B$, since $(8/N)=1$. Reflection about $N$ identifies the one lane with the zero lane since $(-1/N)=1$. The resulting moment is $-32NB$, which gives the displayed class-number identity. [Complete-period cancellation and the two residue classes](../PrimeFactors/EighthClassNumberTransform.lean)

| $N$ | Terms in the first eighth | $h_4$ | $h_8$ | $B$ | Is 2 a square? |
|---:|---:|---:|---:|---:|---|
| 33 | 4 | 4 | 8 | 3 | No |
| 65 | 8 | 8 | 4 | 3 | No |
| 161 | 20 | 16 | 8 | 6 | Yes |
| 505 | 63 | 8 | 28 | 9 | No |
| 553 | 69 | 8 | 48 | 14 | Yes |
| 697 | 87 | 8 | 48 | 14 | Yes |

The equal pair $(8,48)$ for 553 and 697 shows the limit of even these two complete imaginary class numbers. Both products equal nine modulo sixteen. Only 697 admits a square root of $-1$. Their respective prime sums are 86 and 58, giving 22 and 26 modulo 32. [Independent field certification and kernel-checked form counts](which-quadratic-class-number-reads-the-second-bit.md)

## What the computation costs

A direct sum at 2,048 bits has at least $2^{2044}$ terms. When the larger prime has 1,024 bits, this is at least $2^{1020}$ times the smaller prime. A scan encounters the first zero at that smaller prime. The equality with class numbers supplies an alternative way to obtain $B$. The best bound discussed here for computing the full imaginary class groups still offers no demonstrated practical gain over general factoring. [Term-count theorem](../PrimeFactors/JacobiEighthParity.lean) · [Class-number algorithms and their assumptions](which-quadratic-class-number-reads-the-second-bit.md)

As a bounded check, take every distinct pair of primes at most 127 with product equal to one modulo eight. There are 99 pairs, covering all four common prime residues. Direct Jacobi sums and independently counted primitive reduced forms agree on $h_4+h_8=4B$ in all 99 cases. The sums take 37,759 symbol evaluations in total. Scanning from one to the first nonunit would visit 3,283 positions in total and gives a factor there. Positive and negative character values both contribute to the *value* of $B$, even though only the zero positions affect its parity. [Jacobi evaluator](../experiments/mixed_ratio_heights.py) · [Reduced-form definition and boundary conventions](../PrimeFactors/DyadicGenus.lean)
