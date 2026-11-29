# What one square decision tells us about the prime sum

Take $568{,}759$. Its remainder modulo eight is seven. The question for this input is whether **two has a square root modulo the product**. It does. The certificate $49{,}580^2=4{,}322\cdot568{,}759+2$ can be checked by multiplication. From that answer alone, the primes must add to eight modulo 16. Changing a single product bit gives $830{,}903$. It also leaves seven modulo eight, yet its answer is negative and the primes add to zero modulo 16. Both inputs have twenty bits and both pairs of prime factors have ten bits each. [Lean certificates for both decisions](../PrimeFactors/DyadicSquareDecisionControls.lean)

## Which question to ask

For $N=pq$ with distinct odd primes, choose one integer $d$ from the table. Let $S=p+q$. The two answer columns give $S$ modulo 16.

| Public condition | $d$ | If $x^2\equiv d\bmod N$ has a solution | If it has none |
| --- | ---: | --- | --- |
| $N\equiv1\bmod4$ | $-1$ | $N+1$ | $-(N+1)$ |
| $N\equiv3\bmod8$ | $-2$ | $N+1$ | $N+9$ |
| $N\equiv7\bmod8$ | $2$ | $N+1$ | $N+9$ |

For $N\equiv5\bmod8$ the first row even determines $S$ **modulo 32**. On every branch, a positive answer is equivalent to $16\mid\varphi(N)$ because $\varphi(N)=N+1-S$. The supplementary laws of quadratic reciprocity determine the local signs at each prime. The choice of $d$ makes the signs agree. Their common sign chooses the sum residue. The ordinary Jacobi symbol $(d/N)$ multiplies those signs and always returns $+1$. It costs little to compute, but supplies none of the missing decision. [All cases, totient equivalence and Jacobi symbol](../PrimeFactors/SingleSquareSumModSixteen.lean)

| $N$ | Certified factorization | $d$ | Has a square root | $S\bmod16$ |
| ---: | --- | ---: | --- | ---: |
| 534,419 | $547\cdot977$ | $-2$ | Yes, $146{,}239^2+2=40{,}017N$ | 4 |
| 665,491 | $677\cdot983$ | $-2$ | No | 12 |
| 568,759 | $607\cdot937$ | $2$ | Yes, $49{,}580^2=4{,}322N+2$ | 8 |
| 830,903 | $883\cdot941$ | $2$ | No | 0 |

We chose the pairs to exhibit a single changed input bit. Each negative answer can be independently checked using the certified prime factors and quadratic reciprocity. A user who knows only the product still needs a way to decide whether the root exists. The classical quadratic-residuosity problem makes this distinction explicit. Its usual hardness assumption concerns general inputs to that decision problem. We establish no comparable hardness claim for these three fixed radicands. [Numerical controls](../PrimeFactors/DyadicSquareDecisionControls.lean) · [Goldwasser and Micali, *Probabilistic Encryption*](https://people.csail.mit.edu/silvio/Selected%20Scientific%20Papers/Encryption/Probabilistic_Encryption.pdf)

The gain from one answer has a sharp local limit. For every eligible input, another semiprime agrees on the product modulo 64 and on the answer, yet differs on the next sum bit after the guaranteed four or five. The second semiprime in this proof has primes at most 661. This comparison allows a change of product size. [Next-bit witnesses](../PrimeFactors/SingleSquareSumModSixteen.lean)

## What a second answer can buy

When $N\equiv1\bmod8$, the two primes have the same residue modulo eight. Knowing whether $-1$ and $2$ have square roots modulo $N$ determines that common residue $a$. For the two answers in that order, yes/yes gives 1, yes/no gives 5, no/yes gives 7 and no/no gives 3. In the other product classes one selected answer already determines the unordered pair of residues. One representative of that pair is enough. [From square decisions to the factor class](../PrimeFactors/DyadicSquareDecisionReadout.lean)

Given the representative $a$, the product specifies how many consecutive low bits of the sum are fixed. The sum itself is $a^{-1}(a^2+N)$ modulo the power of two in the table. The inverse of the small odd integer $a$ is inexpensive to compute.

| Observable data | Guaranteed low sum bits |
| --- | ---: |
| $N\equiv3\bmod4$ | 4 |
| $N\equiv5\bmod8$ | 5 |
| $N\equiv1\bmod8$ and $N\equiv a^2\bmod16$ | 6 |
| $N\equiv1\bmod8$ and $N\not\equiv a^2\bmod16$ | 7 |

These counts specialize the existing fixed-divisor theorem for one supplied factor remainder. They are sharp for modular factor pairs even if arbitrarily many product bits are supplied. In the four-, five- and seven-bit cases every candidate sum matching the specified low bits has compatible modular factor pairs at every higher precision. [Fixed-divisor theorem](../PrimeFactors/FactorClueSumPrecision.lean) · [Precision table and explicit modular witnesses](../PrimeFactors/EightResidueSumPrecision.lean) · [All higher lifts](../PrimeFactors/EightResidueSumImage.lean)

In the six-bit case there are gaps. Once a proposed sum $s$ matches the forced six bits, $256$ divides $s^2-4N$. At precision $k+6$ its modular attainability is equivalent to $(s^2-4N)/256$ being a square modulo $2^k$. At eight further bits, just 44 of the 256 extensions occur. At $N=17\cdot97$, the numbers 114 and 178 agree modulo 64, but only 114 is attainable modulo 256. The test uses the product and proposed sum directly. A compatible modular pair can have composite coordinates. [Square criterion from the public discriminant and exact density](../PrimeFactors/EightResidueSumImage.lean)

## Can the product's low bits supply the missing answer?

Fix any particular 160-bit product suffix ending in 001. Among modular unit pairs with that suffix, four distinct sum remainders modulo 32 occur equally often. Under the explicit arithmetic-progression estimates of Ernvall-Hytönen and Palojärvi assuming Dirichlet GRH, the share for **each** of those remainders among actual full-width prime pairs with that suffix is within $2^{-148}$ of one quarter.

Even an adviser who knows both factors and may send one bit can select only two answers for a decoder that sees just the fixed suffix and that bit. Its success rate for the five sum bits is at most $1/2+2^{-147}$. This is a limit on that decoder's observations. A calculation using the rest of the product has more information. The theorem transfers a known explicit prime-count bound to the complete population of distinct 1,024-bit primes whose product has 2,048 bits. [Conditional frequency for every subset of outcomes and the one-bit limit](../PrimeFactors/FourDyadicSumBranches.lean) · [Ernvall-Hytönen and Palojärvi, Corollary 2](https://arxiv.org/pdf/2003.01925#page=2)
