# Choosing one of five binomial readings

Suppose we can ask for one remainder of the reduced binomial coefficient, choosing a prime from 17, 19, 23, 29 and 31. In the exact uniform residue model, choosing the prime from the public product raises the chance of identifying one residue of the larger factor from **50.3906%** for the best fixed prime to **63.0448%**. The finite comparison is unconditional. Under explicit prime-count estimates the same rates hold to within relative error $2^{-239}$ on two specified intervals of actual 1,024-bit primes. The answer narrows the factor to one congruence class at the chosen prime. The cost of acquiring that binomial reading is still open. [Exact finite rate and transfer](../PrimeFactors/PascalFiveChoiceRate.lean) · [Prime intervals and assumptions](how-a-five-prime-menu-transfers-to-full-width-products.md)

## A decision made before the measurement

For $N=pq$ with distinct odd primes $p<q<2p$, write $C=\binom{N-1}{2\lfloor\sqrt N\rfloor}\bmod N$. At a candidate observation prime $\ell$, the public parameter is $a=2N\bmod\ell$. For each of the $\ell-1$ nonzero candidate classes $x$ for $q$, compute the doubled reading $x^2-3x+2-a/x\bmod\ell$. Let $U_\ell(a)$ count those classes that give a different reading from every other class. Choose the prime with the largest $U_\ell(a)/(\ell-1)$. Once the actual reading arrives, count its matching classes. The exact tables need only the five small fields; they can be computed once and reused. [Checked score tables](../PrimeFactors/PascalReadingScoreTable.lean) · [Optimality for a unique residue](../PrimeFactors/PascalFiveChoiceAggregation.lean)

For $5{,}723=59\cdot97$, the procedure chooses 29 because 19 of its 28 possible factor classes would be singled out. The actual value is $C=4{,}501$, and it gives just the class $q\equiv10\bmod29$. Modulo 17 the actual reading would allow two classes; modulo 31 it would allow three. Even a unique answer modulo 29 leaves one of the 28 nonzero residue classes. The rest of the 1,024-bit prime would still need to be determined on a full-width input. [Reproduce the example](../experiments/pascal_five_choice_rate.py)

## What is counted

Set $M=17\cdot19\cdot23\cdot29\cdot31=6{,}678{,}671$. Sample the ordered pair of factor classes $(p,q)$ uniformly among the units modulo $M$. The change of coordinates $(p,q)\mapsto(2pq,q)$ is a bijection. The Chinese remainder theorem splits each coordinate into five independent unit classes. Even after all five product classes are known, the factor class at each prime is uniform. Optimizing the single-prime score on each product class therefore optimizes the overall success count among selectors using that product-class vector. [CRT and decision model](../PrimeFactors/PascalFiveClassChooser.lean)

| One reading per product | Successful unit-class pairs | Total unit-class pairs | Success |
|---|---:|---:|---:|
| Best fixed prime, 17 | 14,273,768,678,400 | 28,326,238,617,600 | 50.3906% |
| Product-dependent choice | 17,858,229,020,160 | 28,326,238,617,600 | 63.0448% |

For each score threshold, the number of product vectors with all five scores below or at the threshold is the product of five local counts. Subtracting the previous threshold count gives the number attaining each maximum. This gives the table without enumerating 28 trillion pairs. For a fixed prime the exact probability is $1/2+1/(\ell-1)^2$. [Threshold calculation](../PrimeFactors/PascalFiveChoiceAggregation.lean) · [Fixed-prime comparison](../PrimeFactors/PascalFiveFixedChoice.lean)

The full-width transfer samples independently from $(6\cdot2^{1021},6\cdot2^{1021}+2^{800}]$ and $(7\cdot2^{1021}+8,7\cdot2^{1021}+8+2^{800}]$. Each pair yields a distinct 2,048-bit product. Lean assumes the progression estimates at the four endpoints; the cited theorem supplies them under Dirichlet GRH. Other distributions of factors can give different rates. The selection objective here is to obtain a unique local residue. Different prime sizes can remove different numbers of candidate integers even when both readings are unique. [Semiprime population transfer](../PrimeFactors/PascalMenuPrimePopulation.lean) · [Published endpoint estimates](https://arxiv.org/pdf/2003.01925#page=2)
