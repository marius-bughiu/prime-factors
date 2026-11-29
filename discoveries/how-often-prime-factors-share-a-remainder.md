# How often two actual primes have the same remainder

A measured sum modulo an odd prime $M$ determines the sum modulo $M^2$ when the two factors have the same remainder modulo $M$. How often does that happen at the target size? For the fixed 511-bit prime $M=1813\cdot2^{500}+1$, fewer than one in $2^{497}$ products in the sample qualify. At least $2^{1510}$ distinct products qualify because the sample itself is enormous. The second fact describes existence. For someone handed one product, the first fact describes the chance of a hit under this sampling rule. [Proof of the bounds and primality of the modulus](../PrimeFactors/SumResiduePrimePairs.lean)

## Which products were counted

Choose two different primes uniformly without replacement from the integers in $[283\cdot2^{1023}/200,2^{1024})$. Store the smaller prime first. Each product has 2,048 bits and unique factorization gives every product equal weight. This interval is a subset of the possible 1,024-bit primes. Let $H$ be the number of primes in it and $T=H(H-1)/2$ the number of products. [Interval and unconditional prime supply](../PrimeFactors/ChebyshevPrimeSample.lean)

For any fixed modulus coprime to the primes, count the primes in each unit remainder class. A class of size $h$ contributes $h(h-1)/2$ unordered pairs with the same remainder. Cauchy–Schwarz bounds the sum of their squares from below. For an upper bound each positive prime gap in the class is a multiple of the modulus smaller than the interval width. These are finite counts. No assumption about independent remainders enters either bound. [Finite collision inequalities](../PrimeFactors/SumResiduePrimePairs.lean)

| Modulus fixed before choosing the product | Guaranteed count of products with equal factor remainders | Share of this sample |
| --- | ---: | ---: |
| $15$ | Greater than $2^{2018}$ | Greater than $1/9$ |
| $M=1813\cdot2^{500}+1$ | Greater than $2^{1510}$ | Between $2^{-511}$ and $2^{-497}$ |

For the prime modulus a hit forces the public product to be a square modulo $M$. It has two square roots modulo $M$. Doubling the actual common factor remainder supplies the initial sum remainder. A method that knows this fixed modulus can try either root and test its prediction. The existing gap-root method already exploits this family. Testing the product for being a square cannot establish that the two hidden remainders agree. [Two candidate roots](../PrimeFactors/SumResiduePrimePairs.lean) · [Prior gap-root analysis](gap-search-frequency.md)

## What the Dirichlet estimate adds

Let $F=M-1$ and let $C$ count distinct unordered pairs in the sample with equal remainders. Under the explicit nonprincipal prime-character estimate in Ethan Simpson Lee's Corollary 4.4, the actual fraction $C/T$ differs from $1/F$ by less than **one part in $2^{471}$ of that prediction**. This is the accuracy of a population frequency. It gives no measurement for a particular product. [Numerical transfer and diagonal removal](../PrimeFactors/PrimePairRelativeFrequency.lean) · [Lee, Corollary 4.4 and Table 5](https://arxiv.org/pdf/2301.13457v2#page=16)

To obtain that precision, sum each Dirichlet character over the $H$ primes, writing $T_\chi=\sum_p\chi(p)$. Orthogonality gives

$$
F(2C+H)=H^2+\sum_{\chi\ne1}|T_\chi|^2.
$$

The $H$ on the left counts equal-prime pairs in the ordered count. Removing them matters because the sampling rule requires distinct primes. Lee bounds logarithm-weighted prime sums. Finite summation by parts gives $|T_\chi|\le2^{520}$ for this interval. Squaring the bound, summing over the $F-1$ nonprincipal characters, and comparing with the verified lower bound on $H$ gives the stated error. [Exact spectrum](../PrimeFactors/PrimePairCollisionSpectrum.lean) · [Weighted to unweighted sums](../PrimeFactors/PrimePairTwistBound.lean)

Lee assumes the generalized Riemann hypothesis for Dirichlet L-functions. The released Lean project includes a Dirichlet zero-location statement. This repository's dependency graph does not include Lee's analytic proof. The Lean result starts from the explicit inequality with the constants for $x_0=e^{500}$ and checks the conductor, interval, constants and finite deductions. [Pinned Dirichlet statements](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab/src/Statements.lean) · [Independent checks of the release](https://math.mit.edu/~drew/grh/) · [Analytic premise in Lean](../PrimeFactors/PrimePairTwistBound.lean)


## Conditioning on the visible product remainder

The product's remainder can matter. Fix $a=N\bmod M$. A nonsquare rules out an equal-remainder pair immediately. For a nonzero square $a=r^2$, the two possible common remainders are $r$ and $-r$. If their prime counts are $x$ and $y$, exactly $\binom{x}{2}+\binom{y}{2}$ of the eligible pairs in class $a$ have equal remainders. The denominator is the number of **all** distinct pairs from this sample with product $a$ modulo $M$. [Numerator, denominator and nonsquare case](../PrimeFactors/PrimeResidueExceptionalSet.lean)

Under the same explicit Lee estimate, fewer than one in $2^{230}$ **square residue classes** is exceptional. In every other square class the true share is within a relative $2^{-117}$ of $2/(M-1)$. Each product class has a separately bounded denominator, including the exceptional ones. A second-moment estimate bounds the number of exceptional roots and projects them to their squares. This is a count of classes. It supplies no classification of an individual product by its hidden prime remainders. [Conditional frequency](../PrimeFactors/PrimeResidueConditionalFrequency.lean) · [Exceptional class count](../PrimeFactors/PrimeResidueExceptionalSet.lean)

For a bound using published unconditional estimates, Montgomery and Vaughan's Brun–Titchmarsh inequality bounds the number of primes in any one class. It gives an overall share below $11/(M-1)$ using the checked prime supply above. Applying Dusart's bounds to both population endpoints sharpens the upper bound to $4.1/(M-1)$. The Lean transfers take these named published inequalities as premises. [Sieve transfer](../PrimeFactors/PrimePairSieveFrequency.lean) · [Montgomery and Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3) · [Dusart, equation 6.6](https://arxiv.org/pdf/1002.0442#page=9)

## What the extra product digits tell us

Fix a product residue $A$ modulo $M^2$, with the same 511-bit prime $M$ and the same upper prime interval. All the equal-remainder pairs over $A$ have the form $H-Mk,H+Mk$ for a positive integer $k$. Their midpoints satisfy $H^2\equiv A\bmod M^2$. The units have at most two signed square roots and the interval is shorter than two periods. This leaves **at most four ordinary midpoints** for one residue. A width and parity bound gives at most $3\cdot2^{510}$ qualifying pairs in any residue. Partitioning the previously counted hits proves that more than $2^{998}$ different product residues modulo $M^2$ contain a genuine hit. This gives a lower bound on occupied classes without assuming they have equal populations. [Exact prime-pair forms and class counts](../PrimeFactors/PrimeGapMidpointFibers.lean)

If the whole product $N$ is supplied, a qualifying midpoint lies between $\lceil\sqrt N\rceil$ inclusive and $\lceil\sqrt N\rceil+M^2$ exclusive. After finding the signed modular roots, at most two ordinary square tests of $H^2-N$ suffice. A square gives candidate factors $H-d,H+d$ with $d=\sqrt{H^2-N}$, whose product and sample membership can be checked directly. This fixed $M$ applies to fewer than one in $2^{497}$ prime pairs in the upper sample. The test does not select a useful modulus for a general input. [Two-test equivalence](../PrimeFactors/PrimeGapMidpointFibers.lean) · [Earlier gap-root method](gap-search-frequency.md)

## A small example with every pair checked

Use the same interval proportions at eight bits and fix the modulus at seven. There are twelve primes and 66 unordered products. Eight products have equal factor remainders. Of the ten products whose public remainder is four, one has equal factor remainders. The examples $44{,}503=191\cdot233$ and $44{,}377=199\cdot223$ both leave four. Only the first has equal factor remainders. These are the closest qualifying and nonqualifying products in the same remainder class across this small sample, with ties settled by the smaller qualifying product. [Kernel-checked census and controls](../PrimeFactors/PrimePairClassroom.lean)
