# Six divisions on two 2,048-bit signed-trinomial products

Each of two constructed 2,048-bit products split after **six trial divisions and two integer square roots**, using only the supplied product. All four 1,024-bit factors have checked primality certificates. The special condition is that each prime can be written with at most three nonzero signed binary digits. For example, $2^{1024}-2^{562}+1$ has three signed terms and 463 ordinary set bits. The two examples share no prime factor. [Product-only search and certificate generator](../experiments/signed_trinomial_factors.py) · [Input and expected-factor fixtures](../benchmarks/signed-trinomial-products.json)

## The formula

Consider positive odd factors of equal bit width $h\ge3$ with at most three nonadjacent signed binary digits. The leading sign is positive, the units digit is $+1$ or $-1$, and the other nonzero digit, when present, lies at least two positions from its neighbors. The product determines $h=\lfloor\log_2(N)/2\rfloor+1$. Factors with two terms are either $2^{h-1}+1$ or $2^h-1$. A three-term factor has one of four possible centers $A$ and one signed displacement.
$$
p=A+s2^i,\qquad
(A,s)\in\{(2^{h-1}\!\pm1,+1),(2^h\!\pm1,-1)\}.
$$
The units signs multiply to $N\bmod4$. This leaves at most six unordered pairs of centers if $N\equiv1\pmod4$ and four if $N\equiv3\pmod4$. [Width and four centers](../PrimeFactors/SignedTrinomialCenters.lean)

For a pair of centers, write $p=A+s2^i$ and $q=B+t2^j$. When $i<j$, dividing $N-AB$ by $2^i$ leaves an odd integer. Thus the largest power of two dividing $|N-AB|$ is exactly $2^i$. Try the smaller displacement on each center. When $i=j$ and the signs agree, $p-q=A-B$ and the positive square root of $(A-B)^2+4N$ gives $p+q$. When the signs differ, $p+q=A+B$ and the square root of $(A+B)^2-4N$ gives $|p-q|$. An exact multiplication verifies the reconstructed pair. [Valuation and both square-root identities](../PrimeFactors/SignedTrinomialRecovery.lean)

Lean proves that the product-only set has at most **20 candidate integers** and contains a proper divisor whenever both factors satisfy the promise. For $N\equiv3\pmod4$ the bound is 14. The implementation uses at most 14 trial divisions and six square-root checks by testing the two terminal centers first and reconstructing the equal-scale pair directly. Big-integer operations grow in cost with input size. [Product-only coverage and cardinality](../PrimeFactors/SignedTrinomialMenu.lean)

## What the controls show

| Input | Hidden structure | Result |
| --- | --- | --- |
| First 2,048-bit product | Both primes have form $2^{1024}-2^i+1$, with $i=562,880$ | Six divisions, two square roots |
| Second 2,048-bit product | Same form, $i=718,856$ | Six divisions, two square roots |
| 235,929,599 | Equal middle exponent, fixed difference | Two divisions, one square root, $15{,}359\cdot15{,}361$ |
| 136,224,769 | Equal middle exponent, fixed sum | Two divisions, two square roots, $8{,}447\cdot16{,}127$ |

On the large controls the ordinary gaps below $2^{1024}$ have 562 through 880 set bits. The earlier theorem for gaps of weight at most four does not cover them. Across all 380 eligible small prime pairs of widths four through fourteen, including squares, all 380 split. The search used the equal-scale formula 104 times, the unequal-scale formula 241 times and a two-term center 35 times. [Reproducible small census](../experiments/signed_trinomial_factors.py) · [Earlier sparse-gap guarantee](how-two-product-residues-restrict-sparse-gaps.md)

The prime-pair population matters. At width 1,024 the promise admits at most 4,086 candidate integers per factor. Among uniformly chosen distinct, sorted 1,024-bit prime pairs conditioned on a 2,048-bit product, **fewer than one pair in $2^{1998}$** satisfies it. A general balanced 2,048-bit input still has no easy factoring method in this project. [Exact population scope and inequality](../PrimeFactors/SignedTrinomialMenu.lean)
