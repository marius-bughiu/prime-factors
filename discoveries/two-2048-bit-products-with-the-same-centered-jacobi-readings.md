# Two 2,048-bit products with the same centered Jacobi readings

Two explicitly chosen 2,048-bit products end in the same byte, 89. They give the same width-64 Jacobi-prefix parity at every numerator and the same exact Jacobi symbols at all 576 positions in the table below. Yet the ordinary sum of the two prime factors ends in 138 for the first product and 118 for the second. **Even the signs of individual nearby terms can agree while the sign needed to recover the ordinary sum differs.** Lean verified all four 1,024-bit prime certificates. This fixed-size example uses no prime-count estimate. [Prime certificates](../PrimeFactors/CenteredGridPrimeExamples.lean) · [Observation and sign proofs](../PrimeFactors/CenteredGridSignWitness.lean)

| What the observer receives | Where the two products agree |
| --- | --- |
| Public product byte | Both are 89 modulo 256 |
| Parity of the inclusive sum through $\lfloor jN/64\rfloor$ | Every numerator $j$, including 32 odd-valued readings in the first 64 |
| Parities after shifting each of the 63 interior grid points | Every integer displacement from $-2^{1017}$ through $2^{1017}$ |
| Exact Jacobi symbol at $\lfloor jN/64\rfloor+t$, for $0\le j<64$ and $-4\le t\le4$ | All 576 signed values agree. A direct replay gives 479 positive, 96 negative and one zero. The row at $j=0$ includes integer arguments below zero. |

Both products have one prime between $10X$ and $13X$ and the other between $13X$ and $16X$, for $X=2^{1020}$. Build each prime as $kC3^{329}+1$, where $C$ is the product of the primes from 7 through 319. We selected four multipliers $k$ so that the two pairs have opposite factor endings modulo 256 and the same product modulo every odd prime up to 319. The shared order $3^{329}$ is large enough to certify primality from modular powers. The construction begins with the factors. Each product-only benchmark receives the product and one ordinary midpoint test, which leaves it unresolved. [Construction and multiplier values](../PrimeFactors/CenteredGridPrimeExamples.lean) · [Direct signed-symbol replay](../tests/test_centered_grid_sign_witness.py)

Why do the nearby signs match? At $x=\lfloor jN/64\rfloor+t$, the integer $64x-jN$ has magnitude at most $64|t|+63$. For these inputs quadratic reciprocity reduces the Jacobi symbol to one at the odd part of this much smaller number. For $|t|\le4$, the largest required odd prime is 319 or smaller. Computing a local difference can therefore be cheap even when the absolute prefix value at its center is still unknown. [Exact information in signed increments](what-signed-increments-near-the-grid-can-detect.md)

The ambiguity extends to any finite radius. Given an eligible prime pair coprime to a modulus covering that radius, there are arbitrarily large prime pairs with the opposite ordinary sum sign, the same product remainder, the same supported rational parity readings and the same signed local increments. One can also choose two products with equal-width factors within each pair above any prescribed lower bound. The concrete products above put both examples at 2,048 bits. [General prime-family proof](../PrimeFactors/CenteredGridSignAmbiguity.lean)
