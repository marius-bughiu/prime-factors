# Which quadratic class number reads the second bit?

Suppose the product of two distinct odd primes is 1 modulo 8. Both primes then have the same remainder modulo 8. If we already know that both are 3 modulo 4, their two possible remainders are **3 and 7**. A single integer distinguishes them. Compute the ordinary class number of the imaginary quadratic field $\mathbb Q(\sqrt{-N})$. It is **4 modulo 8** when the primes are both 3 modulo 8 and **0 modulo 8** when they are both 7 modulo 8. This gives a test for one bit of the prime residues. Computing the class number from a large supplied product remains the expensive step. [Lean theorem and hypotheses](../PrimeFactors/QuadraticClassEight.lean)

## The four cases

Write $h(D)$ for the number of ideal classes of the imaginary quadratic field with fundamental discriminant $D$. Here the two discriminants are $-4N$ and $-8N$. The parity in the first column refers to the **ordinary** class number of the real quadratic field $\mathbb Q(\sqrt N)$. [Ordinary real class-number parity](../PrimeFactors/SelectedSquareClassRank.lean) · [Imaginary class-number residues](../PrimeFactors/QuadraticClassEight.lean)

| Common prime remainder modulo 8 | Real class number | $h(-4N)\bmod8$ | $h(-8N)\bmod8$ | Is 2 a square modulo $N$? |
| ---: | --- | ---: | ---: | --- |
| 1 | even | 0 | 0 | Yes |
| 3 | odd | 4 | 0 | No |
| 5 | even | 0 | 4 | No |
| 7 | odd | 0 | 0 | Yes |

If the real class number is odd, read the $-4N$ column. If it is even, read the $-8N$ column. In either case divisibility by eight gives the answer to the square question for 2. Combined with the real parity, this identifies the common prime remainder $a$ modulo 8. The product then supplies the sum modulo 64 when $N\equiv a^2\pmod {16}$ and modulo 128 otherwise. The earlier readout proves the exact precision forced by these modular clues among odd local factor pairs. The two fixed imaginary columns together also answer the square question for 2 without the real field. Their two zeros leave 1 and 7 tied. [Adaptive class-number theorem](../PrimeFactors/QuadraticClassEight.lean) · [Factor-sum readout](../PrimeFactors/DyadicSquareDecisionReadout.lean) · [Sharpness of modular precision](../PrimeFactors/EightResidueSumPrecision.lean)

## Why eight occurs

Let $G$ be either imaginary class group, with group law written as multiplication. Exactly four classes square to the identity. They are $1,T,P,TP$, where $T$ and $P$ are the ramified prime ideals over 2 and $p$, taken up to principal ideals. The product of the two odd prime discriminants $p^*,q^*$ is $N$, since the primes agree modulo 4. The third prime discriminant is $d=-4$ or $-8$. Gauss's genus theorem gives four classes of order dividing two. One can also check independence of $T,P$ directly. The rings of integers have bases $1,\sqrt{-N}$ or $1,\sqrt{-2N}$. The norms $2,p,2p$ are nonsquares below $N$, so none can equal $x^2+Ny^2$ or $x^2+2Ny^2$. The three indicated ideals have precisely those norms. [Genus theory, Theorem 2.1](https://arxiv.org/pdf/1806.06250#page=4) · [Elementary norm obstruction](../PrimeFactors/QuadraticClassEight.lean)

Squaring on $G$ is four-to-one onto its image. Hence eight divides the class number exactly when the square subgroup has even size. By Cauchy's theorem this is equivalent to at least one of $T,P,TP$ itself being a square. Two independent genus characters detect this. Their values on the two generators are as follows. The remaining genus character is their product. [Rédei map and its entries, Theorem 3.1 and equation (16)](https://arxiv.org/pdf/1806.06250#page=5)

| Character | $T$, over 2 | $P$, over $p$ |
| --- | ---: | ---: |
| Dyadic discriminant $d$ | $+1$ | $(d/p)$ |
| Odd discriminant $p^*$ | $(2/p)$ | Unneeded |

The dyadic entry on $T$ is positive because the odd entries $(2/p)$ and $(2/q)$ agree and the three signs multiply to $+1$. If $(2/p)=+1$, then $T$ already has both signs positive. If $(d/p)=+1$, the dyadic sign is positive on all four classes, and at least one of the three nonidentity classes has positive odd sign as well. If both displayed symbols are negative, $T$ fails the odd test and $P,TP$ both fail the dyadic test. The supplementary laws give the table above. Lean checks this equivalence in both directions for any group with the stated genus data, then specializes it to the ordinary class groups of the two fields. The identification of the ramified classes and their genus characters enters as the explicit hypothesis `PrincipalGenusInput`. [Group argument and character table](../PrimeFactors/QuadraticClassEight.lean) · [Quadratic genus theory](https://arxiv.org/pdf/1806.06250#page=5)

## When the other choice loses the bit

| $N$ | Prime factors | Ordinary real class number | $h(-4N)$ | $h(-8N)$ | Prime sum |
| ---: | --- | ---: | ---: | ---: | ---: |
| 33 | $3,11$ | 1 | 4 | 8 | 14 |
| 161 | $7,23$ | 1 | 16 | 8 | 30 |
| 505 | $5,101$ | 4 | 8 | 28 | 106 |
| 697 | $17,41$ | 6 | 8 | 48 | 58 |
| 553 | $7,79$ | 1 | 8 | 48 | 86 |

The first pair shares the **entire** $h(-8N)=8$ and the same product residue, 33 modulo 128. Their prime sums differ by 16. The second pair shares the entire $h(-4N)=8$ and the same product residue, 57 modulo 64. Their prime sums differ by 48. The last two rows share both **entire** imaginary class numbers $(8,48)$ and are both 9 modulo 16. Only 697 admits a square root of $-1$. For each row Lean enumerates reduced primitive forms through $a=\lfloor\sqrt{|D|/3}\rfloor$ and checks the prime factorization. Independently, PARI/GP 2.19.1 computed the ordinary class number with `bnfinit(f,1).no` for $f=X^2-N$, $X^2+N$ and $X^2+2N$. In all fifteen fields `bnfcertify` returned 1. [Checked enumerations](../PrimeFactors/QuadraticClassEight.lean) · [PARI number-field functions](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html#bnfcertify)

## Cost of the reading

The product supplies each field discriminant directly. Evaluating either off-diagonal symbol in the table using $p$ would use a hidden factor. A product-only approach pays for reading the class number modulo eight or for independently obtaining equivalent information. A known upper bound for computing the full imaginary quadratic class group comes from Biasse and Erukulangara. Under their generalized Riemann hypothesis, the expected time is $\exp((3/\sqrt8+o(1))\sqrt{\log |D|\,\log\log |D|})$. This applies to the imaginary step. An approach starting from an unread real class-number parity must also pay for that reading. In comparison, Lenstra and Pomerance give an unconditional expected general factoring bound $\exp((1+o(1))\sqrt{\log N\,\log\log N})$. These results supply asymptotic bounds. The controls above measure small fields, and the practical cost of this bit on a balanced 2,048-bit product remains open. [Imaginary class-group algorithm](https://doi.org/10.3934/amc.2021055) · [Real-field reading and cost](reading-a-factor-sum-bit-from-a-class-group.md) · [Lenstra–Pomerance factoring theorem](https://math.dartmouth.edu/~carlp/PDF/paper85.pdf)
