# When a quadratic class number needs a unit sign

The products **697** and **985** both leave remainder 9 modulo 16. For both, the ordinary class number of $\mathbb Q(\sqrt N)$ is 6 and the ordinary class number of $\mathbb Q(\sqrt{2N})$ is 4. Even the two class groups have matching structures across the two products. Yet $2$ is a square modulo 697 and fails to be a square modulo 985. The missing observation is the sign of the norm of a fundamental unit in the **second** field. That sign doubles its class number in the first example and leaves it at four in the second. [Lean result and arithmetic hypotheses](../PrimeFactors/RealQuadraticClassFour.lean) · [Narrow and ordinary class groups, equation (4)](https://arxiv.org/pdf/1806.06250#page=3)

## A bit from one narrow class number

Let $N=pq$ be a product of distinct odd primes with $N\equiv1\pmod8$. Write $h$ and $h^+$ for the ordinary and narrow class numbers of $K=\mathbb Q(\sqrt{2N})$, of discriminant $8N$. Its ring of integers is $\mathbb Z[\sqrt{2N}]$. The narrow class group identifies two ideals when their quotient has a totally positive generator. Here $h^+=h$ if $x^2-2Ny^2=-1$ has an integer solution and $h^+=2h$ otherwise. Thus an ordinary class-number reading and the norm sign of a fundamental unit suffice to recover the narrow reading. [Ordinary-to-narrow index](https://arxiv.org/pdf/1806.06250#page=3)

**Eight divides $h^+$ exactly when 2 is a square modulo $N$.** This holds for every common prime remainder modulo 8. Combined with the ordinary real class-number parity for $\mathbb Q(\sqrt N)$, it identifies that remainder and gives six or seven low bits of the prime sum. Both fields are real quadratic. There is also an exact link to the imaginary readings. The narrow $h^+(8N)$ and the sum $h(-4N)+h(-8N)$ always agree modulo eight. Their common residue is 4 on endings 3 and 5 and 0 on endings 1 and 7. [Two-field readout](../PrimeFactors/RealQuadraticClassFour.lean) · [Prime-sum precision](../PrimeFactors/DyadicSquareDecisionReadout.lean)

| Common prime remainder modulo 8 | Narrow class number $h^+$ | Negative Pell solution | Ordinary class number $h$ |
| ---: | --- | --- | --- |
| 1 | A multiple of 8, and of 16 if $(p/q)=+1$ | Either | A multiple of 4, and of 8 if $(p/q)=+1$ |
| 3 | Four times an odd number | No | Twice an odd number |
| 5 | Four times an odd number | Yes | Four times an odd number |
| 7 | A multiple of 8 | No | A multiple of 4 |

The unit sign also isolates one ending within this single field. Both primes are 5 modulo 8 exactly when the fundamental unit has negative norm and the ordinary class number is 4 modulo 8. The 3 and 5 rows give exact 2-adic valuations. The 1 and 7 rows give divisibility bounds. Even after fixing the mutual symbol and the unit norm sign, their ordinary valuations can vary. At residue 1, the primes $(17,41)$ and $(17,97)$ both have mutual symbol $-1$ and unit norm $+1$. The resulting ordinary class numbers are 4 and 8. At residue 7, the pairs $(7,23)$ and $(7,71)$ have the same symbol and sign and again give 4 and 8. [Rank classification and bounds](../PrimeFactors/RealQuadraticClassFour.lean)

## Where the distinctions come from

The discriminant factors into three prime discriminants $8,p^*,q^*$. Gauss's theorem gives the narrow 2-rank two. The Rédei matrix gives its 4-rank, the number of cyclic factors in the 2-part whose orders are multiples of four. Its dyadic off-diagonal signs all equal $(2/p)$ because the primes agree modulo eight. A negative sign gives two independent columns, 4-rank zero and exactly two factors of two in the narrow class number. A positive sign gives a zero dyadic row and column, leaving 4-rank at least one. At residue 7, quadratic reciprocity forces exactly one of the two mutual signs to be negative, giving 4-rank one. At residue 1 the 4-rank is two for mutual symbol $+1$ and one for $-1$. Lean evaluates the finite matrix and applies quadratic reciprocity. [Gauss and Rédei formulas, Theorems 2.1 and 3.1](https://arxiv.org/pdf/1806.06250#page=4) · [Finite matrix proof](../PrimeFactors/RealQuadraticClassFour.lean)

At residues 3 and 7 an integer negative Pell solution would give a square root of $-1$ modulo $p$, which is impossible. At residue 5 all three prime discriminants are positive. The class at infinity then belongs both to the narrow square subgroup and to the subgroup of elements killed by two. Their intersection is trivial when the 4-rank is zero. The infinity class must vanish, so a negative-norm unit exists. This last implication uses the published local norm and principal-genus result. Lean states it, the narrow-order identification and the narrow 4-rank formula as explicit external arithmetic inputs. [Infinity class and square subgroup, equation (19)](https://arxiv.org/pdf/1806.06250#page=6) · [Lean inputs](../PrimeFactors/RealQuadraticClassFour.lean)

## Certified controls and cost

The entries below came from PARI/GP 2.19.1. For each $d=N,2N$, use $b=\mathtt{bnfinit}(X^2-d,1)$ and certify with $\mathtt{bnfcertify}(b)$. The ordinary class number is $b.\mathtt{no}$, its invariant factors are $b.\mathtt{cyc}$, and the algebraic norm of $b.\mathtt{fu}[1]$ gives the sign. Each displayed class-group and fundamental-unit calculation returned certificate status 1. [PARI number-field routines](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html#bnfcertify)

| $N$ | Prime factors | $(p/q)$ | Ordinary $h(\sqrt{2N})$ | Unit norm | Narrow $h^+(\sqrt{2N})$ |
| ---: | --- | ---: | ---: | ---: | ---: |
| 33 | $3,11$ | $+1$ | 2 | $+1$ | 4 |
| 65 | $5,13$ | $-1$ | 4 | $-1$ | 4 |
| 161 | $7,23$ | $-1$ | 4 | $+1$ | 8 |
| 497 | $7,71$ | $-1$ | 8 | $+1$ | 16 |
| 553 | $7,79$ | $-1$ | 4 | $+1$ | 8 |
| 697 | $17,41$ | $-1$ | 4 | $+1$ | 8 |
| 985 | $5,197$ | $-1$ | 4 | $-1$ | 4 |
| 1241 | $17,73$ | $-1$ | 8 | $-1$ | 8 |
| 1513 | $17,89$ | $+1$ | 16 | $-1$ | 16 |
| 1649 | $17,97$ | $-1$ | 8 | $+1$ | 16 |
| 2329 | $17,137$ | $+1$ | 8 | $+1$ | 16 |

Two further controls delimit the available information. For 697 and 985 the two ordinary real groups are $C_6$ and $C_2\times C_2$ in each case. Only the unit sign in the second field differs. For 553 and 697 both full imaginary quadratic class numbers $h(-4N),h(-8N)$ agree at $(8,48)$, both real class numbers for $\sqrt{2N}$ equal four, and the two fundamental units in that field both have norm $+1$. These products have different answers for $-1$. Even these three scalar values and the sign leave the first square question open on that pair. [Imaginary class-number controls](which-quadratic-class-number-reads-the-second-bit.md)

For a supplied product, the polynomials and discriminants of the real fields are known. Reading the needed residues entails computing class or unit information independently of the factorization. Forming the Rédei matrix from $p,q$ would already use the hidden primes. Fixed-degree class-group algorithms have expected subexponential bounds under hypotheses on Hecke $L$-functions. Full factoring has an unconditional expected bound of the same subexponential type. The explicit quadratic readout supplies a second way to acquire the bit. Its cost relative to the imaginary method at 2,048 bits remains unmeasured. [Class-group algorithm and hypotheses](https://arxiv.org/html/2512.01588v2#S1) · [Unconditional factoring bound](https://math.dartmouth.edu/~carlp/PDF/paper85.pdf)
