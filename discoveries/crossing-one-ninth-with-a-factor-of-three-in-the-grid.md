# A denominator divisible by three lets the fifth sum bit be read before one ninth

For distinct primes with $N=pq\equiv1\pmod8$, choose the sign of $p+q$ that makes it 2 modulo 8. **Seven prefix parities and the public remainder $N\bmod384$ determine this signed sum modulo 32. The largest endpoint is $35N/384$, about 9.115% of $N$.** A second menu uses four parities and reaches $3N/32$, or 9.375% of $N$. The one-ninth obstruction for denominator powers of two uses prime endings in the class of 3. Adding a factor of three to the denominator excludes those endings whenever $N$ is a unit modulo three. If $3\mid N$, one prime is 3, and $N\bmod96$ already gives the other prime modulo 32. [Two Lean decoders and the divisible-by-three case](../PrimeFactors/ThreeDyadicPrefixMenus.lean) · [The earlier one-ninth obstruction](how-close-to-one-ninth-the-fifth-sum-bit-can-be-read.md)

Each reading is the parity of the inclusive sum of Jacobi symbols $(k/N)$ through $\lfloor jN/W\rfloor$. In each row the decoder also receives the public remainder $N\bmod W$. The table counts all unordered pairs of odd factor endings coprime to $W$ whose product is 1 modulo 8. Equal endings can represent two distinct primes.

| Width $W$ | Sufficient numerators $j$ | Earliest sufficient last endpoint | Eligible ending pairs |
|---:|---|---:|---:|
| 96 | 2, 3, 6, 9 | $9/96=3/32$ | 144 |
| 192 | 4, 6, 12, 18 | $18/192=3/32$ | 544 |
| 384 | 4, 8, 15, 17, 20, 24, 35 | $35/384$ | 2,112 |

The bounded census enumerates the attainable bit patterns separately for each public remainder. It checks that every pattern selected by a listed menu has one signed sum and that taking every numerator below the reported cutoff still leaves two answers. Four is also the minimum number of readings at the reported cutoffs for widths 96 and 192. Lean independently checks the width-96 and width-384 classification tables and connects their entries to actual Jacobi sums. Width 192 can use the same four fractions as width 96. [Census](../experiments/three_dyadic_prefix_menus.py) · [Counts and direct controls](../benchmarks/three-dyadic-prefix-menus.json) · [Lean classification](../PrimeFactors/ThreeDyadicPrefixMenus.lean)

At width 384, $79\cdot383=30257$ and $11\cdot307=3377$ both leave remainder 305. Their oriented sums are 18 and 2 modulo 32. Direct summation gives even readings for both products at **every** numerator from 1 through 34. At numerator 35 the two signed character sums are 30 and 13. The examples were chosen to realize this collision. [Independently summed prime controls](../benchmarks/three-dyadic-prefix-menus.json)

## Why a smaller obstruction survives

On any such grid of width $W=3\cdot2^k$ with $k\geq5$, a finite measurement scheme can still fail below $1/11$. Choose a common period $T$ divisible by $2W$ and choose $u$ with $5u\equiv-1\pmod T$. Compare the two pairs of endings $(1,11u)$ and $(11,u)$. They have identical product. As $u\equiv19\pmod{32}$, their oriented sums are 18 and 2 modulo 32. Dirichlet's theorem supplies distinct primes in all four required classes above any prescribed size. The proof works with any period divisible by 32 and coprime to 5 and 11, including one shared by multiple denominators. [Prime realization and floor-parity proof](../PrimeFactors/EleventhPrefixObstruction.lean)

For numerator $j>0$ and denominator $d$ with $2d\mid T$, let $r$ be the remainder of $ju$ modulo $d$. The positive integer $5r+j$ is divisible by $d$. If $11j<d$, then $5r+j\geq d>11j$, hence $r>2j$. The identity $11ju+2j=ju+2j(5u+1)$ now shows that the floors of $11ju/d$ and $ju/d$ differ by an even integer. Also $\lfloor11j/d\rfloor=0$. These facts make both character-sum parities zero throughout that initial interval. The width-384 menu reaches just $1/4224$ beyond $1/11$. The demonstrated upper cutoffs are for the fixed widths in the table. [General lower bound](../PrimeFactors/EleventhPrefixObstruction.lean) · [Fixed-width upper bounds](../PrimeFactors/ThreeDyadicPrefixMenus.lean)

A shared direct scan at the width-384 cutoff visits $\lfloor35N/384\rfloor$ positions. This is about 18% fewer positions than a scan to $N/9$, but still exceeds $2^{2043}$ positions for a 2,048-bit product. The computation supplies five low bits of a signed factor sum. [Exact inputs and measured cutoffs](../benchmarks/three-dyadic-prefix-menus.json)
