# Six prefix parities identify the signed sum on 30 of 32 product remainders

Suppose $N=pq$ for two distinct primes and $N\equiv1\pmod8$. The target is $p+q$ up to sign modulo 256, with the sign chosen to give 2 modulo 8. A fixed set of six Jacobi-prefix parities and the public remainder $N\bmod256$ determine that target for **every** eligible product remainder except 49 and 177. On each exceptional remainder, eight of the ten attainable six-bit words still give a unique answer. The other two words together account for half of the 128 ordered factor-residue pairs on that remainder. [Lean classifier and prime witnesses](../PrimeFactors/JointDyadicSumClasses.lean)

## Which six bits are needed?

Each reading is the parity of the ordinary sum of Jacobi symbols $(k/N)$ from $k=1$ to the indicated endpoint, rounded down. Pack the bits from least to most significant in this order.

| Bit weight | 1 | 2 | 4 | 8 | 16 | 32 |
|---|---:|---:|---:|---:|---:|---:|
| Endpoint | $N/8$ | $N/32$ | $N/64$ | $N/128$ | $3N/32$ | $3N/64$ |

At a proper fraction $t/d$, the parity is the sum modulo two of $\lfloor tN/d\rfloor$, $\lfloor tp/d\rfloor$, and $\lfloor tq/d\rfloor$. Removing the known first term gives the corresponding digit of the bitwise XOR of $tp$ and $tq$. The decoder uses the directly measured parities, including that public term. Lean equates the actual character sums with the six-bit word used by the finite table. [Bridge to the signed sums](../PrimeFactors/JointDyadicSumClasses.lean) · [Proper-prefix identity](../PrimeFactors/TripledDyadicPrefix.lean)

## Exactly what remains ambiguous?

For each row of the following table, the two displayed products have the same public remainder and the same six prefix bits. Their oriented sums are 66 and 194, respectively. These are all four exceptions and both answers really occur for each.

| $N\bmod256$ | Raw six-bit word | Product giving 66 | Product giving 194 |
|---:|---:|---|---|
| 49 | 17 | $305=5\cdot61$ | $817=19\cdot43$ |
| 49 | 25 | $1329=3\cdot443$ | $2353=13\cdot181$ |
| 177 | 17 | $1969=11\cdot179$ | $3505=5\cdot701$ |
| 177 | 25 | $689=13\cdot53$ | $177=3\cdot59$ |

The kernel-checked table covers 128 possible odd first residues modulo 256 and the 32 second residues sharing each first residue's last three bits. The independent enumeration finds 398 attained combinations of product remainder and measured word. Of the 4,096 ordered residue pairs, 3,968 give a unique signed sum. These counts weight modular pairs equally. The two exceptional product remainders also have an obstruction covering arbitrarily many ordinary and tripled dyadic prefixes. [Kernel proof](../PrimeFactors/JointDyadicSumClasses.lean) · [Independent census](../benchmarks/joint-dyadic-sum-menus.json) · [All-depth obstruction](../PrimeFactors/TripledDyadicPrefixCeiling.lean)

A direct scan can record all six parities in one pass up to $\lfloor N/8\rfloor$, the largest endpoint in the menu. That requires at least $2^{2044}$ positions for a 2,048-bit product. Once the six bits have been supplied, the decoder only selects a row and a five-bit entry in a fixed table. [Direct scan bound](../PrimeFactors/JacobiEighthParity.lean) · [Finite decoder](../PrimeFactors/JointDyadicSumClasses.lean)
