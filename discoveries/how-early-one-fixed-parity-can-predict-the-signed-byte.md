# How early can one fixed parity predict the signed byte?

**One sixteenth of the product is the earliest fixed dyadic endpoint that achieves 50% accuracy for every eligible product class.** This result concerns one parity of an inclusive Jacobi sum. Choose its endpoint before seeing the public product remainder. After receiving that remainder and the bit, the predictor may choose any guess. The target is the low byte of the factor sum, with the sign chosen to make the value 2 modulo 8. [Fixed-endpoint lower bound](../PrimeFactors/FixedDyadicBytePredictionLimit.lean) · [Matching prediction at one sixteenth](../PrimeFactors/OneBitBytePrediction.lean)

For a fixed odd product remainder modulo a power of two, give every odd first-factor remainder equal weight. Its partner is determined by the product. If the product is 1 modulo 8 and at least eight product bits are public, the four possible signed bytes have equal weight. To be correct on half the pairs, a single bit must perfectly separate at least two entire byte classes. A shared bit value in all four classes rules that out. [Equal weights](../PrimeFactors/AdaptiveByteFrequency.lean) · [Exact optimal score](../PrimeFactors/OneBitBytePrediction.lean)

## A four-row certificate

The same number, 945, supplies the construction at every width. Reduce the fraction specifying the endpoint to $j/W$, with $j$ odd and $W$ a power of two. At any positive endpoint below $1/16$, the reduced denominator is at least 32. Start with these four pairs.

| Factors of 945 | Sum | Signed byte |
|---|---:|---:|
| 27 and 35 | 62 | 194 |
| 21 and 45 | 66 | 66 |
| 15 and 63 | 78 | 178 |
| 9 and 105 | 114 | 114 |

At $W=32$, each pair has an odd sum of its two factor quotients after division by 32. At $W=64$, replace the last pair with 7 and 135. Its signed byte is still 114, and all four sums of factor quotients are now even. At $W\ge128$, all eight original factor entries are below the denominator.

Choose an odd $t$ with $jt=1$ modulo $2W$ and multiply every factor entry by $t$. All four products become $945t^2$. Multiplying a factor entry by $j$ now restores its original remainder modulo $2W$, so the majority argument only needs the four small rows in the table. The parity of the product quotient is also shared. The signed sums stay distinct because an odd multiplier is invertible modulo 256 and the original sums are distinct even up to sign. [Four-row proof and population transfer](../PrimeFactors/FixedDyadicBytePredictionLimit.lean)

The scaled rows represent modular factor endings. For distinct primes with those endings, the finite parity agrees with the actual Jacobi-prefix parity. The failing product class can depend on the chosen endpoint. For that endpoint one witness integer works at every public precision at least as large as the byte and the denominator. The size of the strict loss may depend on the width. [Prime-representative identity and fixed-site theorem](../PrimeFactors/FixedDyadicBytePredictionLimit.lean)

## Choosing a site after seeing the public remainder

A separate bounded census lets each public product class select its best site. It checks all numerators through $W/16$ in increasing order and records the first to reach half. With only the product byte supplied, the following counts use all 32 eligible public classes.

| Grid width | Earliest at 1/128 | 1/64 | 3/128 | 1/32 | 1/16 |
|---:|---:|---:|---:|---:|---:|
| 32 | 0 | 0 | 0 | 24 | 8 |
| 64 | 0 | 4 | 0 | 20 | 8 |
| 128, 256, 512, 1024 | 4 | 4 | 2 | 16 | 6 |

At widths above 256 the public byte pools several finer product classes. Supplying the full remainder modulo 512 gives counts of 8, 8, 4, 32, and 12 across its 64 eligible classes. At width 1024 with the full remainder, the counts double again. The two models can give different scores at the same numerator. At width 512 and numerator 1, supplying the remainder 17 modulo 512 gives 86 correct out of 256. Supplying only byte 17 gives 136 out of 512 after pooling both possible remainders. On the width-64 grid at public byte 17 the best numbers correct at numerators 1 through 4 are 40, 48, 56, and 64 out of 128. These are counts of ordered **residue pairs**. A population restricted to an interval of actual primes requires its own weights. [Reproducible bounded census](../experiments/fixed_dyadic_byte_prediction.py)

Run all the displayed widths with `python3 -m experiments.fixed_dyadic_byte_prediction`. For the exact score at each numerator, run `python3 -m experiments.fixed_dyadic_byte_prediction 64 --public 17`. The probabilities treat the bit as supplied. A direct scan to obtain the parity at $N/16$ visits $\lfloor N/16\rfloor$ positions. [Direct scan comparison](../PrimeFactors/DirectPrefixMidpointCost.lean)
