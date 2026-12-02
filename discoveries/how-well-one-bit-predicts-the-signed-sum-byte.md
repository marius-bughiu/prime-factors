# How well can one bit predict the signed sum byte?

If four possible answers have equal weight, one yes/no message can identify the right answer on **at most half** the inputs. The bound applies even if whoever sends the bit knows the correct answer. For the signed sum of two odd factors, the parity of the Jacobi sum through **one sixteenth of their product** reaches this ceiling in every eligible product class. At one thirty-second, a specific product class permits only 37.5% accuracy. [Prediction bounds and sharpness](../PrimeFactors/OneBitBytePrediction.lean)

Fix the public product remainder $r$ modulo $2^h$, with $h≥8$ and $r≡1\pmod 8$. Give every odd first-factor remainder $a$ equal weight. Its unique partner is $b=r/a\pmod {2^h}$. The target is the byte of $a+b$ or $-(a+b)$, choosing the sign that gives 2 modulo 8. Four possible bytes each occur on exactly $E=2^{h-3}$ of the $4E$ ordered pairs. At $h=8$, each byte accounts for 32 of 128 pairs. [Equal class sizes](../PrimeFactors/AdaptiveByteFrequency.lean)

Let $t_s$ count the pairs with signed byte $s$ that return true. Guessing $s$ after true scores $t_s$ correct answers. Guessing it after false scores $E-t_s$. The best rule therefore scores exactly

$$
E+\max_s t_s-\min_s t_s.
$$

It reaches half precisely when one entire byte class returns true and another entire class returns false. If all four counts agree, the best success rate is one quarter. More generally, a message with $m$ possible values lets the receiver name at most $m$ different bytes. Its success is at most $mE$ rows, and also at most the whole population. This counting argument also covers a prefix that depends on more than the chosen residue endings, provided the population still gives the four target bytes equal weight. Independent finite randomization of the message or the guesses preserves the half bound. [Exact optimum, message bound, and randomized bound](../PrimeFactors/OneBitBytePrediction.lean)

The width-32 adaptive rule starts at $4/32=1/8$. Its four two-answer transcripts have equal weight. Predict the signed byte for the observed first bit and a second bit of zero. This gets the answer right on exactly two of the four transcripts at every eligible product remainder. With the actual second reading, the established decoder gives the correct signed byte on all four. [Single-reading equality](../PrimeFactors/OneBitBytePrediction.lean) · [Two-reading decoder](../PrimeFactors/AdaptiveByteReadings.lean)

One can reach the same 50% guessing accuracy at $N/16$, halfway to the adaptive first reading. A true parity at $N/16$ singles out transcript 01 if the product is 1 modulo 16, and transcript 11 if it is 9 modulo 16. A false parity leaves three choices. Guess transcript 00 after false. The two successful transcripts account for half the inputs, even though the message is true only one quarter of the time. This imbalanced split leaves three possible bytes on one branch, so one further yes/no question cannot always finish the job. [Sixteenth-prefix theorem](../PrimeFactors/OneBitBytePrediction.lean)

## A complete 128-pair example

Fix the public byte at 9. The columns count true messages among the 32 ordered pairs in each byte class. The last column gives the best prediction using just the indicated prefix.

| Prefix endpoint | Byte 10 | Byte 58 | Byte 138 | Byte 250 | Correct predictions |
|---|---:|---:|---:|---:|---:|
| $3N/32$ | 0 | 0 | 0 | 16 | 48 of 128 |
| $4N/32$ | 0 | 32 | 0 | 32 | 64 of 128 |
| $8N/32$ | 0 | 0 | 0 | 0 | 32 of 128 |

For the first row, predict 250 after true and 10 after false. For the second row, 58 after true and 10 after false give 64 correct answers. Lean checks the table by listing the 128 odd first endings and multiplying their modular inverses by 9. It also checks that the finite width-32 bit agrees with the actual Jacobi-prefix parity on distinct prime representatives. [Table and prime-representative identity](../PrimeFactors/OneBitBytePrediction.lean)

At public byte 17, the $N/32$ prefix returns true on 16 of the 32 rows for byte 210, and on none for bytes 18, 34 and 162. Its best possible score is 48 of 128. On the width-32 grid, $N/16$ is therefore the earliest fixed endpoint that reaches half for every eligible product class. [Checked public-byte-17 control](../PrimeFactors/OneBitBytePrediction.lean)

These probabilities describe uniform ordered residue pairs with a fixed public remainder. A prime population with different weights can have different success rates. For example, among distinct increasing prime pairs below 64, only $29\times53$ has product byte 1, so a fixed guess already succeeds on that population. The one-bit comparison treats each message as supplied. A direct scan to acquire the earlier sharp reading visits $\lfloor N/16\rfloor$ positions. [Prime-pair control](../PrimeFactors/AdaptiveByteFrequency.lean) · [Costs of direct prefix scans](../PrimeFactors/DirectPrefixMidpointCost.lean)
