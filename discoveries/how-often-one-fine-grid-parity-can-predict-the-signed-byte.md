# How often can one fine-grid parity predict the signed byte?

**At any reduced power-of-two denominator of 512 or more, one prefix parity predicts the signed sum byte correctly on at most 13/32 of the ordered residue pairs (40.625%).** The bound holds separately for every eligible public product remainder and every odd numerator. The predictor can use that remainder to choose its site and its two guesses. If both guesses avoid one exceptional byte specified by the public remainder, the ceiling drops to 5/16 (31.25%). [Uniform bounds](../PrimeFactors/FineDyadicBytePredictionRate.lean)

Fix the product modulo $2^h$, where the modulus includes the grid width and the public remainder is 1 modulo 8. Give each odd first-factor ending equal weight and pair it with the unique second ending giving that product. The signed byte is the sum of the factor endings modulo 256, choosing the sign that makes the sum 2 modulo 8. Its four possible values occur equally often. A guess made from the public remainder alone can therefore get one quarter correct. [Equal weights and sampling rule](../PrimeFactors/AdaptiveByteFrequency.lean)

## Counting 32 shifts

Write the grid width as $W=16L$. Since $32$ divides $L$, one can move a first ending $p$ through $p+tL$ for $0\le t<32$. In the corresponding second ending, the shift is $-ctL$ modulo $2W$, where $c=q/p$ modulo 32. The possible slopes are 1, 9, 17 and 25. Slope 1 belongs to at most one signed byte. For each of the other three bytes, the shifts preserve the byte and the product remainder relevant to the reading. The shifted pair also has a representative in the specified full product class. [Shift construction and exceptional byte](../PrimeFactors/LargeDyadicBytePredictionLimit.lean)

At an odd numerator, multiplying the 32 positions by that numerator permutes them. After this reordering, the two factor terms in the parity test ask which half of a 32-point circle contains the position and which half contains its shifted partner. For slopes 9, 17 and 25, either Boolean occurs at most 20 times among the 32 shifts. This local count can reach 20. [Kernel-checked local count and example](../PrimeFactors/FineDyadicBytePredictionRate.lean)

Now count pairs of a starting row and a shift in two orders. Start with one ordinary byte class of size $E$. Each row contributes at most 20 shifts with the requested Boolean, giving at most $20E$ matches. For each fixed shift, adding $tL$ permutes the first endings in the class. If $C$ rows give the requested Boolean, the same count is exactly $32C$. Hence $32C\le20E$. This argument counts the 32 shifts with multiplicity and also works when different shifts give the same ending at the chosen modulus. [Double-counting proof](../PrimeFactors/FineDyadicBytePredictionRate.lean)

An ordinary byte guessed after true or false contributes at most $20E/32$ correct predictions. The exceptional byte can contribute at most $E$. Using two different guesses gives at most $E+20E/32$ correct out of $4E$, which is $13/32$. If both guesses are ordinary, their combined contribution is at most $40E/32$, giving $5/16$. Repeating the same guessed byte succeeds on at most one quarter of the rows. [Prediction bounds](../PrimeFactors/FineDyadicBytePredictionRate.lean)

## The exact width-512 comparison

For public remainder 17 and numerator 1, each signed byte occurs on 64 of the 256 ordered rows. The parity is true on 28 rows for byte 18, on 36 for byte 34, on 28 for byte 162, and on 14 for byte 210. Guessing 34 after true and 210 after false gives $36+(64-14)=86$ correct. Lean checks the modular partners and all four counts. [Checked example](../PrimeFactors/FineDyadicBytePredictionRate.lean)

The complete width-512 enumeration covers 64 eligible product remainders and 256 odd proper numerators. The best prediction, separately optimized in each of the 16,384 cases, ranges from **66 to 86 correct out of 256**. The width-specific maximum is therefore $43/128$, about 33.59%. The following Python code reproduces the extrema. [Reason for the one-bit scoring formula](../PrimeFactors/OneBitBytePrediction.lean)

```python
from collections import Counter

scores = []
for r in range(1, 512, 8):
    rows = []
    for p in range(1, 512, 2):
        q = r * pow(p, -1, 512) % 512
        total = p + q
        byte = (total if total % 8 == 2 else -total) % 256
        rows.append((p, q, p*q, byte))
    for j in range(1, 512, 2):
        true = Counter()
        for p, q, product, byte in rows:
            true[byte] += (j*product//512 + j*p//512 + j*q//512) % 2
        scores.append(64 + max(true.values()) - min(true.values()))

assert (len(scores), min(scores), max(scores)) == (16384, 66, 86)
```

These rates describe a supplied parity and uniform ordered modular endings. Measuring the acquisition cost or the frequency among primes in a specified interval requires a separate calculation. [Connection to actual prime-prefix readings](../PrimeFactors/FixedDyadicBytePredictionLimit.lean)
