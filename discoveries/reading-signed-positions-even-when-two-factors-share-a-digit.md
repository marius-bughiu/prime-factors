# Reading signed positions even when two factors share a digit

On one constructed 2,048-bit product, the search found both 1,024-bit primes with **one integer square root and zero trial divisions**. On a second product, it needed **31 divisions and 19 square roots**. Both pairs have overlapping signed-digit positions. Lean proves an upper bound of **982,128 candidate integers** for *every* product of equal-width 1,024-bit factors with at most four nonzero nonadjacent signed binary digits each. The proof uses the product alone. A typical 1,024-bit prime has far more signed digits. [Coverage and candidate count](../PrimeFactors/SignedFourDigitWindow.lean) · [Runnable search and finite controls](../experiments/overlapping_signed_positions.py)

## Reading the next unknown position

Start with two odd partial factors $A,B$. Suppose the smallest remaining signed digit is at position $i$ and occurs in just the first factor. Then $p=A+2^iu$ with $u$ odd and $q=B+2^{i+1}v$. Expanding $N=pq$ shows that $(N-AB)/2^i$ is odd. The largest power of two dividing $|N-AB|$ is exactly $2^i$. Try the two signs on either factor. When the remaining positions are disjoint across the two factors, repeat this argument until all unknown digits are assigned. Lean proves that four branches per position suffice regardless of the positions' absolute sizes. The full level after $m$ moves contains $4^m$ entries before pruning. [Disjoint-position theorem](../PrimeFactors/DisjointSignedDigitSearch.lean)

For equal-width four-digit factors, two of each factor's digits are its leading power and signed units digit. The product determines the width, and at most six unordered pairs of centers survive its residue modulo four. If the two unknown minima coincide, guess that one shared exponent and the two signs. Each factor now has at most one unresolved digit. The previous sum-or-difference square-root formula finishes that branch, including the case where a factor is already complete. This gives linear dependence on the factor width for four digits, with arbitrary overlap. The implementation tries branches with known positions first and eliminates guesses incompatible with the width. [Four-digit proof](../PrimeFactors/SignedFourDigitWindow.lean) · [Terminal square-root identities](../PrimeFactors/SignedTrinomialRecovery.lean)

## Constructed 2,048-bit controls

| Factor structure | Search | Trial divisions | Integer square roots | Other measured work |
| --- | --- | ---: | ---: | --- |
| Four digits, disjoint interiors | Disjoint reader | 26 | 0 | 141 states, 46 residual products |
| Six digits, disjoint interiors | Disjoint reader | 1,631 | 0 | 9,605 states, 3,202 residual products |
| Four digits, shared position 777 | Four-digit reader | 0 | 1 | 4 states, 3 residual products |
| Four digits, shared position 526 and different leading exponents | Four-digit reader | 31 | 19 | 147 states, 91 residual products |

The first overlapping pair has prime factors $2^{1024}-2^{777}+2^{543}+1$ and $2^{1024}-2^{777}+2^{663}+1$. The second has $2^{1024}-2^{949}-2^{526}+1$ and $2^{1023}+2^{1019}-2^{526}+1$. The two overlapping products are coprime. For these measurements the searches receive just the product and, for the disjoint reader, the digit limit. The benchmark checks the expected answers after discovery and generates kernel-checked prime factorizations. [Disjoint fixtures and operation counts](../benchmarks/disjoint-signed-positions.json) · [Overlapping fixtures and operation counts](../benchmarks/overlapping-signed-positions.json)

Across all 1,873 small prime pairs whose two interior digits per factor were disjoint in the width-5-through-13 census, the disjoint reader found every pair. In the same census it missed all 1,643 pairs with overlap. The four-digit reader found all 9,324 eligible prime pairs of widths 2 through 14, including 3,347 with overlap. The largest observed counts were 94 trial divisions, 47 square roots and 34 interior position guesses. On $10{,}999{,}297=3041\cdot3617$, 34 interior guesses were actually reached. These counts describe the measured searches on the stated inputs. The general upper bound counts candidate integers. [Disjoint census](../experiments/disjoint_signed_positions.py) · [Full four-digit census](../experiments/overlapping_signed_positions.py)
