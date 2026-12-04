# How 65,536 moduli can miss a binomial ending

For each of two previously certified 2,048-bit products, let $E=\binom{N-1}{2\lfloor\sqrt N\rfloor}$. **Every modulus from 1 through 65,536 gives the same answer on the two unreduced entries: zero.** Yet the low 256 bits of $E\bmod N$ are all zeros for the first product and all ones for the second. The products also share their top 245 bits and bottom 260 bits. These are two deliberately constructed inputs. A predictor given their full products can distinguish them. [Original products and reduced endings](which-binomial-endings-survive-a-fixed-product-prefix.md) · [Divisibility proof](../PrimeFactors/PascalNativeDivisibility.lean)

| Measurement | First entry | Second entry |
| --- | ---: | ---: |
| Remainder modulo $\operatorname{lcm}(1,\ldots,65536)$ | 0 | 0 |
| Remainder modulo $632!$ | 0 | 0 |
| Exponent of 2 in the entry | 642 | 632 |
| Exponent of 3 in the entry | 357 | 312 |
| Low 256 bits after reduction by the respective product | 0 | $2^{256}-1$ |

The consecutive menu tests a single 94,449-bit least common multiple. Including $632!$ gives a shared divisor of 98,133 bits. The factorial cutoff is exact: $633!$ needs 313 factors of 3, while the second entry has only 312. The native readings modulo $3^{313}$ or $2^{633}$ therefore **do** distinguish these entries. Counting the 98,133 bits as independent measurements would overstate what the menu observes. [Reproducible calculations](../experiments/pascal_native_divisibility.py)

## How to verify it without forming the binomials

Write $n=N-1$, $k=2\lfloor\sqrt N\rfloor$. For a prime $p$, Kummer’s theorem counts one factor of $p$ whenever adding $k$ to $n-k$ produces a carry at a power $p^i$. Equivalently, $k\bmod p^i>n\bmod p^i$. To certify the consecutive menu, stop as soon as the carry count reaches the largest $e$ with $p^e\le65536$. This took 13,219 boundary tests for the first entry and 13,272 for the second across the 6,542 prime bases. The deepest witness used 20 boundaries. For $632!$ the required count is $\sum_{i\ge1}\lfloor632/p^i\rfloor$. [Mathlib’s Kummer and Legendre theorems](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/Padics/PadicVal/Basic.lean#L574-L609)

The Lean certificate checks the LCM digit condition at *every* base in a balanced computation tree. This saves embedding a prime table and costs 132,185 and 131,866 boundary tests per product respectively. Only the prime bases enter the divisibility proof. The factorial and exact valuation checks are additional. The experiment also compares its digit counter with direct binomial evaluations for all rows 1 through 49. To regenerate the coefficient certificate, run `lake build PrimeFactors.PascalNativeDivisibility` followed by `python3 -m experiments.pascal_native_divisibility --check`. The generator reconstructs the original products from their deterministic definition. Their four primality proofs remain in the original certificate. [Coefficient certificate generator](../experiments/pascal_native_divisibility.py) · [Prime certificate generator](../experiments/pascal_opposite_endings.py)

## What would distinguish the reduced endings?

Let $Q=\lfloor E/N\rfloor$ and $C=E\bmod N$. At any modulus $m$ the identity $C\equiv E-NQ\pmod m$ quantifies which additional observation suffices. Here $N\equiv 1\pmod{2^{256}}$ and $E\equiv0\pmod{2^{256}}$. The low 256 bits of the **actual division quotient** are consequently zero and one, respectively. Just the quotient’s parity distinguishes these two selected endings. For a general input, supplying $Q\bmod 2^b$ and $E\bmod 2^b$ determines the entire low $b$-bit word of $C$. An isolated higher block calls for the carry or borrow into its low boundary. The project already proves that 1,022 low bits of $C$ suffice for the larger prime at balanced full width; an economical source for those quotient and entry bits remains open. [Quotient identity](../PrimeFactors/PascalNativeDivisibility.lean) · [Canonical remainder decoder](what-either-half-of-one-pascal-remainder-reveals.md)

For a small check, at $N=143=11\cdot13$, $k=22$, the entry and quotient have low bytes 88 and 79. Then $88-143\cdot79\equiv55\pmod{256}$, which equals the canonical remainder. At $20{,}291=103\cdot197$, the unreduced entry is divisible by every integer through 16. The true remainder is 19,007, ending in 111 in binary; the quotient ends in 011. There is also a full-remainder version for the two large controls. The 2,050-bit modulus $301!$ divides $632!$ and exceeds each $N$. A supplied $Q\bmod 301!$ gives $C$ exactly as the least nonnegative residue of $-NQ\bmod 301!$. Checking the divisibility certificates supplies no such quotient residue. [Complete readout theorem](../PrimeFactors/PascalNativeDivisibility.lean)
