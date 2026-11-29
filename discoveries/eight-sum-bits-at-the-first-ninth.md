# Eight sum bits at the first ninth

One extra prefix parity extends the first-ninth result from seven to eight bits. For distinct odd primes with `N = pq ≡ 1 mod 8`, choose the sign of their sum that makes it 2 modulo 8. Read the seven-bit menu and add the parity through `⌊5N/128⌋`. On every dyadic grid of width `W = 64·2ᵏ` with `k ≥ 1`, these readings and `N mod lcm(256,W)` determine the signed sum modulo 256. The new endpoint is well inside the first ninth, so the direct scan still ends at the first grid point above `N/9`. [Eight-bit theorem and menu size](../PrimeFactors/NinthPrefixEightBits.lean) · [Seven-bit result](seven-sum-bits-at-the-first-ninth.md)

Here is what the additional reading measures. Let `S` be the signed sum. Knowing `S mod 128` and the public product gives `(S−N) mod 128`, leaving two possibilities for `(S−N) mod 256`. Four parities at numerators 1, 2, 5 and 10 over 128 distinguish the possibilities in every eligible product class. The seven-bit menu already includes 1, 2 and 10 over 128. The verification is finite because `(S−N) mod 256` depends only on the factor residues modulo 64, and each of these four parities depends only on the factor residues modulo 128. Lean checks all relevant combinations before lifting the statement to unrestricted prime factors. [Four-parity certificate](../PrimeFactors/NinthPrefixEightBits.lean) · [Signed difference invariant](../PrimeFactors/TripledDyadicPrefix.lean)

The difference is visible on the primes `5 × 61 = 305` and `19 × 43 = 817`. Both products are 49 modulo 256. The previous width-128 menu gives the same eight parities, but the signed sums are **66 and 194**. Direct summation at `5/128` gives Jacobi sums 3 and 6. On the coarser grids of widths 32 and 64, the first separating fraction for this pair is `5/32`, which is `10/64`. [Actual prime controls](../PrimeFactors/NinthPrefixEightBits.lean) · [Independent residue enumeration and Jacobi sums](../tests/test_ninth_prefix_eight_bits.py)

There is also a shorter menu when more scan length is available. The four fixed fractions `1/32`, `2/32`, `3/32` and `5/32` determine an oriented factor residue modulo 32 from the public product class and the four supplied parities. Call the recovered residue `a`. One oriented factor equals `a mod 32` and the other equals `a mod 8`. Expanding their product gives `aS ≡ a²+N (mod 256)`, so one modular inverse gives the signed sum. This four-reading formula works for every eligible product. [Representative table and measured decoder](../PrimeFactors/ThirtySecondSumMenu.lean)

| Grid width | First sufficient numerator for eight bits | Fraction of the product |
|---:|---:|---:|
| 16 | All 15 proper prefixes can agree | — |
| 32 | 5 | 5/32 |
| 64 | 10 | 5/32 |
| 128 | 15 | 15/128 |
| 256 | 29 | 29/256 |
| 512 | 57 | 57/512 |
| 1024 | 114 | 57/512 |

The public modulus in the table is `lcm(256,W)`. At width 16, the products `13 × 197` and `277 × 61` agree at every proper grid point and modulo 256. Their signed sums are 210 and 82 modulo 256. At widths 32 and 64 the four-reading formula gives the upper bound and the 305/817 pair gives the lower bound. [Width-16 control and coarse upper bound](../PrimeFactors/ThirtySecondSumMenu.lean)

At every dyadic width `W ≥ 128`, the exact last numerator is `⌊W/9⌋+1`. The upper bound takes at most `7+2k` readings. The earlier products with different fifth bits still match every prefix strictly below one ninth while sharing arbitrarily many public product bits. Both options require acquiring the supplied parities. Direct acquisition remains linear in `N`. [Universal lower bound](../PrimeFactors/ShortPrefixFifthBit.lean) · [Sparse upper bound](../PrimeFactors/NinthPrefixEightBits.lean)
