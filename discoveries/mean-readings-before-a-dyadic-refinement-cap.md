# How many parities the residue decoder requests on average

Choose an ordered pair of factor residues uniformly from the eligible pairs at width 64 × 2ᴷ. Eligibility means the product is 1 modulo 8. The decoder reads five base parities, then asks for two more whenever the surviving pairs give two different oriented sums modulo 32. Stop after at most K refinements. Its exact mean number of refinements is **(1 − 4⁻ᴷ)/32**. The mean number of supplied parities is **5 + (1 − 4⁻ᴷ)/16**, strictly below 5.0625. [Finite mean proof](../PrimeFactors/NinthUniformRefinements.lean)

At level k there are 256 × 4ᵏ eligible ordered pairs and exactly six with ambiguous observations. Each eligible pair has four lifts to the next width because either coordinate may acquire the new high bit. Over K − k further levels, each pair has exactly 4ᴷ⁻ᵏ lifts. Ambiguity at a later level implies ambiguity at every earlier level, so the number of refinements requested is the count of ambiguous levels before the cap. Summing those counts gives 8(4ᴷ − 1) refinements over the whole sample. [Projection and nesting proofs](../PrimeFactors/NinthUniformRefinements.lean) · [The six exceptional pairs](the-six-residue-pairs-that-need-the-first-ninth.md)

| Refinement cap K | Eligible ordered pairs | Refinements requested across all pairs | Mean parities supplied |
| ---: | ---: | ---: | ---: |
| 0 | 256 | 0 | 5 |
| 1 | 1,024 | 24 | 5.046875 |
| 2 | 4,096 | 120 | 5.05859375 |

Exactly six rows remain ambiguous *at* the cap. If an answer is required for every row, supply the first parity above one ninth to just those six. This gives an exact mean of **81/16 − 5/(128 × 4ᴷ)** parities and resolves every row. The extra reading reaches beyond the usual 3/32 endpoint on those six rows. [Final-reading proof](../PrimeFactors/NinthPrefixExceptionalStates.lean)

The sampling unit is an ordered residue pair. The mean counts parity values already supplied to the decoder. Directly computing the prefix parities can still take a number of Jacobi-symbol evaluations proportional to the input integer. Frequencies over actual primes in fixed-size intervals require separate prime-population estimates. [Direct measurement cost](choosing-a-grid-from-the-public-product.md)
