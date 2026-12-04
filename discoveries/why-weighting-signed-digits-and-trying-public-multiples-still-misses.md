# Why weighting signed digits and trying public multiples still misses

Multiplying a number by a small integer can reveal a factor in its signed digits that was invisible in the original digits. At $10{,}807=101\cdot107$, no subset of the original signed digits has a proper gcd with the product. After multiplying by 15, one residue group sums to $32{,}825=325\cdot101$. A different change works at $43{,}039=193\cdot223$. Its signed digits also have no successful subset, but repeating the weights $(-1,0,1)$ across digit positions gives $-30{,}687=-159\cdot193$. [Reproducible examples](../experiments/signed_weighted_masks.py)

For uniform distinct 1,024-bit primes conditioned on an actual 2,048-bit product, Lean bounds the share of products on which these broader tests can yield a proper gcd.

| Methods available | Fraction that can split |
| --- | ---: |
| One fixed assignment of coefficients from $\{-1,0,1\}$ to positions | $<2^{-114}$ |
| One fixed assignment from up to four integer values | $<2^{-78}$ |
| One fixed assignment from up to eight integer values | $<2^{-25}$ |
| All multipliers $1\le k\le2^{20}$, one prescribed binary mask for each $k$ | $<2^{-149}$ |
| All those multipliers, every cyclic digit interval at every stride for each $k$ | $<2^{-118}$ |

The four- and eight-value results require the largest and smallest coefficients to differ by less than $2^{1020}$. The first three rows concern a fixed coefficient assignment. A finite library incurs a union bound. The last two rows already cover the entire specified search, so multiplier or interval choice may depend on the input. All gcds are taken with the original product $N$. [Weighted sums](../PrimeFactors/SignedWeightedMaskPopulation.lean) · [Digits of public multiples](../PrimeFactors/SignedScaledMaskPopulation.lean)

## What changes in the counting proof

For a fixed coefficient sequence $a_i$, form the weighted sum $S=\sum_i a_i s_i2^i$, where $s_i$ are the canonical signed digits. Subtract $cN$ using the coefficient $c$ most common among the lower 1,024 positions. The gcd with $N$ stays the same, and every position carrying coefficient $c$ disappears from the readout. For three possible coefficients this removes at least 342 positions. The remaining digit codes are constrained by nonadjacency. For a consecutive run of $m$ allowed positions, the number of signed words is $a(0)=1$, $a(1)=3$, $a(m+2)=a(m+1)+2a(m)$. Run counts multiply across a forced zero. For 683 allowed sites and 341 holes, the largest possible code count is exactly $3^{341}a(342)<2^{883}$, attained by 341 isolated sites and one long run. [Sharp run counts](../PrimeFactors/SignedMaskRunCount.lean)

The reconstructed signed upper word fixes a narrow interval for $N$. The lower trits complete the weighted sum. A nonzero sum of the allowed magnitude has at most two divisors that are primes of 1,024 bits, and the interval contains at most two multiples of either with an odd companion. These counts give the displayed weighted bounds without a distribution assumption about digital carries. [Reconstruction and finite fibers](../PrimeFactors/SignedWeightedMaskPopulation.lean)

For the digits of $kN$, split the signed word at position $1024+\lfloor\log_2 k\rfloor$. This keeps the upper word bounded and ensures that products giving the same upper word still lie close together after division by $k$. The mask and its complement give the same gcd with $N$ because their sums add to $kN$. For the multipliers considered, at most 522 lower positions need to be recorded. Summing the bounds by multiplier size covers all 1,048,576 choices. For cyclic intervals, at most $\binom{2072}{3}=1{,}480{,}433{,}640$ different endpoint-and-stride triples per multiplier suffice. [Variable cutoff and union bound](../PrimeFactors/SignedScaledMaskPopulation.lean)

## Finite comparison

Among 2,472 distinct equal-width prime pairs of widths four through ten conditioned on a full-width product, the fixed ternary rule split 16 products. Twelve of these escaped all three individual groups at stride three. Taking only the residue-zero group of $kN$ split 13 products at $k=1$ and 76 over the eight odd multipliers through 15. The same receipt verifies the sharp lower-word count for every allowed-position set through width 14. These finite gains coexist with the full-width upper bounds. [Experiment and checked counts](../experiments/signed_weighted_masks.py)
