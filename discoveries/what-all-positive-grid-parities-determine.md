# What all positive-grid parities determine

Let `L = 8D`, where `D` is a power of two. Suppose the public product residue `n` is 1 modulo 8. Take the canonical odd residues `p,q < L` of two numbers with product `n` modulo `L`. At each positive integer `b < L/2` congruent to 1 or 7 modulo 8, consider the parity of

```text
floor(bpq/L) + floor(bp/L) + floor(bq/L).
```

There are exactly `D` such positions. Their bits and the public product determine the unordered pair of residues up to changing both signs. This includes a pair with equal residues. For example, modulo 16 the diagonal pairs (1,1) and (9,9) both have product 1. Their bits at position 1 are 0 and 1. Changing both signs preserves the readings, as does swapping the factors. The result holds for arbitrary residues satisfying the hypotheses. [Lean classification](../PrimeFactors/PlusGridParityKernel.lean)

## Why the two sampled residue classes suffice

Fixing the product modulo `L` leaves one carry in the product term. For odd `b`, this term contributes the known parity of `floor(bn/L)` together with the bit `floor(pq/L) mod 2`. The reading at `b=1` gives that carry directly, since the factor residues are smaller than `L`. It follows that two candidate pairs with the same data have equal products modulo `2L`. In comparisons between the two pairs, their product terms now cancel at every position. [Product lift](../PrimeFactors/PlusGridParityKernel.lean)

The factors agree modulo 8 because every odd residue is its own inverse there. Choose their common sign to put both residues in the class 1 modulo 4. The powers of five with exponents below `L/4` represent these oriented residues. The two exponents have the same parity, so write them as `2a+e` and `2b+e`, where `e` is 0 or 1 and `a,b < D`. Reflection extends the lower sample to every power of 25. Adding `L` to a sample position flips each of its two factor columns, preserving their sum. [Power representatives and complementary half indicators](../PrimeFactors/HalfIndicatorKernel.lean)

For the generator position `25^j`, put `f_e(j) = floor(5^e 25^j/L) mod 2`. The two-factor profile is a constant bit plus `f_e(j+a)+f_e(j+b)`. The generator satisfies `25^D ≡ 1+L mod 2L`, so `f_e(j+D)=f_e(j)+1` in binary arithmetic. Shifting a window of length `D` forward by one therefore flips its parity. Summing the two-factor profile over a full such window yields `a+b mod 2` whenever `D` is even. The public product modulo 16 gives `a+b+e mod 2`: the product is congruent to `1+8(a+b+e)`. The two parities determine the lane `e`. [Window parity and restricted pair theorem](../PrimeFactors/PlusGridParityKernel.lean)

Within a lane, the cyclic translates of an antiperiodic binary profile obey the repository’s half-indicator kernel theorem. An equality between two sums of two translates either matches their unordered indices or has repeated indices on both sides. For repeated indices, equality of the product carries gives `x² ≡ y² mod 2L`. Since `x,y ≡ 1 mod 4`, the quantity `(x+y)/2` is odd. Cancelling it in the difference of squares gives `x ≡ y mod L`. At `L=8` the single carry distinguishes the two possibilities directly. [Binary translate kernel](../PrimeFactors/HalfIndicatorKernel.lean) · [Diagonal and eight-residue cases](../PrimeFactors/PlusGridParityKernel.lean)

## What the Newton readings encode

For the same sample positions, assign the index

```text
t(b) = (((N b)² − 1)/16) mod D.
```

Here `N` is any representative of the public product with `N ≡ 1 mod 8`. The numerator is divisible by 16. Equality of two indices implies `(N b)² ≡ (N c)² mod 2L`. Cancelling the odd square `N²` leaves `b² ≡ c² mod 2L`. The same diagonal argument says `b ≡ ±c mod L`, and the two positive lower-window samples must coincide. The `D` positions thus give every index from 0 through `D−1` once. [Square-index transform](../PrimeFactors/PlusGridNewtonInversion.lean)

A positive-grid binary observation of degree `r < D` has weights `choose(t(b),r) mod 2`. All `D` such observations determine any binary vector on the sample positions. To see this, suppose two vectors differ, and take the greatest index `t` at which they differ. At degree `r=t`, each smaller index has binomial coefficient zero, the index `t` has coefficient one, and all greater indices agree. Consequently the observations at that degree differ. [Binomial inversion](../PrimeFactors/PlusGridNewtonInversion.lean)

Once the observation bits are supplied, the binomial inversion uses `dD/2` binary additions for `D=2^d`. By Lucas’s theorem, an index `t` contributes to degree `r` exactly when its binary digits contain all the 1s of `r`. For each of the `d` digit positions, add the entry with that digit set into the corresponding entry with it clear. Each stage is its own inverse, and the stages commute. This operation count covers the change of basis alone. [Mathlib’s formal Lucas theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Choose/Lucas.html)

These are statements about the information in supplied observations. Each additional factor-residue bit doubles the number of observations in this construction. The native shifted reading of degree `r` uses precision `4r+v₂(r!)+3` to retain its first nonzero candidate bit. At the largest degree `D−1`, counting multiples of each power of two gives `v₂((D−1)!) = D−1−d`, so the native precision there is `5D−d−2` bits. For `D=8` the largest degree is 7 at 35-bit precision. For `D=16` the largest degree is 15 at 74-bit precision. Obtaining the stated readings from the product carries its own computational cost. [Native moment-to-floor congruence](../PrimeFactors/PrimeProductGridDigits.lean)

The last degree is necessary among these parity observations. Compare the two diagonal residue pairs `(1,1)` and `(1+L/2,1+L/2)`. Their products agree modulo `L`, and simultaneous negation does not identify them. The first pair has only zero raw bits and the second only one bits. Consequently their degree-`r` difference is the parity of the sum of `choose(t,r)` over every `t<D`, which equals `choose(D,r+1)`. Since `D` is a power of two, its only odd value in this window occurs at `r=D−1`. The example concerns residue pairs and one selected bit from each reading. A full native reading also includes other bits. [Diagonal witness and constant-vector transform](../PrimeFactors/PlusGridNewtonInversion.lean)
