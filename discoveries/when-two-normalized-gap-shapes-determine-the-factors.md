# When two normalized gap shapes determine the factors

Suppose we know the common width $h$ and the odd parts of the two positive gaps below $M=2^h-1$. Call those odd parts $A,B$. The prime factors then have the form $p=M-2^iA$ and $q=M-2^jB$. Lean shows how to recover the factors without testing successive shifts. The shapes can have arbitrarily many set bits. Obtaining the shapes from the product is a separate problem.

If $i<j$, the product satisfies $N-1\equiv 2^i\pmod{2^{i+1}}$. The largest power of two dividing $N-1$ is therefore $2^i$. For unequal shifts, multiply each of the two supplied shapes by that public scale in turn and check the resulting factor. At $51{,}983$, the scale is two and shape 13 gives $255-2\cdot13=229$, leaving 227.

If $i=j$, write $z=2^i$. The relation $N=(M-zA)(M-zB)$ is quadratic in $z$. Its discriminant is
$$
D=M^2(A-B)^2+4ABN.
$$
The positive square root is $Bp+Aq=M(A+B)-2ABz$, so the correct common scale is
$$
z=\frac{M(A+B)-\sqrt D}{2AB}.
$$
The formula is symmetric in the two shapes. At $532{,}409$ the supplied shapes are 109 and 29 with $M=1023$. The square root is 115,886 and the shared scale is four, giving 587 and 907. The power of two extracted from $N-1$ is eight here. Testing multiplication and divisibility distinguishes the applicable case and rejects false guesses. [Lean recovery theorem and examples](../PrimeFactors/NormalizedGapRecovery.lean)

## Can the product supply the shapes?

A possible source is the [cyclic pair constraint](how-two-product-residues-restrict-sparse-gaps.md). At fixed stripped weights it gives a set $S$ of possible bit-pair sums modulo $h$. Fix a bit of the partner. Translating all bits of the candidate by that one position puts them inside $S$. To generate normalized shapes, choose an anchor in $S$ and enumerate subsets of its relative offsets, including offset zero.

We tested this idea on every one of the 2,219 eligible small prime pairs in the earlier width-8-through-12 census. The scales differed on 1,775 pairs and agreed on 444. For 1,356 of the 1,358 pairs with positive cyclic carry slack, the translated sets permitted **every** normalized shape on both sides at the actual weights. Even if the weights were supplied, this test alone would discard no shapes on those products. Width and slack matter, and the census is finite. [Reproducible shape census](../experiments/normalized_gap_shape_census.py)
