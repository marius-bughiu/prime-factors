# At most 24 residue pairs need testing at each refinement

The five-bit rule reads prefix parities on a dyadic grid. For a 2,048-bit product the chosen denominator can be as large as 2²⁰⁴⁸. The residue calculation is much smaller: it starts with 256 ordered pairs at width 64 and tests at most 24 new pairs each time the width doubles. [Checked update and work bounds](../PrimeFactors/NinthPrefixResidueDecoder.lean)

At the first width, keep the ordered pairs consistent with the public product and the five measured bits. Stop as soon as all surviving pairs give the same oriented sum modulo 32. If two answers remain, every surviving pair must be one of six possible ordered residue pairs. [Six-pair classification](the-six-residue-pairs-that-need-the-first-ninth.md)

When the width doubles from W to 2W, each coordinate x has two lifts, x and x + W. An ordered pair therefore has four lifts. Filter those lifts by the new public product residue and two new measured parities. An earlier numerator j moves to 2j, which is the same fraction and the same Jacobi prefix. Lean proves that this update returns exactly the rows a fresh search at width 2W would return. It also proves the actual residue pair survives, so stopping on agreement gives the true oriented sum. [Refinement and stopping proofs](../PrimeFactors/NinthPrefixResidueDecoder.lean)

For N = 26,441 the width-64 transcript leaves all six rows. At width 128 the product remainder is 73 and the two new bits are 0 and 1. The 24 lifts reduce to (9, 65), (65, 9), (63, 119) and (119, 63). All four give answer 10. [Checked four-row result](../PrimeFactors/NinthPrefixResidueDecoder.lean)

At depth k the work bound is 256 + 24k row tests. For 2,048-bit N this is at most **49,264 row tests**, plus the work to obtain at most **4,089 public parities**. Each refinement reads its two new bits once for all rows. The direct measurement still visits the integers through ⌊3N/32⌋ and dominates this accounting. [Product-dependent cutoff](choosing-a-grid-from-the-public-product.md)
