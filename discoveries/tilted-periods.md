# Build the repeated part of a search table once

Many of the candidate positions in the [tilted search](tilted-phases.md) differ by a whole number of periods. Their powers are different, but the polynomial used to test one period also works for the others after changing its coefficients. On a small factorization, we built the same polynomial with **84 polynomial multiplications instead of 536**. This needed eight extra modular powers and 2,240 ordinary modular multiplications for coefficient changes. Both searches tested exactly the same 537 positions.

The saving is in building and storing a product tree. The number of positions, the degree of the final polynomial and the number of gcd tests stay the same. In particular this gives no practical method for a general 2,048-bit input.

[Proofs](../PrimeFactors/TiltedPeriods.lean) · [Calculation and bounded replay](../experiments/tilted_periods.py) · [Existing polynomial arithmetic](../experiments/wide_modulus.py)

## One stored tree for many periods

Write $v=u^L\bmod N$ for the certified stride power, $M$ for the period of the local tests and $q=v^M$. Group the residues $i$ in the first period by their assigned width $w$. For one such group $S$, the keys are exactly $q^k v^i$ for $i\in S$, $0\le k<w$. This uses the actual, wrapped CRT representatives. It requires no extension of the searched interval or change to the local order test.

For a monic polynomial $f=\sum_{j=0}^d f_j X^j$ set

$$
D_c f=\sum_{j=0}^d f_j c^{d-j}X^j,\qquad
P_w=\prod_{k=0}^{w-1}\prod_{i\in S}(X-q^k v^i).
$$

Moving all roots by the same multiplier $c$ replaces the polynomial by $D_c f$. Multiplication of monic polynomials preserves the sum of their degrees, even modulo a composite integer. This gives

$$
P_{a+b}=P_a D_{q^a}P_b.
$$

Build $P_1$ with an ordinary product tree. Read the remaining bits of $w$ after the leading one, doubling the prepared block at each bit and appending one period on a set bit. For each doubling both children refer to the same stored subtree. Save its scaled top polynomial as well. Finally combine the width groups, joining the two smallest remaining degrees each time.

## Evaluate the same giant polynomial

As in the existing [collision search](../experiments/wide_modulus.py), test all whole-modulus equalities first and check the trace bounds and quadratic for each applicable giant. Build the polynomial with the remaining distinct giant keys as roots. Reduce it modulo the top baby polynomial. At a join with left polynomial $P_a$ and translated right polynomial $D_c P_b$, pass the left child the ordinary remainder. For the right child compute

$$
r=f\bmod D_c P_b,\qquad g(X)=r(cX).
$$

If $x$ is any root of $P_b$, then $g(x)=r(cx)=f(cx)$. Hence the unchanged stored tree for $P_b$ handles this child as well. Carry the integer period offset along each path for decoding. This proof works in the ring $\mathbb Z/N\mathbb Z$ without inverting coefficients. The calculation changes the coefficients **after** reduction, so a right child of degree $d$ needs at most $2d$ scalar multiplications. Reducing the transformed input first against $P_b$ would also be valid.

A proper gcd from an evaluated value gives a divisor. For a gcd equal to the full product, scan the individual giant keys against that baby until one gives a proper divisor. All global matches were already removed, so this refinement succeeds and is needed at most once. The repeated-product construction gives the same values even with repeated points and zero divisors. Distinct baby keys for the factor-recovery step still rely on the original local order check.

Lean proves the monic product identity, correspondence with the original exponents and both ways to descend a translated subtree. The grouping, cost counters and search replay are separate Python checks.

## Accounting

Let $B$ be the total number of baby positions. The ordinary tree uses $B-1$ polynomial multiplications. The new one uses

$$
M-1+\sum_{w\ \mathrm{distinct}}(\lfloor\log_2 w\rfloor+\operatorname{popcount}(w)-1).
$$

This counts one ordinary first-period tree per group, every doubling and append, and all joins between groups. Each nontrivial translation uses one modular power. The total degree of scaled copies inside a group of $a$ residues is $a(w-1)$ because each step adds exactly its copied degree to the size already prepared. Thus preparing all translations takes at most $2(B-M)$ ordinary modular multiplications.

We also count the sum of degrees of all polynomial multiplication outputs. This measures the amount of coefficient data produced, with each multiplication contributing its output degree. It does not measure multiplication time. The baseline uses adjacent pairs with an odd last child carried unchanged. Keeping the same width splits but expanding all repeated children gives a second comparison. The following ratios use the [current ten widths](tilted-phases.md) and divide by $B$.

| Work in the baby product tree | Units per position |
| --- | ---: |
| Sum of output degrees, ordinary balanced tree | 401.708 |
| Sum of output degrees, same splits without reuse | 410.442 |
| Sum of output degrees, shared subtrees | 5.603 |
| Extra degree stored for translated top polynomials | 0.999 |
| Extra scalar multiplications in construction, upper bound | 1.998 |
| Extra scalar multiplications in evaluation, upper bound | 17.741 |

Here $B\approx2^{401.365}$ and $M\approx2^{391.886}$. There are 158 nontrivial translation steps and $M+157$ polynomial multiplications. Evaluation visits every occurrence of each stored child. With the same splits the monic remainder calls have the same size bounds as before. Compared with an ordinary balanced tree the shapes can differ, especially at an odd final period. Product degrees, scalar multiplications and modular powers have different costs. No runtime ratio follows from this table. Generating keys, handling exact matches, the giant polynomial, remainder arithmetic, gcds and recovery still cost work.

## Bounded replay

Run `python3 -m experiments.tilted_periods` to print the full-scale calculation and bounded replay. The [tests](../tests/test_tilted_periods.py) also compare repeated roots and zero divisors against an expanded tree.

For $N=12,826,000,439,000,003$ and $P=2^{27}$, use $m=385$, selected primes 11 and 7, and base 2. The public search has 11 periods and widths 11, 6 and 1. There are 847 order gcds, 120 giant keys, and 537 baby evaluation gcds. Positions 181 and 456 give the factors **121,000,003** and **106,000,001** respectively. This small example has no whole-modulus matches. The ordinary tree outputs total degree 5,267, the expanded tree with the chosen splits 5,313 and the shared tree 2,423. The replay compares every coefficient of the final polynomial and all 537 evaluations against the original balanced implementation, outside the algorithm's cost counts.
