# How many early parities disagree on average?

Fix any nonzero public product residue r modulo an odd prime d. Draw two first endings independently and uniformly from 1 through d−1. Each ending x determines its ordered pair (x,r/x) modulo d. At d = 1009, these two rows differ at **167.898 to 168.098 of the first 337 sites on average**, depending on r. Allow r itself to be uniform, and the mean is 168.003. Swapped, negated and identical rows retain their ordinary sampling weights in this calculation. [Exact finite identities](../PrimeFactors/OddPrefixLehmerPopulation.lean) · [Bounded census](../tests/test_odd_prefix_lehmer_population.py)

For growing prime d, take any K different sites from 1 through ⌊d/2⌋. For **every** fixed product class r, the mean number of differences lies between K/2−3/2−o(1) and K/2. When d ≡ 3 modulo 4 the sharper lower bound is K/2−3/4−o(1). The total error stays bounded even when K grows proportionally to d. With all first-half sites and d ≡ 3 modulo 4, every r has the *same* mean and its shortfall from K/2 tends to 3/4. [Finite transfer and complete-half equality](../PrimeFactors/OddPrefixLehmerPopulation.lean) · [Zhang’s published mean-square theorem](https://doi.org/10.4099/math1924.29.109)

## A classical opposite-parity count

Let h = d−1. Write L(s) for the number of ordered pairs of nonzero least residues whose product is s modulo d and whose ordinary parities differ. At site j, multiplication by j takes the candidate pair (x,r/x) bijectively to (jx,jr/x). Their product is j²r, so exactly L(j²r) of the h candidate rows show a one. This is the generalized D. H. Lehmer count. [Site bijection and parity convention](../PrimeFactors/OddPrefixLehmerPopulation.lean) · [Zhang, definition and theorem](https://www.jstage.jst.go.jp/article/math1924/29/1/29_1_109/_pdf)

Among the h² ordered, independent choices of two rows, exactly 2L(h−L) differ at that site. Put b(s) = 2L(s)−h. For any set A of sites, the exact mean Hamming distance is

$$
\frac{|A|}{2} -
\frac{1}{2h^2}\sum_{j\in A} b(j^2r)^2.
$$

This identity uses linearity of the sum over sites. Their outcomes may be correlated. In the first half, distinct j give distinct j²r, so the sum of squares is bounded by the energy over all nonzero s. For d ≡ 3 modulo 4 the negatives of these residues are disjoint from them. Negating the second ending flips its parity and gives b(−s) = −b(s), so the bound improves to half the total energy. At the complete first half these two sets cover all residues. [Energy bounds](../PrimeFactors/OddPrefixLehmerPopulation.lean)

Zhang proved that the sum of (L(s)−h/2)² over all nonzero s is (3/4)d² + o(d²). Our doubled-error energy is therefore 3d² + o(d²). Lean checks the finite identities and the deduction from a supplied energy bound. The asymptotic estimate comes from the published paper. Its error term does not supply a numerical threshold here. [Original 2003 theorem](https://doi.org/10.4099/math1924.29.109) · [Later statement by Zhang and Wu](https://doi.org/10.4064/aa143-3-8)

A further average over uniform public r gives the shortfall **K times the total doubled-error energy divided by 2h³**. This follows because r ↦ j²r is a permutation for every nonzero j. With the first K = ⌈d/3⌉ sites, the mean distance is therefore K/2−1/2+o(1). [All-products identity](../PrimeFactors/OddPrefixLehmerPopulation.lean)

## Finite first-third controls

| Prime width | Sites | Smallest fixed-product mean | Largest fixed-product mean | Mean over products |
|---:|---:|---:|---:|---:|
| 13 | 5 | 1.611 | 2.222 | 1.991 |
| 19 | 7 | 2.914 | 3.160 | 2.996 |
| 37 | 13 | 5.636 | 6.321 | 5.996 |
| 103 | 35 | 16.886 | 17.170 | 17.009 |
| 1009 | 337 | 167.898 | 168.098 | 168.003 |

The bounded test enumerates products directly for the Lehmer counts. Through width 37 it independently forms the actual row words and compares every ordered pair at five different site selections. The larger rows use the exact finite identity. Run `python3 -m unittest discover -s tests -p test_odd_prefix_lehmer_population.py`. [Replay](../tests/test_odd_prefix_lehmer_population.py)

The sampling model concerns modular endings. It does not impose a probability law on actual prime factors. A high mean distance still allows exceptional pairs to agree everywhere in the first third. Computing the population statistic supplies no readings for an individual integer. [Open first-third question](when-the-first-third-detects-a-flat-parity-grid.md) · [Cost of actual prefix observations](../PrimeFactors/EarlyOddGridPopulation.lean)
