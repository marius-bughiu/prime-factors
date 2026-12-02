# How often does a string of binary grid readings match?

On the prime grid of width **1009**, fix any nonzero public product r. Among the 1008 possible ordered first endings, **each** four-bit word at sites 2, 4, 8 and 16 occurs between **16 and 116 times**. Two independently drawn ordered rows with that product agree on all four readings with probability **6.29% to 7.22%**, depending on r. Uniform four-bit words would give 6.25%. [Finite census](../tests/test_odd_prefix_binary_box_population.py) · [Lean identities](../PrimeFactors/OddPrefixBinaryBoxPopulation.lean)

For a growing odd prime width d, fix r and take k sites 2, 4, …, 2ᵏ. Put T = 2ᵏ. If T = o(d¹ᐟ⁴/log d), the fraction of the d−1 ordered first endings producing **any prescribed word of k bits** is (1+o(1))/T, uniformly in both r and the word. The probability that two independent rows agree at every one of these sites is also (1+o(1))/T. This is a joint law for the whole word. It holds as k grows in the stated range and needs no independence assumption on the individual parities. The finite transfer is checked in Lean. The growth estimate uses a published modular-hyperbola discrepancy bound. [Finite transfer](../PrimeFactors/OddPrefixBinaryBoxPopulation.lean) · [Chan and Shparlinski, equation (1)](https://doi.org/10.4064/aa142-1-5)

## From a reading to a square count

The candidate endings are the two nonzero least residues x and y = r/x modulo d. Split [0,1) into T equal intervals and write u = ⌊Tx/d⌋, v = ⌊Ty/d⌋. The reading at site 2ⁱ, for i from 1 through k, is the XOR of digit i in the binary expansions of x/d and y/d. This follows because (2ⁱx mod d) and ⌊2ⁱx/d⌋ have the same parity for odd d. Thus the entire word is u XOR v. Starting at site **1** instead gives the same law after multiplying both endings by the inverse of two, which changes the public product to r/4 modulo d. [Digit identity, whole-word equivalence and rescaling](../PrimeFactors/OddPrefixBinaryBoxPopulation.lean)

A prescribed word w permits exactly T pairs of cells, one for each u and its partner v = u XOR w. The number of rows with word w is the sum of the point counts in these rectangles on xy ≡ r mod d. Each coordinate cell has either H or H+1 integers, where H = ⌊d/T⌋. Every rectangle contains a translated square of side H and fits in a translated square of side H+1. Including the possible endpoint d adds no nonzero residue. [Cell endpoints and square brackets](../PrimeFactors/OddPrefixBinaryBoxPopulation.lean)

For a square of side s, Chan and Shparlinski state a count of s²/d with error O(√d log²d), uniform in the product and the translation. They give an asymptotic error here, without a numerical constant for a chosen d. If an explicit bound E holds for those square count errors, Lean proves that, for 1 < T < d, each word count differs from (d−1)/T by at most **TE+4**. Dividing by d−1 gives the word probability. [Primary paper, page 59](https://www.impan.pl/shop/en/publication/transaction/download/product/83339#page=1) · [Rounded transfer](../PrimeFactors/OddPrefixBinaryBoxPopulation.lean)

Write h = d−1 and f(w) for the word counts. The ordered collision count for two independent first endings is exactly

$$
\sum_w f(w)^2 = \frac{h^2}{T} + \sum_w \left(f(w)-\frac{h}{T}\right)^2.
$$

Consequently the collision probability is between 1/T and 1/T + T(TE+4)²/h². The same upper bound applies to agreement throughout any longer scanned prefix containing the selected positions. Many candidates can still share any given short word. [Collision identity and bounds](../PrimeFactors/OddPrefixBinaryBoxPopulation.lean)

## Finite controls

| Prime width | Selected sites | Word count across all products and words | Collision probability across products |
|---:|:---|---:|---:|
| 13 | 2, 4 | 0–8 | 33.33%–55.56% |
| 37 | 2, 4, 8 | 0–16 | 16.05%–27.78% |
| 257 | 2, 4, 8 | 8–60 | 12.66%–14.83% |
| 1009 | 2, 4, 8, 16 | 16–116 | 6.29%–7.22% |

The replay checks individual bits and the shift to site one directly, including menus longer than the small test grid. At widths 7, 11, 13 and 17 it measures the largest error over all permitted translated squares and checks the resulting inequalities. Run `python3 -m unittest discover -s tests -p test_odd_prefix_binary_box_population.py`. [Independent controls](../tests/test_odd_prefix_binary_box_population.py)

Counting cells uses a model of uniformly sampled modular endings. Obtaining the readings for a particular integer still requires its Jacobi-prefix observations. For a literal evaluation, the largest endpoint on the listed power-of-two sites is ⌊T N/d⌋ when T < d. This population argument does not evaluate that sum or prove uniqueness from the first third. [Actual observation formula](../PrimeFactors/EarlyOddGridPopulation.lean) · [Mean distance on arbitrary site sets](how-many-early-parities-disagree-on-average.md)
