# How overlapping grids align the factor endings

For 167,137 = 397 × 421, readings at grid widths 35 and 55 give exactly four possibilities for the first factor modulo 385. They are 12, 36, 349 and 373. The two grids use **42 distinct supplied parities**. Reading every positive site in the first half of a width-385 grid would take 192. Obtaining the parities directly still takes a long scan. Its final position falls only from 83,351 to 82,049. [Measured theorem and prime certificates](../PrimeFactors/OverlappingOddGridReadings.lean) · [Independent replay from the actual Jacobi symbols](../tests/test_composite_grid_endings.py)

## How to combine the readings

Take two distinct odd primes p and q, and odd grid widths coprime to their product. The inputs at each width d are the public product remainder modulo 2d and the inclusive prefix parities through floor(jN/d), with j running from one through floor(d/2). On an ordinary grid the possible first-factor remainders are p, q, −p and −q modulo d. Recovering a list locally leaves a choice of which entry corresponds to the same factor on the next grid. [Single-grid classification](how-many-odd-factor-endings-survive-a-complete-grid.md)

Suppose two grids have a common divisor h on which those four remainders are distinct. A proposed first factor has only one remainder modulo h, so its two local choices must have the same label. The Chinese remainder theorem then fixes that label modulo the least common multiple of the widths. This works along any connected chain of grids with such an overlap at every link. A different divisor may supply the distinction at each link. [Alignment and measured connected-family theorem](../PrimeFactors/OverlappingOddGridReadings.lean)

There is a test using only the public product. If neither N nor −N is a square modulo an odd prime h, then p cannot equal either q or −q modulo h. The four labels are distinct there. At h = 5 this works for the public remainders 2 and 3. Other data can establish separation when this sufficient test is inconclusive.

## Two controls and the acquisition cost

| Product | Grid widths | Residue modulus | Distinct prefix endpoints | Surviving first endings |
| --- | --- | ---: | ---: | ---: |
| 167,137 | 5, 7, 11 | 385 | 10 | 64 |
| 167,137 | 35, 55 | 385 | 42 | 4 |
| 167,137 | 385 | 385 | 192 | 4 |
| 167,137 | 35, 65, 143 | 5,005 | 112 | 4 |
| 168,821 | 35, 55 | 385 | 42 | 8 |
| 168,821 | 385 | 385 | 192 | 4 |

For the three-width chain the first link shares 5 and the second shares 13. The gcd of all three widths is one. The four surviving residues modulo 5,005 are 397, 421, 4,584 and 4,608. A full half-grid at width 5,005 uses 2,502 endpoints and its final prefix ends at 83,551. The 112 readings in the chain reach 82,984. The direct shared scan can see a zero Jacobi symbol already at 397. [Chain proof](../PrimeFactors/OverlappingOddGridReadings.lean) · [Direct comparison](../tests/test_composite_grid_endings.py)

In the second control, 168,821 = 401 × 421. Both factors are 1 modulo the common divisor 5. Eight first endings then pass the width-35 and width-55 tests, and four pass the combined width-385 test. Both products have close prime factors and need one ordinary midpoint test. The improvement measured here concerns the number of supplied parities needed to determine modular endings.
