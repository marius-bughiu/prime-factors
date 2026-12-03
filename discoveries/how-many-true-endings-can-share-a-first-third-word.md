# How many true endings can share a first-third word?

At every prime grid width $d>1250$, fix any nonzero public product residue $n$. There are $d-1$ possibilities for an ordered first ending $a$. The second ending is then $n/a$. **At most 417,653,215,200 of these first endings can have even one inequivalent rival that predicts exactly the same readings through site $\lceil d/3\rceil$.** The ceiling stays fixed as the width increases. At width $2^{127}-1$ the exceptional fraction is below $2^{-88}$ for every $n$. The count concerns modular endings. Prime pairs in an interval have a different distribution. [Absolute ceiling](../PrimeFactors/OddGridFirstThirdExceptions.lean) · [Definition of an ambiguous ending](../PrimeFactors/NormalizedRowExceptionBudget.lean)

A reading here is the parity of the inclusive Jacobi character sum through $\lfloor jN/d\rfloor$ for $N=pq$. Removing known floor terms from each reading gives the parity predicted by the two factor endings. Exchanging the factors or negating both endings preserves the word. Uniqueness means that these symmetries account for every matching row. Testing all candidates directly examines up to $d-1$ possibilities, and obtaining the complete first third directly scans to approximately $N/3$. The theorem supplies a guarantee about information in those readings. [Reading identity and symmetry](what-a-rational-prefix-grid-determines-at-an-odd-prime.md)

## Why the number of exceptions is finite

Divide both proposed pairs by the first ending $a$. Write the result as $(1,xy)$ and $(x,y)$, where $x=c/a$ and $y=e/a$ for rival endings $c,e$. Every short signed odd relation gives a row of four coefficients on $1,xy,x,y$. A first-third tie requires two independent vanishing rows, by the one-line Fourier bound. Two independent rows have at most two common points unless they vanish along an entire horizontal or vertical line. [Rank from equal readings](../PrimeFactors/OddGridBilinearRankBridge.lean) · [Two-relation intersection](when-two-short-relations-isolate-a-grid-shape.md)

Suppose every vanishing row at the point shares a vertical line. Substituting zero for $y$ shows that the first and third frequencies cancel separately. The second and fourth must then cancel as well. A horizontal line gives the other pairing. For a pair of different unsigned slopes, all short two-column cancellations lie on a rational line, since their integer determinants have absolute value at most $2\cdot25^2<d$. The largest normalized absolute Fourier weight across these lines is about $0.2759273$, attained at ratio $3$ or $1/3$ with either sign. Lean bounds it by $7/25$. Multiplying two such bounds gives $49/625$ for the four-column smoothed correlation. After accounting for the sign approximation, more than $187d/30000$ sites in the first third distinguish the two rows. A tie therefore also rules out a shared horizontal or vertical line. [Two-column weight](../PrimeFactors/OddGridPairResonances.lean) · [Disagreements from separate cancellations](../PrimeFactors/OddGridSplitResonances.lean)

There are at most $M=26^4$ coefficient rows in the signed odd box from $-25$ to $25$. Each unordered pair that witnesses an isolated point contributes at most two possible normalized shapes, giving at most $M(M-1)$ shapes. At a fixed $n$, each shape requires $xy\,a^2=n$, with at most two choices of $a$. Multiplying gives the stated ceiling. The argument allows an exceptional shape to be counted even if its readings actually differ. [Counting isolated points](../PrimeFactors/BilinearRelationMenu.lean) · [Lifting back to the first ending](../PrimeFactors/NormalizedRowExceptionBudget.lean)

## A comparison using actual prime products

At the selected prime width 50,021, the rows $(1,153)$ and $(3,51)$ satisfy exactly 64 short relations. These include two independent rows $(-3,1,1,-3)$ and $(-9,1,3,-3)$. Every relation splits into the same two pairwise cancellations. The chosen prime products below realize both rows and agree modulo $2d$.

| Product | Prime factors | First distinguishing site | Jacobi positions through that site |
| --- | --- | ---: | ---: |
| 19,366,950,504,469 | 4,501,891 × 4,301,959 | 327 | 126,606,681,493 |
| 1,100,978,516,999 | 1,000,423 × 1,100,513 | 327 | 7,197,376,603 |

At site 327 the two actual prefix parities are zero and one. They disagree at 5,560 of the first 16,674 sites. The replay uses the known primes and inclusion–exclusion to check the readings. The benchmark's ordinary midpoint search used 1,136 and 1,193 tests respectively. [Verified prime products and first actual disagreement](../PrimeFactors/OddGridSplitReadings.lean) · [Independent integer and rational replay](../tests/test_first_third_exception_shapes.py) · [Benchmark fixtures](../benchmarks/cases.json)
