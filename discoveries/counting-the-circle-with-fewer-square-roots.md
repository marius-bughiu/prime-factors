# Counting the circle with fewer square roots

For an integer cutoff $D$, let $W(D)$ count pairs $0<a<b$ with $a^2+b^2\le D$. A difference of two consecutive counts can reveal one bit of the prime sum on the product class studied earlier. All the calculations here take only $D$ as input. Their costs concern one exact count. [From the circle to the factor sum](what-survives-the-adjacent-divisor-prefix.md)

## Count the complete triangle first

Write $R=\lfloor\sqrt D\rfloor$ and $h=\lfloor\sqrt{D/2}\rfloor$. In every column $1\le b\le h$, all $b-1$ positive choices of $a<b$ lie inside the circle. Above that triangle the disk itself limits the smaller coordinate. Hence

$$W(D)=\frac{h(h-1)}2+\sum_{b=h+1}^{R}\lfloor\sqrt{D-b^2}\rfloor.$$

The direct sum over the smaller coordinate uses $h$ individual roots. The column formula uses $R-h$ and two setup roots. For every $D\ge2^{2047}$, Lean bounds the ratio $(R-h)/h$ strictly between 41.420% and 41.429%. Both counts grow on the scale of the square root of the product. [Geometric proof, uniform bounds and 62-bit control](../PrimeFactors/WedgeColumns.lean)

## Evaluate several character-weighted rows together

Let $A(y)=\lfloor(y+3)/4\rfloor-\lfloor(y+1)/4\rfloor$, the sum of the character $\chi_4$ through $y$. The hyperbola identity for the cumulative divisor-character sum $C(D)$ is

$$C(D)=\sum_{x=1}^{R}\big(\chi_4(x)\lfloor D/x\rfloor+A(\lfloor D/x\rfloor)\big)-R A(R).$$

Under the classical Jacobi two-square formula, $2W(D)=C(D)-R-h$. On an interval where $px+\lfloor qD/x\rfloor$ is constant, the sum reduces to four sums of floors of affine functions. Two account for $x$ congruent to one and three modulo four. Two more account for the character prefix at the row height. These sums use the Euclidean algorithm. Applying the proved reciprocal-row schedule takes $O(D^{1/3}\log^2 D)$ integer operations, counting an operation on a whole integer as one step. [Character identity and Jacobi premise](../PrimeFactors/WedgeCharacterHyperbola.lean) · [Four floor sums](../PrimeFactors/WedgeCharacterRuns.lean) · [Block schedule and cost model](weighted-rows-at-rational-tangents.md)

For $D=2^{40}-17$, the 32 rows starting at 330,304 share the value 86,544,053 for $p=131,q=13$. Their signed contribution is $26,629,081-26,628,921+26,629,053-26,629,036=177$. Over the whole cutoff the evaluator grouped 718,272 rows into 24,026 runs and evaluated 330,303 rows individually. All three formulas gave $W=431,776,311,210$. [Reproducible counts and operation totals](../benchmarks/grouped-circle-count.json)

| Cutoff $D$ | Direct rows | Direct columns | Grouped character rows |
| --- | ---: | ---: | ---: |
| $2^{40}-17$ | 0.063 s | 0.020 s | 0.237 s |
| $2^{58}-17$ | 27.21 s | 10.34 s | 30.56 s |
| $2^{62}-17$ | 112.17 s | 50.77 s | 97.31 s |

These are process CPU seconds on one arm64 machine with Python 3.9.6. The 40-bit figures are medians of five runs with scalar block width 16. The larger figures are single runs at width 128. The 62-bit result is $1,811,004,862,686,263,714$, with 628,983,398 outer columns compared with 1,518,500,249 smaller-coordinate rows. The direct columns were fastest at every measured size in the table. No full-size timing was attempted. To replay the largest comparison, run `python3 -m experiments.grouped_circle_count --timings 62 --scalar-block 128 --repeats 1`. [Evaluator and accounting](../experiments/grouped_circle_count.py)

## What the final rows can tell us about an exact representation

Put $c=\lfloor\sqrt{2D}\rfloor$ and $g=\lfloor\sqrt{2D-c^2}\rfloor$. Across the last $k=2^{511}$ smaller-coordinate rows of any 2,048-bit cutoff, each row endpoint has coordinate sum $c$ or $c-1$. The transition occurs at $a=\lceil(c-g)/2\rceil$. The entire subtotal follows from $h,c,g$ and integer arithmetic. More than $2^{1022}$ earlier rows remain. An exact representation in these final rows must have sum $c$ and difference $g$. A parity test, a perfect-square test and a range check decide whether the resulting single candidate works. [Terminal subtotal and exact shell test](../PrimeFactors/WedgeTerminalRows.lean)

At 100,017 the final twelve rows contribute 140 points, including $216^2+231^2=100{,}017$. At 100,016 the same twelve rows contribute 139 with no exact representation. At 100,019 the parity check passes and the square check fails. The first cutoff was chosen to illustrate the geometry and factors as $3^2\cdot11{,}113$. [Checked examples](../PrimeFactors/WedgeTerminalRows.lean) · [Factorization fixture](../benchmarks/cases.json)

Among all sorted pairs of distinct 1,024-bit primes whose product has 2,048 bits, **fewer than one in $2^{489}$** have an exact representation in those last $2^{511}$ rows. The proof encodes a hit by its smaller coordinate and its odd gap. It rules out one residue class modulo five, bounds the number of remaining codes, and uses an unconditional lower bound on the number of eligible prime pairs. This gives a population bound for a specified band. Other parts of the circle can still contain representations. [Unconditional counting proof](../PrimeFactors/WedgeTerminalPopulation.lean)
