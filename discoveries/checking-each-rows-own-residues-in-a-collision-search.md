# Checking each row's own residues in a collision search

For each of 255 balanced products, keep the same 48 candidate factor-remainder classes and the same giant powers as in the earlier search. Change which baby-table entries each giant checks. Combining exact residue tests at three, five and seven reduced the total modular multiplications from **7,009,377 to 2,784,290** relative to the earlier vertex-sieve policy with its fallback. All 255 products required fewer multiplications. All 255 recovered prime pairs have a Lean certificate. [Complete experiment](../experiments/collision_residue_tables.py) · [Earlier comparison](combining-vertex-sieving-with-shared-collision-powers.md)

## Why the true pair survives

Suppose the factor is $p=j+mx$, and $g(x)=ax^2+bx+c$ produces an integer label $i=g(x)/p$. At every prime $r\mid m$ on a unit class $j$, the shifted label $i+z$ is a value of the quadratic $j^{-1}g(x)+z$ modulo $r$. If that polynomial happens to be affine and surjective at seven, it can still restrict labels at three and five. Lean proves that for pairwise-coprime component moduli, the full image of the polynomial corresponds exactly to the Cartesian product of its local images. Consequently their sizes multiply. [Label and exact CRT cardinality](../PrimeFactors/JointCollisionResidues.lean)

On $16{,}009{,}780{,}279=100{,}003\cdot160{,}093$, the smaller prime is on class 43 modulo 105. The three local images have sizes 2, 3 and 7. Exactly 42 of the 105 residues remain, including the actual shifted label 166. The product and the recovered primes are also included in the independent benchmark.

## What the complete scans cost

Each search covers the public balanced interval for every product of a prime strictly between 100,000 and 100,200 and one strictly between 159,900 and 160,100. The expected primes enter only for validation. The new strategy rolls the baby powers once, places each entry in one residue bucket, and gives each giant references to the buckets its own quadratic allows. This keeps the original row translations and lets different rows share stored powers.

| Policy | Multiplications modulo the input | Individual gcds after a saturated batch | Products split by gcds alone |
| --- | ---: | ---: | ---: |
| Centered, all entries | 8,201,136 | 133,433 | 245 |
| Signed powers, all entries | 8,068,388 | 133,847 | 245 |
| Earlier shared vertex sieve or fallback | 7,009,377 | 113,131 | 245 |
| Signed powers, row-specific sieve at 7 | 5,154,580 | 77,847 | 241 |
| Signed powers, row-specific sieves at 3, 5 and 7 | **2,784,290** | **29,447** | **237** |

Every policy made 12,240 terminal gcd calls and used one modular inversion per input. The three-prime policy used 76,926 giant-power multiplications, 4,070 to initialize the baby powers, 163,008 to roll them and 2,540,286 in the direct product batches. Eighteen products needed the integer quadratic recovery after a collision modulo the whole product. [Quadratic recovery theorem](../PrimeFactors/GlobalCollisionRecovery.lean)

The three-prime policy also made 163,263 bucket appends, 482,544 references across 7,040 bucket selections, 84,096 small-prime multiplications, 206,176 finite-difference updates, and 36,720 mask intersections. On one rotated local run the median search took 1.88 ms, compared with 2.48 ms using seven alone and 3.29 ms with the earlier sieve/fallback. These times include per-product setup. The fixed cohort uses 34-bit inputs and direct product batches. The counts give no estimate of the cost of covering every class of a general 2,048-bit input. [Measurement and deterministic checks](../experiments/collision_residue_tables.py)
