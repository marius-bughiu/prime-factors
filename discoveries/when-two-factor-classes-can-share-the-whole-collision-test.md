# When two factor classes can share the whole collision test

On the fixed 255-product cohort, some classes use exactly the same giant exponent, sieve residues and integer recovery equation. Their direct collision batches can be evaluated once. This reduced the full-modulus multiplication count from 2,784,290 to **2,187,474**, including 244,004 power-setup multiplications. It saved 21.44% against the previous three-prime policy, which checked every class separately. All 255 factorizations have a combined Lean certificate. [Complete comparison](../experiments/collision_packed_tables.py) · [Earlier three-prime policy](checking-each-rows-own-residues-in-a-collision-search.md)

## Predicting which classes coincide

At the fixed modulus 105 and coefficient cap 10, the product residue $N\bmod105$ predicts the groups before the expensive powers are calculated. Keep the two integer coefficients $a,t$ of a row. At each prime $r\mid105$ with $r\nmid a$, the local intercept determines the factor residue $j\bmod r$. When $r$ divides both $a,t$, the local signature becomes
$$
(a/r)j + (t/r)N/j\pmod r .
$$
Here $j$ is a unit. Two residues with this same signature are either equal or solve the corresponding reciprocal relation. A nonzero affine image admits all local residues. At the other components the applicable normalized quadratics agree up to a change in their input. CRT and canonical centering then give *equal integer giant exponents*. The finite census checks that the masks and row coefficients agree within every predicted group. [Reciprocal and ordinary components, affine images and recovery](../PrimeFactors/ReciprocalCollisionLanes.lean)

Among the 48 unit product residues, each of the 24 with negative Jacobi sign gives 32 groups. Each positive one gives 44. Every group contains one or two of the 48 factor-remainder classes. Across the cohort, 128 inputs had 32 groups and 127 had 44. The 2,556 duplicate tests all had identical integer exponents. Testing the whole group once reduced terminal gcds from 12,240 to 9,684, individual fallback gcds from 29,447 to 19,915, and equal-power checks from 83 to 55. On $15{,}994{,}179{,}811$, classes 22 and 43 give the same quadratic at index 118 and recover $100{,}003\cdot159{,}937$. [Group predictions, all masks and actual collision tests](../experiments/collision_packed_tables.py)

For arbitrary rows, sharing the residue test does not always permit sharing the factor-recovery calculation. At $391=17\cdot23$, two rows use the same exponent and sieve image. An actual global power equality occurs at index 48. One integer recovery quadratic has 17 as a root. The other has neither prime as a root. Including $a,t$ in the comparison prevents this error. [Checked counterexample](../PrimeFactors/ReciprocalCollisionLanes.lean)

## Comparison with polynomial evaluation

The benchmark uses six batch strategies on the same input-dependent powers and checks every terminal residue before factor recovery. The direct calculation with group reuse made 1,943,470 modular multiplications in the batches. On one rotated run its median time was 1.64 ms, against 1.81 ms for the direct calculation without reuse. Direct calculation per atomic bucket took 2.41 ms. Packed polynomial construction followed by Horner evaluation took 3.88 ms. The two monic remainder-tree variants took 18.03 and 19.00 ms. Their packed integer multiplications have different sizes and are counted separately in the script.

In this cohort the individual residue buckets contain only five through seven baby powers, and a combined mask has a median of one distinct evaluation point. These measurements price polynomial setup at the sizes actually tested. They do not determine the crossover for much larger batches. [Packed multiplication, reduction counters, timings and certificates](../experiments/collision_packed_tables.py)
