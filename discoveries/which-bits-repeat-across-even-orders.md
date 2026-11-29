# Which bits repeat across even orders?

For $N=33$, moving from $L(-2)$ to $L(-6)$ changes each of the two quadratic special values by a multiple of 32. Their combined change is divisible by 128. In this example all three powers are exact. The same constraints hold for every eligible product when the two even orders differ by four. This links readings at different orders, including cases where neither order is zero. [Congruences for even orders](../PrimeFactors/QuadraticEvenMomentCongruences.lean) · [Exact replay](../benchmarks/even-moment-pair-bounds.json)

Write $V_c(u)=L(-u,\chi_{-cN})$ for $c=4,8$ and distinct odd primes with $N=pq\equiv1\pmod8$. For even $u>v\ge0$, put $s=v_2(u-v)$ and $A_c=V_c(u)-V_c(v)$. Then **$2^{s+3}$ divides both $A_4$ and $A_8$, and $2^{s+5}$ divides $A_4+A_8$**. Lean's finite Bernoulli theorem allows all nonsquares $N\equiv1\pmod8$. The identification with the displayed primitive quadratic $L$-values uses the classical formula $L(-u,\chi)=-B_{u+1,\chi}/(u+1)$. [Finite Bernoulli and generating-series identity](../PrimeFactors/PeriodicEulerDerivative.lean) · [Special-value formula, Eq. (2)](https://matwbn.icm.edu.pl/ksiazki/aa/aa71/aa7137.pdf)

The integer calculation behind the divisibilities uses $U=2^{s+5}$ and shares one set of integer weights between the characters.
\[
w_U(j)=\sum_{t=0}^{N-1}t\left(\frac{j+Ut}{N}\right),\qquad
M_c=\sum_{j<U}c(j)w_U(j)(j^u-j^v).
\]
Here $c(j)$ is the real dyadic character of discriminant $-4$ or $-8$. The finite transfer gives $N A_c+M_c\equiv0\pmod U$. On odd $j$, $2^{s+2}\mid j^u-j^v$. Reflection $j\leftrightarrow U-j$ supplies a further factor of two because both the character and the weight change sign. In the character sum only $j\equiv1,7\pmod8$ survive. There the two characters agree and $j^u-j^v$ is divisible by $2^{s+3}$, giving the combined bound. [Transfer from the finite values to integer rows](../PrimeFactors/PeriodicMomentRows.lean) · [Reflection and divisibility](../PrimeFactors/EvenMomentPairBounds.lean)

## A comparison starting at order two

| $N=33$ | $V_c(2)$ | $V_c(6)$ | Difference | Exact power of two dividing the difference |
| --- | ---: | ---: | ---: | ---: |
| $c=4$ | −3,212 | −226,375,243,052 | −226,375,239,840 | $2^5$ |
| $c=8$ | −18,472 | −20,489,673,223,432 | −20,489,673,204,960 | $2^5$ |
| Sum | −21,684 | −20,716,048,466,484 | −20,716,048,444,800 | $2^7$ |

Dividing the two individual differences by 32 and their sum by 128 gives three odd integers. An independent computation from the 64 odd residue rows at $U=128$ gives $M_4=1{,}346{,}708{,}065{,}111{,}200$ and $M_8=-259{,}636{,}797{,}430{,}560$. Both $33A_c+M_c$ are divisible by 128. A separate regression evaluates the quarter-period Euler polynomials of degrees two and six and reproduces both native values. [Worked integers](../benchmarks/even-moment-pair-bounds.json) · [Independent regression](../tests/test_even_moment_pair_bounds.py)

## Where equality holds and where it fails

The main replay uses $33,65,161,697$, the smallest distinct-prime products in the four eligible common residue classes modulo eight, plus $1457$ as a known example of unequal individual valuations. It checks the seven ordered comparisons $(0,2),(2,6),(4,12),(2,18),(6,38),(2,14),(6,70)$. The last two include a spacing with odd part three and one divisible by 64. Each of the 35 combinations passed at both $U$ and $2U$, computing fresh progression weights for each period. The two products 33 and 65 attain the theoretical bounds in all seven comparisons. [Selected products, order pairs and exact valuations](../benchmarks/even-moment-pair-bounds.json)

Extra factors of two can depend on the starting order. Two additional products were selected specifically to expose that dependence. For $3017=7\cdot431$, the combined valuation is 11 from orders 0 to 2 and 12 from orders 2 to 4. At $3281=17\cdot193$, the $-8N$ valuation is 12 and then 11 across the same intervals. The proven lower exponents are 4 individually and 6 in the sum for both comparisons. [Counterexamples at fixed spacing](../benchmarks/even-moment-pair-bounds.json)

## Work charged to the readings

The replay builds the Bernoulli numbers as exact fractions from their recurrence with $B_1=-1/2$. It contracts the resulting polynomials with signed integer power sums at the original periods $4N$ and $8N$. The progression check uses just the input product, a table of Jacobi symbols and the integer weights above. Across the five main inputs, it builds 2,413 symbol-table entries, visits 14,478 odd native positions, performs 945,720 multiplications to form powers on native units, and visits 9,806,432 progression terms. The two additional counterexamples are separate from these counts. [Reproducible implementation](../experiments/even_moment_pair_bounds.py)

For these direct evaluators the two native periods contain $6N$ odd positions. One progression table costs $UN/2$ summands, shared across the two characters and all orders using that $U$. With $N$ of bit length $b$, both counts grow exponentially in $b$ even at fixed order spacing. The congruence predicts repeated low bits once a reading is supplied. The cost of acquiring a reading remains part of any use at a large product. [Earlier eighth-order example and cost](where-the-two-negative-eighth-values-first-differ.md)
