# When a fixed exponent multiplier is optimal

For $N=38989$, raising a unit base to $N-1$, subtracting one and taking the gcd with $N$ gives a prime factor for **7,128 of 38,556 bases**. Multiplying the exponent by seven raises the count to **36,288**, the most any single multiplier can achieve. At base two the first test gives 1 and the second gives 127. The multiplier seven can be read off from the two known factors of this example. [Exhaustive count](../tests/test_optimal_shifted_power_multiplier.py)

For distinct primes $p<q$ with $N=pq$, let $g=\gcd(p-1,q-1)$ and write $p-1=gr$, $q-1=gs$. The reduced periods $r$ and $s$ are coprime. Fix a positive multiplier $k$ before drawing a uniformly random unit $u$. The chance that $u^{k(N-1)}$ equals one modulo $p$ is $A=\gcd(k,r)/r$. Modulo $q$ it is $B=\gcd(k,s)/s$. The two events are independent, and a proper gcd requires exactly one of them. The success probability is therefore $A(1-B)+(1-A)B$. [Exact count and probability](../PrimeFactors/OptimalShiftedPowerMultiplier.lean)

**The maximum is $1-1/s$.** A multiplier attains it precisely when $r$ divides $k$ and $\gcd(k,s)=1$. Choosing $k=r$ makes every base pass at $p$ and only one in $s$ pass at $q$. If neither period divides $k$, the success probability is at most one half. Evaluating a given multiplier costs a modular exponentiation and a gcd. Choosing the smallest optimal multiplier by this formula requires the hidden value $(p-1)/g$. Every optimal multiplier for 15 is odd, while every optimal multiplier for 35 is even. [Optimality criterion](../PrimeFactors/OptimalShiftedPowerMultiplier.lean)

For $38989=127\cdot307$, the reduced periods are 7 and 17. The ordinary Fermat search also certified this product after testing 20 consecutive midpoints, from 198 to 217. All four gcd outcomes below were counted by evaluating each unit base directly.

| Multiplier | Gives 127 | Gives 307 | Gives 1 | Gives 38,989 |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 5,184 | 1,944 | 31,104 | 324 |
| 7 | 36,288 | 0 | 0 | 2,268 |
| 17 | 0 | 33,048 | 0 | 5,508 |
| 119 | 0 | 0 | 0 | 38,556 |

The independent census covered every pair of distinct primes at most 19 and every multiplier through $rs$ for that pair. It checked 391 multiplier choices and 50,104 base evaluations, including the two units modulo 6. On the constructed family with reduced periods 3 and 5, the theorem explains why multiplier three reaches four fifths and multiplier one reaches two fifths. [Census](../tests/test_optimal_shifted_power_multiplier.py) · [Constructed 2,048-bit example](when-a-public-seed-change-splits-a-full-width-example.md)
