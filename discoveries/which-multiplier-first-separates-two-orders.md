# Which multiplier first separates two orders?

On $923=13\cdot71$, the multiplier 1 gives a proper gcd for 156 of the 840 unit bases. Test multipliers 1 through 3 on the **same base** and the count rises to 564. Adding 4 gains nothing. Testing through 6 reaches 836 bases. The other four fail at every multiplier. [Exhaustive enumeration](../tests/test_initial_power_multiplier_menu.py)

For a product $N=pq$, choose one unit $u$ and form $v=u^{N-1}\bmod N$. At multiplier $m$, take $\gcd(v^m-1,N)$. Write $d$ and $e$ for the orders of $v$ modulo $p$ and $q$. An order is the smallest positive exponent that gives one. All exponents giving one are its multiples. If $d<e$, no positive multiplier below $d$ can give a factor, and multiplier $d$ gives $p$. If $e<d$, the first success is $e$ and gives $q$. Equal orders make every multiplier fail. A cutoff $B$ therefore succeeds exactly when the orders differ and the smaller is at most $B$. [First separating multiplier](../PrimeFactors/InitialPowerMultiplierMenu.lean)

The count for a uniform pair in cyclic groups has a short formula. Suppose the group sizes $r,s$ are coprime and $B\ge1$. Let $L(r,B)$ count the elements whose order exceeds $B$. The **number of failing pairs** is

$$L(r,B)L(s,B)+1.$$

The product counts pairs whose two orders both exceed the cutoff. The one additional pair consists of the two identities. Equal orders divide both group sizes, so coprimality forces such an order to be one. For a cyclic group, $L(r,B)$ is the sum of $\varphi(d)$ over divisors $d$ of $r$ exceeding $B$. For example, if the size is $A L$ for a prime $L$ and $A\le B<L$, the orders at most $B$ are exactly the divisors of $A$. There are $A$ such elements and the tail contains $A L-A$. If the coordinates came from a common first power, each pair in the two images represents the same number of original unit bases. [Failure count and multiplicities](../PrimeFactors/InitialPowerMultiplierMenu.lean) · [Powered order counts](../PrimeFactors/PoweredOrderCounts.lean)

| Last multiplier tried on 923 | New successful bases | Total successful bases |
| ---: | ---: | ---: |
| 1 | 156 | 156 |
| 2 | 136 | 292 |
| 3 | 272 | 564 |
| 4 | 0 | 564 |
| 5 | 32 | 596 |
| 6 | 240 | 836 |

Here the two powered image sizes are 6 and 35. Each image pair has four original bases. By cutoff 6 at least one order always fits, leaving only the four inputs mapping to the identity pair. The public menu itself needs only $N,u,B$. Computing the initial power costs one modular exponentiation, and walking the menu costs up to $B$ gcds and $B-1$ further modular multiplications. Predicting the first success from the formula requires the two local orders, which depend on the unknown factors. [Small-group and product controls](../tests/test_initial_power_multiplier_menu.py)
