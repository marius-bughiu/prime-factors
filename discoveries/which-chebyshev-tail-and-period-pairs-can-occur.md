# Which Chebyshev tail and period pairs can occur?

For the map $f(x)=x^2-2$, choose any two tail lengths $\mu_1,\mu_2\ge0$, any two periods $\lambda_1,\lambda_2\ge1$, and any lower bound $B$. There exist primes $B<p<q$ and **one integer seed** below $pq$ with precisely these shapes modulo $p$ and $q$. Consequently an argument for a schedule that compares pairs of iterates cannot discard any pair of shapes solely because both reductions came from the same seed. The proof chooses its primes and its seed. A fixed input, a fixed seed, a ratio bound between the primes, or a prescribed bit length imposes additional conditions. [Lean theorem and certified control](../PrimeFactors/ChebyshevOrbitShapeRealization.lean)

## Why the shapes can be prescribed

Start with $z$ of multiplicative order $2^\mu d$ in a prime field, where $d$ is odd. Its trace $z+z^{-1}$ evolves after $i$ steps to $z^{2^i}+z^{-2^i}$. Two such traces agree precisely when the two units agree or are inverses. At a positive gap $k$, the equality at times $i,i+k$ therefore says

$$
2^\mu d\mid 2^i(2^k-1)\quad\text{or}\quad2^\mu d\mid 2^i(2^k+1).
$$

Both parenthesized integers are odd. Thus the tail has length $\mu$, and the period is the least positive $k$ with $2^k\equiv\pm1\pmod d$. This orbit classification is classical. Vasiga and Shallit also treat units arising from the quadratic extension. The split units in the prime field suffice for the existence statement here. [Vasiga and Shallit, Theorems 12 and 13](https://cs.uwaterloo.ca/~shallit/Papers/vas.pdf#page=14)

For period one choose $d=1$. For period two choose $d=5$, since $2^2\equiv-1\pmod5$. For any $\lambda\ge3$, take $d=2^\lambda-1$. Then $2^\lambda\equiv1\pmod d$, while both $2^k-1$ and $2^k+1$ lie strictly between zero and $d$ when $0<k<\lambda$. No primality assumption on $d$ is needed.

There are arbitrarily large primes $p\equiv1\pmod{2^\mu d}$. The cyclic group of units modulo such a prime contains an element of order exactly $2^\mu d$. Apply this twice, choosing the second prime above the first. The Chinese remainder theorem then combines the two trace values into one seed. Mathlib proves the required class-one case of primes in progressions without assuming RH. [Mathlib prime supply](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/PrimesCongruentOne.html#Nat.exists_prime_gt_modEq_one)

## A bounded example

At the same seed $27{,}888$, the following are the actual iterates up to the first repetition. Both primes were chosen for the example.

| Prime | Tail, in order | One full cycle | First repeated value |
|---|---|---|---|
| 241 | 173, 43, 160, 52 | 51, 189 | 51 |
| 311 | 209 | 139, 37, 123, 199, 102 | 139 |

At modulus 241, times $i<j$ agree exactly when $i\ge4$ and $2\mid j-i$. At modulus 311 they agree exactly when $i\ge1$ and $5\mid j-i$. Lean certifies the factorization $74{,}951=241\cdot311$ and both infinite equality patterns. The independent bounded test directly iterates every split trace for odd primes below 80 and checks all time pairs through two additional cycles. [Finite controls](../tests/test_chebyshev_orbit_shape_realization.py)
