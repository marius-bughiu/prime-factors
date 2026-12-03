# How often can varying both Lucas parameters produce a pass?

Suppose all we know is a 2,048-bit product of two distinct 1,024-bit primes. We can choose both integer parameters of a Lucas sequence after seeing the product. Even if each parameter has magnitude up to $2^{511}$, fewer than one in $2^{227}$ eligible products passes an ordinary Lucas test anywhere in that entire range once we exclude the automatic and singular cases below. This limits how often a strategy that needs a whole-product pass can begin. [Full-width bounds](../PrimeFactors/VariableLucasHeightPopulation.lean)

For a choice $(P,Q)$, set $D=P^2-4Q$, $U_0=0$, $U_1=1$, and $U_{j+2}=P U_{j+1}-Q U_j$. The public test asks whether $U_E$ is divisible by $N$, with $E=N-(D/N)$ and $(D/N)$ the Jacobi symbol. Modular doubling evaluates the test in logarithmically many arithmetic operations for one parameter pair. The table counts a product once if **any** permitted pair passes, even if a rule selects different parameters on every input. [Classical test and evaluation, Shallue and Webster §2](https://msp.org/obs/2019/2-1/obs-v2-n1-p25-s.pdf#page=4) · [Definition of the counted event](../PrimeFactors/VariableLucasMenu.lean)

| Maximum parameter magnitude | Cutoff $T$ in the proof | Fraction of eligible products passing somewhere |
|---|---:|---:|
| $2^8$ | $2^{511}$ | Below $2^{-482}$ |
| $2^{64}$ | $2^{482}$ | Below $2^{-452}$ |
| $2^{128}$ | $2^{449}$ | Below $2^{-420}$ |
| $2^{256}$ | $2^{385}$ | Below $2^{-355}$ |
| $2^{511}$ | $2^{256}$ | Below $2^{-227}$ |

We omit $P Q D=0$ and $P^2=Q,2Q,3Q$. The latter three cases and $P=0$ make the public term exactly zero whenever the input is odd and the Jacobi sign is nonzero. We allow positive and negative parameters and common factors between them. The height bound makes every retained $Q$ and $D$ nonzero modulo each eligible prime. [Classification of automatic passes](which-lucas-parameters-always-pass.md)

For $N=pq$, write $g=\gcd(p-(D/p),q-(D/q))$. A pass occurs exactly when both primes divide $U_g$. For $g\le T$, the inequality $0<|U_g|<2^{(b+1)g}$ limits its number of 1,024-bit prime divisors. For $g>T$, each signed neighbor must be a multiple of the same large integer. Counting these neighbor pairs once works for every parameter choice because each neighbor has only two possible original primes. The denominator comes from the project's unconditional lower bound on the number of eligible products. The table gives upper bounds, and does not estimate the actual success frequencies. [Rank equivalence](../PrimeFactors/VariableLucasRank.lean) · [Term growth](../PrimeFactors/VariableLucasGrowth.lean) · [Eligible prime count](../PrimeFactors/ChebyshevPrimeSample.lean)

For a small control, take all 14 twelve-bit products of distinct six-bit primes. Of the 28 regular parameter pairs with magnitudes at most three, some pair passes on each of 2,419 and 3,599. The fixed choice $(3,1)$ misses all 14 products. On 2,419 the two passing choices are $(2,-1)$ and $(-2,-1)$, related by sign scaling. The replay compares all 392 public results with the common-index criterion. [Independent recurrence and census](../tests/test_variable_lucas_height.py)
