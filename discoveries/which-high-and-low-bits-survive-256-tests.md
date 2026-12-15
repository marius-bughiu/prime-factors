# Which high and low bits survive all 256 tests?

Can we find the smaller factor by guessing some of its first and last bits, then ruling out each guess that leaves no prime passing the [256 public tests](how-256-public-clues-bound-the-smaller-factor.md)? For the two 2,048-bit examples, even **knowing the first 104 bits and last 128 bits** would leave at least $2^{526}$ wrong primes in every complete group of that size. The count assumes an explicit Chebotarev estimate under Dirichlet GRH. The local Lean proof verifies the finite implications of this estimate. It does not import the analytic theorem.

This strengthens the [composite count](how-many-composites-pass-all-256-tests.md) in a different direction. Here all the candidates counted are prime. The conclusion concerns these particular signs alone. Checking division, another relation involving the product, or the primality of a complementary factor could rule out more guesses.

## Where the wrong primes occur

Write $N=pq$ with distinct 1,024-bit primes $p<q$. The interval for $p$ runs from $L=\lceil N/(2^{1024}-1)\rceil$ to $H=\lfloor\sqrt N\rfloor$. Use exactly the [archived moduli](../benchmarks/smoothed-character-witnesses.json) from the million-step search on each product. The required signs are $(p/D_i)=+1$. Every full-width prime is coprime to 60.

Take $1\le b\le228$ and choose any odd value for the last $b$ bits. **Every interval of $2^{792+b}$ consecutive integers entirely inside $[L,H]$ contains at least $2^{526}$ primes with these low bits and all 256 positive signs, even after deleting the true smaller prime.** No other prime in that interval can divide $N$.

When the interval starts at a multiple of its length, it fixes the first $232-b$ bits. Here are four possible divisions of the same bit budget.

| First bits fixed | Last bits fixed, including oddness | Length before fixing the last bits |
| ---: | ---: | ---: |
| 231 | 1 | $2^{793}$ |
| 168 | 64 | $2^{856}$ |
| 104 | 128 | $2^{920}$ |
| 4 | 228 | $2^{1020}$ |

Both products contain an entire aligned block of length $2^{1020}$. Its first four bits are 1101 on Fresh and 1010 on Crossed. Splitting this block gives $2^{228-b}$ complete prefixes and $2^{b-1}$ odd suffixes per prefix, hence at least $2^{227}$ occupied prefix and suffix pairs for each split. The result says nothing about a partial block cut off by an endpoint. Nor does it say that independent bits were learned from the product.

## Why the analytic estimate applies

The [earlier count of prime survivors](how-many-primes-pass-hundreds-of-tests.md) used the multiquadratic field $K=\mathbb Q(\sqrt{-D_1},\ldots,\sqrt{-D_{256}})$. Each $D_i$ is 3 modulo 4 and therefore has some prime divisor of odd multiplicity. Pairwise coprimality makes these square classes independent. The resulting extension has degree $2^{256}$ and is unramified at 2, since each $-D_i$ is 1 modulo 4. We now use $F=K(\zeta_{2^b})$. The cyclotomic factor is totally ramified at 2 for $b\ge2$ and trivial for $b=1$. The intersection is therefore $\mathbb Q$, so the degree is $m=2^{256+b-1}$.

For a prime $r$ in the interval, the Frobenius action on the square roots is given by $(-D_i/r)=(r/D_i)$ by reciprocity. Its action on the root of unity sends $\zeta$ to $\zeta^r$. The required signs and the chosen odd suffix select exactly one element of this abelian Galois group. The moduli are all below $2^{1010}$, so no interval prime ramifies. As in the earlier calculation, the tensor product of the quadratic orders bounds the logarithm of the root discriminant of $K$ by $\tfrac12\sum_i\log D_i\le256\cdot355$. Including the cyclotomic power basis adds at most $b\log 2\le228$. Indeed the polynomial $X^{2^{b-1}}+1$ has absolute discriminant $(2^{b-1})^{2^{b-1}}$. The tensor product is an order of full rank and its discriminant is a multiple of the field discriminant.

The [released Dirichlet zero statement](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab/src/Statements.lean#L10-L15) and [the separate verification of a shorter proof](https://math.mit.edu/~drew/shortgrh/) motivate the analytic input. By Kronecker–Weber the abelian extension $F$ lies in a cyclotomic field. Its zeta function factors into primitive Dirichlet L-functions by [the Dirichlet factorization theorem](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec19.pdf#page=11). This supplies the GRH condition in [Grenié and Molteni, Theorem 1.1, equation (1.5)](https://arxiv.org/pdf/1709.07609#page=2).

For the singleton class $C$, let $\psi_C(x)$ count unramified rational prime powers $r^j\le x$ whose Frobenius to the power $j$ belongs to $C$, weighted by $\log r$. The theorem after division by $m$ bounds $|\psi_C(x)-x/m|$ by
$$
\sqrt{x}\left[\left(\frac{\log x}{2\pi}+2\right)\frac{\log|\Delta_F|}{m}+\frac{\log^2 x}{8\pi}+2\right].
$$
For each endpoint the bound is at most $(116(256\cdot355+228)+21007)2^{512}$. Contributions from powers with exponent at least two are at most $710\cdot 2^{512}$ in total, since each base is at most $2^{512}$ and contributes at most $\log H$. This field argument, the Chebotarev estimate and the prime-power comparison are external to our Lean build.

## What Lean checks and what the search costs

The [Lean proof](../PrimeFactors/PrimeSignLanes.lean) checks the numerical coefficients, both endpoint errors combined with the prime-power allowance, the count for a fixed lane and the number of occupied pairs. If $A$ primes pass in the selected lane and the interval has length $W$, it obtains

$$
W\le m\left(710A+21{,}179{,}780\cdot2^{512}\right).
$$

For $W=2^{792+b}$ the ratio $W/m=2^{537}$, while $710\cdot2^{14}+21{,}179{,}780=32{,}812{,}420<2^{25}$. Thus $A>2^{526}$. Deleting one prime leaves the claimed lower bound. The two generated proofs check that the archived moduli are small, pairwise coprime and 3 modulo 4, and that each product has the stated complete block. The [original upper-bound proofs](how-256-public-clues-bound-the-smaller-factor.md) independently check the roots that force the positive signs. The analytic input remains explicit in the new proofs.

For each product, the original clue search spent 1,048,576 continued-fraction steps plus square removal, sorting and gcd checks. The new calculation uses the saved witnesses and arithmetic at the endpoints. It never enumerates the large primes or computes the actual Chebotarev sums. It supplies no fast search for a particular survivor.

A small exhaustive control takes $630,001,600,001$ with a 20-bit cap. From 2,048 continued-fraction steps it selects the moduli 7, 11, 223, 227 and 1,019. Sieving through 793,726 gives 14,330 primes in the search interval. Testing their signs uses 27,658 Jacobi evaluations, leaving 403 primes. Checking each survivor by division finds $700,001\times900,001$. After removing 700,001, every complete group for the first 8 and last 1 bits, through the first 4 and last 5 bits, still contains a prime. The five splits cover 206 groups with overlaps between splits. This exact small count uses no analytic hypothesis.

Run `python3 -m experiments.prime_sign_lanes` for the [bounded checks](../experiments/prime_sign_lanes.py). After `lake build`, append `--verify` to check both conditional Lean proofs.
