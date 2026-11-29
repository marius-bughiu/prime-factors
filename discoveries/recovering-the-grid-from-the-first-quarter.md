# Recovering the quadratic grid from its first quarter

At width $L=8D$, where $D$ is a power of two, **$D$ fixed endpoint parities strictly before $N/4$ recover the entire positive-square parity word**. Given $N=pq\equiv1\pmod8$ and $N\bmod L$, this determines the unordered endings of $p,q$ modulo $L$ up to simultaneous negation. For $L\ge32$, the largest scheduled numerator is exactly $L/4-1$, down from $L/2-1$ in the original schedule. Lean verifies the decoder on actual inclusive Jacobi sums for distinct primes. [Quarter decoder, endpoint and recovery theorem](../PrimeFactors/QuarterEndpointRecovery.lean)

For example, at $L=128$ the sixteen numerators are $1,2,4,7,8,9,14,15,16,17,18,23,25,28,30,31$. An endpoint reading at $b$ is one parity, the sum of the Jacobi symbols through $\lfloor bN/L\rfloor$ modulo two. A single direct pass to the furthest endpoint would still visit $\lfloor31N/128\rfloor$ symbol positions. The number of endpoint answers and the work to obtain them are separate measures. [Original positive-square word](../PrimeFactors/PlusGridNewtonInversion.lean)

## Reusing the smaller grid

Write $R_L(b)$ for the endpoint parity. At width $L=2h$, doubling the numerator gives $R_{2h}(2b)=R_h(b)$ at proper cutoffs. At an odd numerator $b$ below $h$ the reflection identity gives

$$R_{2h}(h-b)=R_{2h}(b)+R_h(b)\pmod2.$$

To recover the original word, take its lower positive-square numerators ($b\equiv1,7\pmod8$, $b<h/2$) at width $2h$. Take the already shortened schedule at width $h$ by doubling its numerators. The two sets are disjoint because the first contains odd numerators and the second even ones. Reconstruct the coarse word, then use the displayed addition to fill in its reflected fine partners. At width eight the construction starts with the single numerator one. Each individual lookup descends at most $\log_2D$ levels. [Reflection identity](../PrimeFactors/PlusGridAffineLifts.lean) · [Proof of the schedule size](../PrimeFactors/QuarterEndpointRecovery.lean)

## How close to the first eighth can the last endpoint move?

For all dyadic widths $L\ge128$, two particular pairs of residue classes agree at every numerator through $D$ and first disagree at $D+1$. This gives a universal lower bound on the largest numerator of a separating schedule. The quarter decoder gives an upper bound of $2D-1$. These are bounds on raw endpoint measurements on the fixed denominator. [Lower-bound construction](how-late-the-grid-first-separates-two-endings.md)

A separate finite computation checked whether **all** consecutive numerators from one through $D+1$ distinguish every sign-and-swap class. It worked for every dyadic width from 128 through 131,072. At each tested width, only the product remainder one needed the final numerator. At width 131,072 the computation checked 16,384 public remainders and 268,451,840 states. This is finite evidence for the first-eighth-plus-one conjecture. The quarter bound above holds at every width.

The calculation can be reproduced directly. For each $n=1,9,\ldots,L-7$, enumerate $p\equiv1\pmod4$ in $[1,L)$, set $q=np^{-1}\bmod L$, and keep $p\le q$. There must be $D+1$ rows. At each numerator $j$, encode the row bit

$$\left(\lfloor jp/L\rfloor+\lfloor jq/L\rfloor+j\lfloor pq/L\rfloor\right)\bmod2.$$

The omitted term $\lfloor jn/L\rfloor$ is common to the whole panel. Pack bits in increasing $j$ through $D+1$ and sort lexicographically with the earliest bit first. A duplicate disproves separation. Otherwise the largest first differing position among adjacent rows is the last numerator needed. This test uses exact integer operations on candidate residues. The earlier independent replay calculates the complete raw word and checks small prime products against actual signed sums. [Earlier replay](../experiments/delayed_grid_separation.py)

## Replaying the larger census

Build the optional C++20 program from the repository root. It accepts powers of two from 8 through 131,072.

```sh
mkdir -p build
c++ -std=c++20 -O2 discoveries/support/eighth_endpoint_census.cpp -o build/eighth-endpoints
build/eighth-endpoints 128 256 512 1024 2048 4096 8192 16384 32768 65536 131072
```

| Width $L$ | Product remainders | States compared | Adjacent comparisons | Largest first difference |
|---:|---:|---:|---:|---:|
| 128 | 16 | 272 | 256 | 17 |
| 256 | 32 | 1,056 | 1,024 | 33 |
| 512 | 64 | 4,160 | 4,096 | 65 |
| 1,024 | 128 | 16,512 | 16,384 | 129 |
| 2,048 | 256 | 65,792 | 65,536 | 257 |
| 4,096 | 512 | 262,656 | 262,144 | 513 |
| 8,192 | 1,024 | 1,049,600 | 1,048,576 | 1,025 |
| 16,384 | 2,048 | 4,196,352 | 4,194,304 | 2,049 |
| 32,768 | 4,096 | 16,781,312 | 16,777,216 | 4,097 |
| 65,536 | 8,192 | 67,117,056 | 67,108,864 | 8,193 |
| 131,072 | 16,384 | 268,451,840 | 268,435,456 | 16,385 |

The program compares $D^2$ adjacent pairs of sorted signatures across $D$ product remainders. It precomputes $(L/4)(D+1)$ individual floor bits and reuses their packed columns for all states. At the largest width that is 536,903,680 bits before packing alignment. Each residue product is below $2^{34}$ and uses a 64-bit integer. The final word masks unused positions before comparison. Running `build/eighth-endpoints 64` exercises the failure path: at public remainder 49 the distinct states $(5,61)$ and $(21,45)$ agree through 9. This smaller counterexample explains the $L\ge128$ in the conjecture. [Opt-in census source](support/eighth_endpoint_census.cpp)
