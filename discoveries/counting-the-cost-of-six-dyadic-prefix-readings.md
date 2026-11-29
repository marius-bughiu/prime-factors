# How many readings does it take to identify the sum modulo 256?

Among ten possible yes-or-no readings, the best single schedule of three readings identifies the oriented prime sum modulo 256 on 16 of the 32 eligible product residues. Four readings reach 24 residues, five reach 28 and six reach 30. Even all ten leave an ambiguity on product residues 49 and 177. If the schedule may depend on the known product remainder, three readings suffice on 26 residues and four cover the other four resolvable residues. [Measured six-reading theorem](six-prefix-parities-for-the-signed-sum-modulo-256.md) · [All 1,024 menus](../benchmarks/joint-dyadic-sum-menus.json)

Each allowed endpoint is $mN/2^j$ with $m=1,3$ and $3\le j\le7$. On a fixed product remainder, each observation is equivalent to one bit of the XOR of $mp$ and $mq$. Enumerate the 128 odd choices of $p$ modulo 256 and set $q=Np^{-1}\pmod{256}$. For any two choices giving different signed sums, a successful menu must contain a position where their observation words differ. Testing this condition for every subset of the ten positions proves the finite counts. An independent enumeration multiplies representatives directly and checks the floor expressions for every pair. [Exhaustive enumeration](../experiments/joint_dyadic_sum_menus.py) · [Independent comparison and actual Jacobi sums](../tests/test_joint_dyadic_sum_menus.py)

## How far a shared scan must reach

A single forward scan can record every allowed reading on the way to its final endpoint. The table counts ordered residue pairs whose signed sum is then unique. The 4,096 pairs are equally weighted. These counts describe modular inputs, without imposing a probability model for actual primes.

| Last fraction scanned | Product residues resolved for every pair | Ordered pairs with one possible sum |
|---|---:|---:|
| $1/64$ | 0 of 32 | 544 of 4,096 |
| $1/32$ | 0 of 32 | 1,984 of 4,096 |
| $3/64$ | 4 of 32 | 2,640 of 4,096 |
| $1/16$ | 10 of 32 | 3,280 of 4,096 |
| $3/32$ | 26 of 32 | 3,856 of 4,096 |
| $1/8$ | 30 of 32 | 4,000 of 4,096 |

The fixed six-reading schedule alone resolves 3,968 pairs. Taking every allowed reading through the same endpoint resolves 32 more, with 96 still ambiguous. The two later endpoints provide no further distinction between the remaining sums. Even reaching $N/64$ directly requires at least $2^{2041}$ positions on a 2,048-bit input. [Counts at all ten endpoints](../benchmarks/joint-dyadic-sum-menus.json)
