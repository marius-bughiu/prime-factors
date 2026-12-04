# Reading a factor square from adjacent Pascal lanes

Four yes/no readings on $8137$ give $p^2\equiv97\pmod{128}$ for the smaller factor $p$. Only two seven-bit integers have that square ending, 79 and 113. Trial division picks 79 and gives the other factor, 103. The readings are defined using only the product. Obtaining the four answers by checking individual binomial coefficients took **1,912 column visits**. Ordinary Fermat search gives the same split on its first square test. [Integer replay](../tests/test_pascal_lane_parity.py)

Let $N=pq$ for odd primes $p<q<2p$. For a width $m>0$ let $H(j)$ count the entries in Pascal row $N-1$ that share a factor with $N$ and have column number congruent to $j$ modulo $m$. The relevant columns make up one interval $[N-p^2,p^2)$. Folding that interval into residue classes and subtracting adjacent counts cancels every interior contribution. The difference is

$$
H(j-1)-H(j)=\mathbf1_{p^2\equiv j\pmod m}-\mathbf1_{N-p^2\equiv j\pmod m}.
$$

Indices here wrap modulo $m$. When $m$ is even, $p^2$ is odd and $N-p^2$ even, so their two residues are distinguishable by parity. For **every odd** $j$, the number of hits in the union of classes $j-1$ and $j$ is odd exactly when $p^2\equiv j\pmod m$. This is an equality test for a proposed square ending. [Folded counts and parity theorem](../PrimeFactors/PascalLaneParity.lean) · [Single-interval proof](which-columns-of-the-product-pascal-row-share-a-factor.md)

Every odd square is 1 modulo eight. Given $r=p^2\bmod 2^k$, its two possible next endings are $r$ and $r+2^k$. Query the two-class parity at $j=r$ and width $2^{k+1}$. An odd answer selects $r$, and an even answer selects $r+2^k$. Lean proves the result of iterating this rule for any number of stages. For 1,024-bit prime factors it uses **1,021 supplied parities** to obtain $p^2\bmod 2^{1024}$. A unit has at most four square roots at a power of two, leaving at most four residues to check against the known bit width and the product. [Iterated decoder](../PrimeFactors/PascalLaneParity.lean) · [Bound on root count](../PrimeFactors/ConditionalStride.lean)

| Width on 8,137 | Proposed ending | Parity | Column visits |
|---:|---:|---|---:|
| 16 | 1 | Odd | 1,018 |
| 32 | 1 | Odd | 510 |
| 64 | 1 | Even | 256 |
| 128 | 33 | Even | 128 |

The final even answer selects $33+64=97$. At full width, the first parity at modulus 16 alone uses at least $2^{2044}$ column visits in this direct implementation. The cost of evaluating each binomial is additional. The reading count therefore describes the information needed from these particular classes. A practical evaluator for the parities from the product remains open. [Direct controls on odd and even residue classes](../tests/test_pascal_lane_parity.py)
