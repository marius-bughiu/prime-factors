# Reading the gap without a square root

On 96 products of two 12–21-bit primes, integer remainders recovered 89 of the winning square roots exactly. The search called the integer square-root routine on 58 candidate discriminants, down from 401, and found the same first factor on every input. The version with fewer square roots took slightly longer on this machine. [Benchmark](../benchmarks/quotient-strip-gap-roots.json) · [Search and timing command](../experiments/quotient_strip_gap_roots.py)

## A worked example

Suppose we are factoring $N=2,257$. In the ordinary ascending Lehman search, multiplier $k=6$ gives the candidate sum $z=233$. Its coprime weights are $a=3$, $b=2$. If the underlying factors are $p,q$, the sum and signed difference satisfy $z=3p+2q$ and $g=3p-2q$. The calculation below uses only $N,k,z,a,b$.

Choose $E=9$, which leaves remainder 0 modulo $3^2$ and 1 modulo $2^2$. Since $233\cdot5$ leaves remainder 1 modulo 6, take $U=5$. The expression $(2E-1)(z-2kNU)$ leaves remainder 61 modulo $2k^2=72$. The integer of smallest absolute value in that class is $-11$. The public gap bound is $\lfloor N^{1/3}\rfloor+1=14$, so it is the only possible signed gap. Its square is $121=233^2-4\cdot6\cdot2,257$. The two half-sums are 111 and 122. Dividing them by 3 and 2 yields **37 and 61**. [Checked residue calculation](../PrimeFactors/QuotientStripGapResidue.lean) · [First-hit proof](../PrimeFactors/QuotientStripBestApproximation.lean)

## Why the residue identifies a root

At the first successful square of a balanced product of distinct odd primes, some coprime pair $ab=k$ satisfies $z=ap+bq$, and $z$ is coprime to $k$. To check a given allocation, select $E$ with $E=0\pmod{a^2}$ and $E=1\pmod{b^2}$ and compute $U=z^{-1}\pmod k$. Then

$$
ap-bq \equiv (2E-1)(z-2kNU) \pmod{2k^2}.
$$

For instance, $(ap)-kNU=(ap)(1-zU)+(ap)^2U$ is divisible by $a^2$. The other component $(bq)-kNU$ is divisible by $b^2$. Combining these divisibilities gives the displayed residue. A related calculation in the earlier offset search used squared weights on the primes. Here the coefficients multiply to the actual Lehman multiplier. [Congruence proof](../PrimeFactors/QuotientStripGapResidue.lean) · [Earlier squared-weight calculation](lifting-a-signed-gap.md)

Write $r=\lfloor N^{1/3}\rfloor$. The exact search window bounds the absolute gap by $r+1$. Once **$k^2>r+1$**, each allocation gives at most one signed gap in this range. The search squares its absolute value and compares with $D=z^2-4kN$. A mismatch eliminates that allocation. When $k$ is smaller, the implementation checks the first two distinct possible absolute values and uses an ordinary integer square root if larger possibilities remain. At $k=1$ it uses the ordinary test directly. [Implementation](../experiments/quotient_strip_gap_roots.py) · [Window and gap bounds](../PrimeFactors/QuotientStripMultiplierSupport.lean)

All eligible allocations matter. For the constructed product $76,386,577$, multiplier 420 has both $21\times20$ and $28\times15$. The first allocation fails the remainder check. The second gives $28\cdot6,397-15\cdot11,941=1$ at sum $358,231$, the first successful square. The solver received the product and the public upper bound of 16,383 on the larger prime. [Constructed control and input promise](../benchmarks/quotient-strip-gap-roots.json)

## What the change costs

The 96 products use the same width-restricted multiplier stream and the same residue tests. A preliminary gcd with the multiplier reduced 538 discriminant roots to 401 for an additional 525 gcds. The table starts after this check. Two earlier 41- and 46-bit controls also preserved their first hit. [First-hit and gcd comparison](../benchmarks/quotient-strip-convergents.json)

| Root test | Ordinary discriminant roots | Winning roots read directly | Labels rejected by the extra test |
|---|---:|---:|---:|
| Square root | 401 | 0 | 0 |
| Farey-parent bound, then square root | 401 | 0 | 0 |
| Residue modulo $2k$ | 329 | 37 | 35 |
| Residue modulo $2k^2$ | 58 | 89 | 254 |

Lifting used 399 modular inverses to prepare the weights and 388 more for the sums. It added 1,186 setup squarings and 471 candidate squarings. All methods visited 13,747 multiplier intervals and computed 27,494 square roots for their endpoints. Across 24 rotated timing runs on an arm64 Mac with Python 3.9.6, the median time for the full 96-product batch was 30.50 ms using ordinary roots and 32.50 ms using the lifted residues. The timing excludes fixture loading and includes multiplier generation through the first hit. [Counters and assumptions](../benchmarks/quotient-strip-gap-roots.json) · [Replay and timing implementation](../experiments/quotient_strip_gap_roots.py)

## How many labels can still need an ordinary discriminant root?

Only the prefix $k^2\le r+1$ can need the fallback. At each $k$, Lehman's window has length at most $\sqrt{(r+1)/k}/4$. Group the multipliers by $s=\lfloor\sqrt k\rfloor$. Each group contains at most $2s+1$ multipliers. If $r+1\le H^4$, the group contains at most $(2s+1)(1+H^2/(4s))$ integer labels, and $s\le H$. For $H\ge12$ each group contributes at most $H^2$, giving **at most $H^3$ labels** in the whole prefix. This includes nonsquares and labels that fail the basic congruence screen. [Finite counting proof](../PrimeFactors/QuotientStripGapRootBudget.lean)

Taking $H=2^{171}$ gives at most $2^{513}$ such labels across a complete 2,048-bit sweep. Equivalently the upper bound grows as $O(N^{1/4})$ for this one operation. The multiplier stream, endpoint roots and modular inverses still carry separate costs. More than $2^{668}$ distinct multipliers pass the basic balanced coprime rule at full width. Locating a productive one cheaply from the product remains open. [Full-size multiplier count](../PrimeFactors/QuotientStripSupportPopulation.lean) · [Cost of generating the stream](which-multipliers-can-produce-the-first-square.md)
