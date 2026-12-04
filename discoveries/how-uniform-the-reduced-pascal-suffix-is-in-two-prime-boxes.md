# How uniform the reduced Pascal suffix is in two prime boxes

Suppose someone gives you the leading 222 bits of the product, its final 257 bits, and the leading 222 bits of the reduced Pascal entry. In the specific population below, even the best single guess for the final 256 bits of that entry succeeds with probability at most $(115/114)^2\,2^{-256}$. Any yes-or-no question about those bits has a probability within $1/229$ of the answer for a uniform random 256-bit word. The prime-frequency conclusion takes explicit prime-count estimates as input. [Frequency proof](../PrimeFactors/PascalSuffixBias.lean)

## Which products are sampled

Choose uniformly among prime pairs $p,q$ in the following disjoint intervals, conditioned on an arbitrary fixed odd product ending $pq\equiv r\pmod{2^{257}}$. Set $P=6\cdot2^{1021}$, $Q=7\cdot2^{1021}$, and $W=2^{800}$.

$$
P<p\le P+W,\qquad Q+8<q\le Q+8+W.
$$

Every such pair gives a different 2,048-bit product $N=pq$. The public index is $2\lfloor\sqrt N\rfloor$, and the observed integer is the least nonnegative remainder $C=\binom{N-1}{2\lfloor\sqrt N\rfloor}\bmod N$. The leading words use 2,048-bit encodings, including a leading zero for the reduced entry. Both words are fixed throughout the boxes. The probability refers to this finite sample. An observer using further bits of the product has additional information outside the predictor model. [Prime boxes and fixed prefixes](../PrimeFactors/PascalPrefixPopulation.lean) · [Definition of the reduced entry](../PrimeFactors/FactorSumPascalCoefficient.lean)

## Why the labels are balanced

Put $H=2^{256}$ and $M=2H$. Write $q=2u+1$. The arithmetic identity $C=2u^2-u-p$ gives the congruence

$$
4u^3-(2c+1)u-r-c\equiv0\pmod H
$$

for the observed suffix $c=C\bmod H$. The difference of the cubic at two arguments is their difference times an odd integer. Thus it permutes the residues modulo $H$, so each $c$ determines one $u\bmod H$ and one odd $q\bmod M$. Multiplying $r$ by the inverse of that odd residue then determines $p\bmod M$. Conversely each eligible pair of residue classes yields that same suffix. This bijection uses no analytic hypothesis. [Cubic permutation](../PrimeFactors/PascalResidueSuffix.lean) · [Unique class pair and exact prime-pair event](../PrimeFactors/PascalSuffixBias.lean)

Within each box the number of primes in one unit class differs from the same main term, the logarithmic integral of the box divided by $\varphi(M)$, by at most $E=26{,}400\cdot2^{512}$. Subtracting the endpoint estimates cancels the nuisance constant for each class. The main term is at least $W/(710\varphi(M))>229E$. The largest class count is therefore at most $230/228=115/114$ times the smallest. Each suffix class uses one Cartesian product of two prime classes, giving a count ratio at most $13225/12996$. Consequently the probability of each individual word lies between $(114/115)^2/H$ and $(115/114)^2/H$. The local Lean theorem assumes the endpoint inequalities. Ernvall-Hytönen and Palojärvi's Corollary 2 supplies them under Dirichlet GRH, together with the usual logarithmic-integral increment. [Local endpoint estimates](../PrimeFactors/WideResiduePrimeSupply.lean) · [Published bound and hypotheses](https://arxiv.org/pdf/2003.01925#page=2)

For any list of $k$ suffixes, the success probability is at most $(13225/12996)k/H$. Comparing the list's mass against the mass of its complement gives the stronger odds bound. If $u$ is the list's observed probability and $t=k/H$ its uniform probability, then $12996u(1-t)\le13225(1-u)t$. Rearranging and using $(229t-114)^2\ge0$ gives $u-t\le1/229$. Applying the same argument to the complement gives the absolute bound. The list may change with the observed product ending. [Predictor and total-variation bounds](../PrimeFactors/PascalSuffixBias.lean)

## A small arithmetic check

At three suffix bits and product ending $5\bmod16$, the ordered $(p,q)$ residue pairs for suffixes 0 through 7 are $(11,15),(9,13),(7,3),(5,1),(3,7),(1,5),(15,11),(13,9)$. Take actual primes in $(200,279]$ and $(283,359]$. Exactly 20 pairs have that product ending. Evaluating the binomial before reducing gives these counts, showing how the unequal supply of small primes can affect the frequencies.

| Suffix | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Prime pairs | 0 | 2 | 1 | 4 | 4 | 2 | 6 | 1 |

The following check uses Python's standard library.

```python
from math import comb, isqrt

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

counts = [0] * 8
for p in filter(prime, range(201, 280)):
    for q in filter(prime, range(284, 360)):
        n = p * q
        if n % 16 == 5:
            c = comb(n - 1, 2 * isqrt(n)) % n % 8
            counts[c] += 1
assert counts == [0, 2, 1, 4, 4, 2, 6, 1]
```
