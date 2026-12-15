# Why three primes suffice to choose the smallest Pascal search

The public product lets us choose which one of five small primes should give the shortest remaining factor search **on average**. For a sufficiently long interval, only 23, 29 and 31 can win. Looking up the score at 31 first sometimes settles the choice immediately. The exact mean is **403/210 ≈ 1.919 public score lookups** under the uniform residue model. The selected binomial reading itself is still needed to narrow the search. [Lean reduction](../PrimeFactors/PascalThreeChoice.lean) · [Exact comparison](../experiments/pascal_three_choice.py)

## What the public score measures

For distinct odd primes $p<q<2p$ and $N=pq$, let $C=\binom{N-1}{2\lfloor\sqrt N\rfloor}\bmod N$. Suppose we can obtain $C$ modulo one of 17, 19, 23, 29 and 31. Assume $N$ is coprime to all five. At prime $\ell$ take $a=2N\bmod\ell$. Each nonzero candidate residue $x$ for $q$ predicts the doubled reading $x^2-3x+2-a/x\bmod\ell$. Group the residues by their predicted reading. If a group has $f$ members, it contributes $f^2$ to the sum of surviving group sizes over all possible true residues. Dividing the sum by $(\ell-1)^2$ gives the mean surviving fraction under a uniform true residue. [Reading formula and score](which-pascal-reading-leaves-the-smallest-factor-search.md)

The corresponding integer model samples uniformly among odd integers coprime to the five primes in the larger-factor interval. Once it contains more than 16,934,400 such integers, both models rank the five choices identically. For a 2,048-bit product of two 1,024-bit primes, this holds even after capping the interval at $2^{1024}-1$ whenever the first Fermat midpoint misses. Shorter intervals can give different rankings. [Interval theorem and width restriction](when-the-full-width-pascal-interval-chooser-agrees-with-the-uniform-rule.md)

## The decision rule

The worst possible score at 31 is $17/225$, which is lower than the best scores at 17 and 19, respectively $11/128$ and $13/162$. All that remains is to compare the three other primes. Their local tables contain $30+28+22=80$ entries that can be prepared once.

1. Look up the score at 31. If it is below $23/392$, choose 31. This beats the best possible scores at both 29 and 23.
2. Otherwise look up 29. If the smaller of the two scores is below $17/242$, choose its prime. Even the best score at 23 cannot improve it.
3. Otherwise look up 23 and take the smallest of the three. Scores at distinct primes never tie.

Each lookup uses the public remainder $2N\bmod\ell$. Computing the score tables, comparing scores and acquiring the selected $C\bmod\ell$ are separate costs. All five primes still participate in the initial filter on candidate integers.

## Counting the lookups

There are $30\cdot28\cdot22=18{,}480$ possible triples of nonzero public parameters. Each has $16\cdot18$ extensions to the five-prime menu, so the elimination above covers all 5,322,240 parameter vectors. The winners 31, 29 and 23 occur on 11,688, 6,700 and 92 triples respectively. This count weights each triple equally. It assumes no particular distribution of actual prime products.

Four of the 30 scores at 31 settle the choice on the first lookup, accounting for $4\cdot28\cdot22=2{,}464$ triples. To require the third lookup, both the score at 31 and the score at 29 must exceed the minimum at 23. Four parameters at 31 and eleven at 29 qualify, giving $4\cdot11\cdot22=968$ triples. The remaining 15,048 need two lookups.

The experiment compares all six fixed inspection orders under the same rule of skipping a prime whenever its minimum score exceeds the best score already seen. The order 31, 29, 23 minimizes the total within this class of rules. [Reproduce the enumeration](../experiments/pascal_three_choice.py)

| Inspection order | Total lookups over 18,480 triples |
|---|---:|
| 31, 29, 23 | 35,464 |
| 31, 23, 29 | 36,960 |
| 29, 31, 23 | 37,928 |
| 29, 23, 31 | 44,220 |
| 23, 31, 29 | 52,976 |
| 23, 29, 31 | 55,440 |

## A 60-bit product that needs all three lookups

We deliberately sought a product where 23 wins. Starting with $p=927{,}000{,}001$, the 198th prime tested from $p+1{,}000{,}000$ upward was the first to give this outcome. The resulting product $N=860{,}259{,}761{,}767{,}004{,}057$ has 58,269,378 eligible integers in $(927{,}501{,}893, 2^{30}-1]$. Using just the product and width bound, the scores at 31, 29 and 23 are $17/225$, $4/49$ and $9/121$. The public scores and the exact interval counts both rank the five primes in the order 23, 31, 29, 17, 19. [Endpoint calculation](counting-pascal-candidates-without-scanning-the-interval.md)

After making the choice, the driver independently finds $927{,}000{,}001\times928{,}004{,}057$ on Fermat midpoint 136. These factors give $C=(q-1)(q-2)/2-p=430{,}595{,}762{,}585{,}223{,}539$. Its actual reading modulo 23 leaves 2,648,609 integers. Modulo 31 this particular reading would leave only 1,942,312. Choosing the best expected outcome can still miss the best outcome for a specific hidden factor. [Factor identity](what-either-half-of-one-pascal-remainder-reveals.md) · [Control and counts](../experiments/pascal_three_choice.py)
