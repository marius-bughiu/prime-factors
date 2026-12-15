# When different remainders give the same search

The [weighted search](tilting-the-factor-sum.md) tries every possible remainder of the smaller prime. Different guesses can produce exactly the same calculation. On **272 small products** we recovered the factors every time while reducing the number of comparisons by **11.05%**. That is a count of comparisons within one search design. It does not measure wall time or predict how often duplicates occur for large products.

## An example where the redundant guess is wrong

Take $N=100{,}000{,}949{,}779$ and $m=65$. There are 48 possible unit remainders $j$ for the unknown smaller prime. Two guesses, 23 and 36, give the same weights $(a,t)=(55,35)$ and the same list of 15 possible totals

$$
T=27{,}040{,}320 + 101{,}400i,\qquad 0\le i\le14.
$$

The row only needs $a,t$ and the starting total $C$. Its power comparison, sieve translation and exact recovery all work without $j$. Merging identical triples leaves **42** searches. The recovered primes are 250,013 and 399,983, with remainders 23 and 38. The correct index is seven. Requiring a recovered prime to match a single representative of a merged group could lose the answer. We test divisibility directly.

## Why the number of distinct rows drops

Fix a squarefree $m$ coprime to $6N$. The choice of weights makes $tN\equiv aj^2\bmod m$. Choose $C$ in the required interval using

$$
Cj\equiv aj^2+tN\pmod{m^2},\qquad C\equiv a+tN\pmod{24}.
$$

Write $d=\gcd(a,t,m)$, $M=m/d$, $a=du$, $t=dv$. For a fixed pair of weights and a fixed $j\bmod M$, the [Lean proof](../PrimeFactors/TiltedResidues.lean) shows that $C$ is fixed modulo $24M^2$. Indeed, if $k\equiv j\bmod M$, the difference after clearing denominators contains the product $(j-k)(ajk-tN)$. Both factors are divisible by $M$.

At each prime $r\mid d$, $C$ is divisible by $r$. The remaining digit satisfies

$$
C/d\equiv uj+vN/j\pmod r.
$$

If $uv$ is a unit modulo $r$, the map $j\mapsto vN/(uj)$ pairs equal values. It reverses itself and has at most two fixed points. So at most $(r+1)/2$ different digits survive among the $r-1$ unit remainders. Otherwise charge all $r-1$. A single coefficient divisible by $r$ really can permit all of them.

Multiply these bounds over $r\mid d$. Together the digits determine $C$ modulo $24m^2$. For counting, reduce $C$ to that period first. Its position in the actual search interval is then fixed by the weights. This bound uses every possible local input and does not assume that the algorithm selected the same weights for the paired remainder.

## Why a shared sieve still works

For a true factorization $N=pq$, $m\mid ap-tq$. Also $D=(C^2-4atN)/m^2$ is an integer from the two public congruences. Squaring $T=C+24m^2i=ap+tq$ gives, for each prime $r\mid m$,

$$
((ap-tq)/m)^2\equiv D+48Ci\pmod r.
$$

At $r\nmid a$, $C\equiv 2aj\bmod r$ is a unit. Put $b=(48C)^{-1}\bmod r$. The shifted index $i+bD+\eta$ lies in $\eta+b\{y^2\}$. As in [Stănică's quadratic-image sieve, §3](https://arxiv.org/html/2611.06580v1#S3), choose one translate for each of the two square classes of $b$. Both the class and the entire shift use only the merged record. At a prime dividing $a$, use zero shift and allow every local index. Lean checks the discriminant quotient, the actual square and the shifted identity for any chosen translate.

## What the replay charged

The [replay](../experiments/tilted_residues.py) uses all pairs of primes in $(250000,250200)$ and $(399900,400100)$. Only the product enters the search. Modulo 13 use shifts zero and one. Their union keeps ten residues. The table stores those ten in all three periods and the remaining three only in the first. A row failing the test uses three comparisons against the whole table, moving by a full period each time. Other rows need one pass. Each pass compares one value against 33 table entries.

| Work over 272 products | Original | Merged |
| --- | ---: | ---: |
| Public rows constructed | 13,056 | 13,056 |
| Dictionary insert attempts | 0 | 13,056 |
| Searches performed, including repeats | 13,056 | 12,180 |
| Passes and first gcds | 15,056 | 13,392 |
| Table comparisons | 496,848 | 441,936 |
| Additional gcds after ambiguous hits | 2,145 | 1,353 |
| Exact quadratic checks | 65 | 41 |

Both runs also use 19,122 continued-fraction steps, 13,872 setup inverses, and 8,976 table entries across the cohort. Storing and indexing triples costs time and space. A deterministic implementation can sort the public triples and keep one copy of each. This study holds the sieve fixed, including its padding, to isolate the effect of merging.

Run `python3 -m experiments.tilted_residues` from the repository root. The [standard certificate run](../benchmarks/cases.json) separately recovers the example in 8,769 Fermat midpoint checks.
