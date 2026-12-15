# How often can distinct sign choices give the same giant power?

For a fixed slope the factor remainders share one short pair of weights. The [direct sign walk](tilted-direct.md) also shares much of the arithmetic for constructing their powers. Can many different signs then be replaced by a single power?

On the 60-prime modulus below, the usual order check allows **at most 46 distinct unshifted exponents** to give any one power at a hidden prime. When the first comparison of the two factors is strict at 311, that falls to 24. A regular class with this comparison still needs more than $2^{54}$ different field values out of the $2^{59}$ retained signs. This limits savings from merging identical powers. It does not impose a time lower bound on algorithms that avoid listing them.

[Lean proofs](../PrimeFactors/TiltedSignCube.lean) · [Bounded control](../experiments/tilted_sign_cube.py)

## The sign choices

Use $m$ equal to the product of primes from 5 through 311 except 17 and 41. Assume the public product $N$ is coprime to $12m$. For a fixed value of $j^2/N\bmod m$, each local remainder $j\bmod r$ has two possible signs. There are $2^{60}$ sign combinations before [choosing a factor order](tilted-orbits.md). A signed coordinate refers to the remainder of the factor, independently of any later reflection of the search interval.

Put $L=24m^2$. The weights $a,t$ are constant on the class. Each canonical bottom $C$ is in the same interval of $L$ consecutive integers and satisfies

$$
C\equiv a+tN\bmod24,\qquad Cj\equiv aj^2+tN\bmod m^2 .
$$

At every unchanged sign, the bottoms agree modulo $r^2$ by [stationarity](../PrimeFactors/TiltedResidues.lean). If $r$ does not divide $a$, then $C\equiv2aj\bmod r$ distinguishes the two signs. Thus a regular class, with $\gcd(a,m)=1$, has distinct bottoms. In other classes first merge exactly identical exponents, retaining one witness sign vector for each. The bounds below concern the remaining exponents.

Before sieve translations the exponent is $X=a+tN-C$. All differences have absolute value below $L$. At the first digit where $j$ and $N/j$ differ, the oriented enumeration keeps the smaller one. This digit is the largest prime $r\mid m$ with $j^2\ne N\bmod r$, independent of the sign vector. Negating the two local digits reverses their order. The sign of $j$ there is consequently fixed throughout the oriented class. All other signs are free.

## A finite bound from average pair disagreement

Let the tested stride be $L_*=bB\prod_r w_r$. The common modulus $b$ and radices $w_r$ are pairwise coprime, while $B$ can have common factors with them. Suppose the exponents have common residue modulo $b$, agree modulo $w_r$ on unchanged signs, and differ by less than $L_*$ in absolute value. Let $g$ denote a unit modulo one factor. Assume $(g^{L_*})^h\ne1$ for $1\le h\le H_*$.

If $X,Y$ are distinct exponents with equal powers, let $d=b\prod_{\rm unchanged}w_r$ and write $X-Y=dz$. Raising $g^{dz}=1$ to $L_*/d$ gives $(g^{L_*})^z=1$. Hence

$$
H_* < |z| < B\prod_{\rm changed} w_r.
$$

Consider $2k+1$ exponents with the same power. A binary coordinate split into groups of sizes $u,v$ differs on $2uv\le2k(k+1)$ ordered pairs. Multiply the preceding inequalities over all $(2k+1)2k$ ordered pairs of distinct exponents and take the $2k$th root. Putting $Q=B\prod_r w_r$ gives

$$
H_*^{2k+1}\le B^kQ^{k+1}.
$$

Violating this inequality bounds the multiplicity by $2k$. This is a weighted form of the binary Plotkin bound. It needs no assumption of independence or cancellation among signs, and no hypothesis on zeta zeros.

For the unshifted powers use $b=24$, $w_r=r^2$, $B=1$. For a fixed comparison at 311 we can instead put $311^2$ in $b$ and omit it from the radices.

| Exponents, within one slope | Tested stride | Required check through | Maximum multiplicity |
|---|---:|---:|---:|
| Canonical | $L$ | $2^{413}$ | 46 |
| Canonical, digit 311 fixed | $L$ | $2^{413}$ | 24 |
| Canonical | $L$ | $2^{540}$ | 2 |
| Translated, regular at the selected primes | $LM$ | $2^{760}$ | 4 per reflection bit |
| Translated, arbitrary failures | $LM$ | $2^{760}$ | 8 per reflection bit |

Only the first two bounds apply with the [ordinary order check](skip-half-the-starting-rows-again.md). The last three rows require stronger checks. When 311 is the first strict comparison and a usable pivot, its sign and the reflection bit are both fixed throughout that oriented slope. The regular translated bound then covers the whole slope, under its stronger order assumption. For a nonzero polynomial over the prime field whose roots must include all the indicated keys, its degree is at least the number of exponents divided by the multiplicity bound. This statement concerns the degree. A high-degree polynomial can still have a short evaluation rule.

## Why the translation keeps a third power

Let $M=m/(5\cdot7\cdot11\cdot13)$ be the selected period. Restrict to a common reflection bit and one common chunk offset, in particular the first chunk. On a reflected row use the transformed weights and bottom from the [pivot rule](../PrimeFactors/TiltedPivot.lean). Write $K=4atN$, $\delta=(C^2-K)/m^2$ and let $s\in[0,M)$ be the CRT translation. The translated bottom is $F=C-Ls$. Its span is strictly below $LM$. On a good selected prime the translation satisfies

$$
\delta\equiv48C(s-\eta)\pmod r.
$$

Here $\eta$ is the usual zero or one and is common at each unchanged good sign. Expanding the square gives

$$
F^2-K+48m^2\eta F\equiv0\pmod{r^3}.
$$

For two such bottoms $F,G$ the difference factors as $(F-G)(F+G+48m^2\eta)$. The second factor reduces to the unit $2F\bmod r$, so $r^3\mid F-G$. At other unchanged coordinates the original $r^2$ remains available.

Use $w_r=r^3$ at good selected primes and $r^2$ elsewhere. The product $B$ of failed selected primes accounts for the remaining factors of $LM$. Since $B\mid a$ on the original positive-weight row, the [hexagon bound](hexagonal-tilted-weights.md) gives $B\le24R<2^{206}$. This yields the two translated bounds in the table for $Q=m^2M$. No bound across different chunk offsets or different slopes is being asserted.

## What the optional order check costs

The upper guard $2^{760}$ at stride $LM$ would use two lists of $2^{380}$ positions per base. For 450 attempted bases that is fewer than $2^{390}$ positions. Trial division of a discovered return exponent would use fewer than $2^{389}$ trial candidates in total. The stride has the same known primes as $L$, with 56 extra prime occurrences. The local polynomial tests, return stripping, accumulated-order fallback, and giant and baby generation still require work. A clear guard for $g^{LM}$ implies the same one for $g^L$. This stronger guard is a way to test an obstruction, with no speedup claimed or added to the standard search.

## A product where two unshifted powers really coincide

The [control](../experiments/tilted_sign_cube.py) first searched $N=772{,}202{,}781{,}313$ with $P=2^{20}$, $m=385$, $M=77$ and base two. It recovered 743,881 and 1,038,073 using 154 order gcds and 12,412 giant–baby gcds. Trial division then checked each factor's primality. The input was selected to exhibit repeated unshifted powers.

The separate audit examined all 30 slopes with eight signs each, before choosing one factor order. There were 232 distinct exponent records counted within slopes. Of the 840 within-slope pairs, eight had equal exponents. Among the remaining 832, two pairs gave equal powers modulo 743,881, with no such pair modulo 1,038,073. The local orders of $2^L$ were 6,199 and 6,179, verified by direct iteration and separately from the prime-minus-one factorizations. Both imply multiplicity at most two on this small modulus. The two repeated pairs had globally opposite signs, so the ordered generator already excludes one of each. The 352 distinct-label comparisons with equal reflection bit showed no additional repeated powers after translation.

Lean checks the weighted pair argument, the passage from powers to distance, the cubic lift, the fixed-digit comparison, the polynomial degree implication and the displayed large-size numerical inequalities. The [modulus proof](../PrimeFactors/TiltedSwap.lean) checks the prime list and the standard order bound. The application of the local rules to all row coordinates, the operation counts and the example are checked separately in arithmetic and code.
