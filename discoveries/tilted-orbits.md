# Choose the order of the factors before computing a trace

If one factor of $N$ leaves a remainder $j$ modulo $m$, the other leaves $N/j$ whenever $N$ is coprime to $m$. A search that allows **either factor first** can keep just one ordering of each pair. With the 61 primes from 5 through 307 this saves almost half the initial rows. More than $2^{402}$ rows remain. That is a count of rows before trace compression, with no claim about the time to factor a 2,048-bit input.

[Lean proofs](../PrimeFactors/TiltedOrbits.lean) · [Generator and work counts](../experiments/tilted_orbits.py) · [Tests](../tests/test_tilted_orbits.py)

## How to avoid visiting the other half

Let $m$ be a product of distinct odd primes. First compute $\gcd(N,m)$. The following count assumes this is one. Order the primes from largest to smallest. At each prime $r$, compare the digit $x$ of $j$ with $y=Nx^{-1}\bmod r$. Keep the smaller digit at the **first** unequal comparison. Every choice is allowed after that point. A tie all the way through describes a fixed point and is emitted once. The same orientation rule appears in the earlier [one-trace search](one-trace-per-residue-pair.md) and its [implementation](../experiments/midpoint_weights.py).

For example, the factors of 2,296,933 have the following digits.

| Factor | Modulo 11 | Modulo 7 | Modulo 5 |
| ---: | ---: | ---: | ---: |
| 1,583 | 10 | 1 | 3 |
| 1,451 | 10 | 2 | 1 |

The first digit ties. The second keeps **1,583 first**. Insisting on the smaller digit at all three primes would discard both orientations. Comparing the digits in descending prime order also makes the rule compatible with negation. Replacing both nonzero digits $x,y$ by $r-x,r-y$ reverses the strict ordering at the same prime. This is the Lean theorem `reverse`.

The map $j\mapsto N/j$ is an involution. Its fixed points satisfy $j^2=N\bmod m$. There are either none or exactly $2^k$ for $k$ primes, since a represented nonzero square has two roots at each prime. Hence for $F$ fixed points the number of outputs is exactly

$$R=\frac{\varphi(m)+F}{2}.$$

Lean proves the ordering rule, coverage, uniqueness away from ties and this count. Applying it to a tilted search requires a separate interval guarantee for **both** orientations. An interval valid only when the smaller factor goes first could lose the true pair.

## Carry the inverse through the CRT

For each prime put $d_r=m^2/r^2$ and $E_r=d_r(d_r^{-1}\bmod r^2)$. Precompute two contributions per digit $x$ in $1,\ldots,r-1$,

$$E_r x\bmod m^2,\qquad E_r(x^{-1}\bmod r^2)\bmod m^2.$$

Their respective sums reduced modulo $m^2$ give $J,B$ with $JB\equiv1\pmod{m^2}$. The lane is $j=J\bmod m$. The inverse $B$ belongs to the lift $J$. It need not invert the smaller integer $j$ modulo $m^2$.

For stationary weights $m\mid tN-aj^2$, the label $C=aJ+tNB$ satisfies $m^2\mid Cj-(aj^2+tN)$. Indeed,

$$Cj-(aj^2+tN)=(J-j)B(ajJ-tN)+(JB-1)(tN-aj(J-j)).$$

Both $J-j$ and $ajJ-tN$ are multiples of $m$. The precomputed lift therefore gives the same label modulo $m^2$ as the canonical inverse formula without a fresh inversion at each leaf. Lean proves the local-to-global inverse congruence and this identity's divisibility consequence.

## Work including carries

While tied, the generator walks the primes in descending order and consults a precomputed list of smaller or equal digits. After the first strict comparison it runs the unrestricted suffix in **ascending** prime order. This puts the largest remaining radix in the innermost loop and reduces the number of carries.

Count an edge whenever the recursion chooses a digit, including digits in unfinished prefixes. For a suffix let $U$ be its number of unit tuples, $A$ its edge count if unrestricted and $T$ its edge count when entered on a tie. Initialize $(U,A,T)=(1,0,0)$ for the empty suffix. Prepend the next largest prime $r$, put $d=r-1$, and let $f$ be its number of fixed digits. The updates use the old suffix values on the right.

$$U'=dU,\qquad A'=A+dU,\qquad T'=f(1+T)+\frac{d-f}{2}(1+A).$$

For $A'$ each old tuple extends by all $d$ digits of the new innermost loop. For $T'$ each of the $f$ ties recurses, and each of the $(d-f)/2$ strict choices starts a free suffix. Taking the maximum over $f=0,2$ at each step bounds every input. The Python calculation uses integers for the bound and logs only for display.

| Work at $m=307\#/6$ | Count or upper bound |
| --- | ---: |
| CRT inversions, one per prime | 61 |
| Local digit inversions | 8,516 |
| Stored CRT contributions | 17,032 |
| Output rows $R$ | $\log_2 R < 402.560932$ |
| Chosen digits $T$, including carries | $\log_2 T < 402.565883$ |
| Accumulator additions | $2T$ |
| Output reductions | $3R$ |

The setup also needs one local mate comparison and the two contribution products and reductions per digit. The generator keeps two accumulator sums of fewer than $62m^2$ each, with at most 61 recursive levels. The integer check $500T<251\varphi(m)$ gives **fewer than 1.004 chosen digits per output** over the complete traversal. The first 128 outputs alone can cost more per output because of the initial descent. At the full modulus with the test target $N=1$ the first 128 took 219 edges, including eight fixed outputs. This test exercises the generator only. Choosing weights, constructing the trace table and searching it require separate work.

## A bounded product-only check

Run `python3 -m experiments.tilted_orbits`. The [fixture](../benchmarks/tilted-orbits.json) was selected to exercise the differing digit orders above. The search reads only the product before recovery. It uses $P=2048$, $m=385$, $K=\lfloor\sqrt{72m}\rfloor=166$ and a deliberately simple interval $[\lceil N/P\rceil,P]$ for **each** factor.

For each new $j^2\bmod m$, choose $s$ by $sN\equiv j^2\pmod m$ and $sN\equiv-1\pmod{12}$. Use the last continued-fraction convergent $b/a$ to $(s-1)/(12m)$ with $a\le K$. Then $t=as-12mb$ is stationary and $12\mid a+tN$. For true factors $x,y$ with $x\equiv j\pmod m$, the weighted sum $ax+ty$ has the lifted label modulo $m^2$. It also equals $a+tN$ modulo 24, since $x^2\equiv1\pmod{24}$ and $x$ is odd. Combine these two residues and test each possible sum $z$ in the interval by the quadratic $ax^2-zx+tN=0$ and exact division.

The run used 20 digit inversions, three CRT inversions, three further setup inversions, 150 edges, 120 output rows, 30 directions and 198 continued-fraction steps. Two sums reached the quadratic test. The successful one had $j=43$, $J=137103$, $B=2892$ and $61\cdot1583+83\cdot1451=216996$. Lean checks the lift, this sum, the discriminant, the product and primality of both factors. The tests separately compare the generator with direct enumeration for all 240 unit targets modulo 385 and check a case with 16 fixed points modulo 5,005.
