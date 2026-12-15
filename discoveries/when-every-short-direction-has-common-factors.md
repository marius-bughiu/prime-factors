# Can another short direction avoid the small primes?

**Sometimes every short choice is divisible by the same 32 primes.** We constructed a 2,048-bit product of two 1,024-bit primes and checked the row containing its actual smaller factor. Even multiplying both weight limits by 46 leaves all 32 divisors in place. At 47 times the limits, a coprime pair of weights exists. The original limit on the first weight makes 32 the largest possible number of distinct prime divisors from 19 upwards.

This rules out a uniform shortcut for the [tilted search](tilting-the-factor-sum.md). Choosing a different continued-fraction approximation cannot always restore the [small-prime tests](finite-sieve-cost.md) in the same box. The construction deliberately picks two primes with matching remainders. It says nothing about how often these rows occur, and it gives no lower bound for factoring the product by other methods. [Lean proof](../PrimeFactors/TiltedDirection.lean) · [Reproduction script](../experiments/tilted_direction.py)

## What is being optimized?

For a product $N=pq$, the tilted search tries each possible remainder $j$ of $p$ modulo $m$. In one row, choose integer weights $a,t$ so the sum $ap+tq$ has a predictable remainder and little room to vary. With $P$ bounding the larger factor and $S=\lfloor\sqrt N\rfloor$, the original limits are
$$
0<a\le K,\qquad |Pt-Sa|\le E.
$$
At scale $b$ these limits become $bK,bE$. The congruences stay fixed.
$$
m\mid tN-aj^2,\qquad 12\mid a+tN.
$$

A prime dividing both coefficients can make a local quadratic test degenerate. Consecutive continued-fraction denominators are coprime, so moving to a neighbor looks promising. But both approximations must fit the limits if we want that choice for free.

## A row with no alternative direction

Let $m$ be coprime to 12 and $N$ coprime to $12m$. The public slope $s$ satisfies $Ns\equiv j^2\pmod m$ and $Ns\equiv-1\pmod{12}$. The two weight constraints together force $t\equiv as\pmod{12m}$.

Suppose $12m=Rd$ and $s=1+cR$, with $\gcd(c,d)=1$. Then $t-a$ is a multiple of $R$. On the other hand,
$$
P|t-a|\le |Pt-Sa|+a(P-S)\le b\bigl(E+K(P-S)\bigr).
$$
If the right side is below $PR$, the only possible multiple is zero. Substituting $t=a$ back into the congruence gives $d\mid ca$, hence $d\mid a$. The same prime divisors survive **every** direction choice in this box. Dividing the weights by their common factor can lose the required congruence.

## The exact 2,048-bit example

Use the tilted parameters $P=2^{1024}$, $m=1705\cdot293\#/6$, $K=21\cdot2^{203}$ and $E=\lfloor12mP/(K+1)\rfloor$. Here $293\#$ is the product of all primes through 293. Put
$$
d=\prod_{19\le\ell\le167,\ \ell\ {\rm prime}}\ell,\qquad R=12m/d,\qquad s=1+2R.
$$
The 32 primes in $d$ are the smallest primes in the selected range. Adjoining the next one gives $173d>K$. Any other 33 distinct primes at least 19 have product at least this large. Lean verifies the comparison for arbitrary finite sets of such primes.

We reused [the certified prime](../PrimeFactors/SeparatedProthExample.lean) $p=42127\cdot2^{1008}+1$. We chose $q$ by searching downwards from $P$ in the progression
$$
q\equiv3\pmod4,\qquad q\equiv1\pmod{3^{325}},\qquad qs\equiv p\pmod m.
$$
The 53rd candidate has a [partial-order primality certificate](../PrimeFactors/PartialOrder.lean) for $3^{325}$. In particular, every prime divisor of $q$ exceeds $3^{325}>\sqrt q$. Lean checks both primes, their sizes, the product width and the slope conditions on $j=p\bmod m$.

The original box contains $(d,d)$. The spacing inequality above holds even at $b=46$. At $b=47$ we take $t=a-R$, which requires $2a\equiv-1\pmod d$. The script finds the following pair and Lean verifies both weight limits, both congruences, $\gcd(a,t)=1$ and $\gcd(a,12m)=1$.

```text
a = 12685947147283814031892601075479578467729362525498199915202566963
t =  8991153809757033583135475264188411196113900474702484383643027663
```

Thus 47 is the first **integer** enlargement admitting a primitive direction on this row. The threshold concerns simultaneous scaling of these two limits. A different shape of search region or a separate treatment for exceptional rows remains possible.

## A small check that runs the entire search

For $N=2{,}471{,}519$ we ran the [product-only tilted search](../experiments/tilted_trace_band.py) with $P=2048$ and $m=437$. It visited 396 unit rows, checked one shared key per row and recovered $1{,}229\cdot2{,}011$. Only after recovery did we select the true row $j=355$ and enumerate every direction satisfying its equations. Here $K=260$, $E=41{,}148$ and $s=553$.

| Scale | All directions | Directions with $\gcd(a,12m)=1$ |
| ---: | ---: | ---: |
| 1 | 4 | 0 |
| 2 | 9 | 0 |
| 3 | 13 | 0 |
| 4 | 29 | 4 |

The original choices are $(19,19)$, $(38,38)$, $(57,57)$ and $(76,76)$. The search chose $(19,19)$, giving the true sum $19(p+q)=61{,}560$. All choices through scale three share the factor 19. At scale four, $(997,721)$ is one coprime choice. The [standard benchmark](../benchmarks/cases.json) independently rediscovers the small factors in 48 Fermat midpoint checks and verifies their certificate.

Run `python3 -m experiments.tilted_direction` from the repository root to reproduce both examples and compare the generated constants with the Lean source. The large case constructs and certifies the input without building its collision tables.
