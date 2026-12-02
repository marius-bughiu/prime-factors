# How much of a rational lag grid needs measuring?

For $N=221$ on a grid of width 30, **seven signed lag readings determine all 29 proper sites**. The seven readings are 206, 194, 176, 164, 144, 134 and 114. At the one-third site the inferred answer is 72, exactly half the reading of 144 at one sixth. The first-quarter rule works for every even grid width coprime to a product of distinct odd primes. [Lean reconstruction theorem](../PrimeFactors/JacobiLagQuarter.lean) · [Independent replay from signed Jacobi symbols](../tests/test_jacobi_lag_refinement.py)

A lag reading measures shifts of a whole period. Let $S(x)$ be the sum of the signed Jacobi symbols $(j/N)$ through $x$, with the endpoint interpreted cyclically. Set $E(h)=\sum_{x\bmod N}(S(x+h)-S(x))^2$. The reading at $j/d$ is the signed difference

$$
R_d(j)=E(\lfloor jN/d\rfloor+1)-E(\lfloor jN/d\rfloor).
$$

It takes two neighboring *energies* to obtain a slope. For the seven supplied sites in the example, the last lag is 51 and its neighbor is 52. With a prepared table of all 221 signed prefixes, direct evaluation of those 14 distinct energies takes $14\cdot221=3{,}094$ squared differences. The independent replay calculates all 221 energies to check the inferred values. The physical lag fraction measures the range of shifts. Each energy still sums over every starting point. [Energy definition](../PrimeFactors/JacobiPrefixLagCovariance.lean) · [Prior one-third reading and its acquisition cost](../PrimeFactors/JacobiRationalLagSlopes.lean)

## Which readings across denominators repeat information?

For any positive $d,k$ with $\gcd(k,N)=1$, the $k$ finer sites over $j/d$ satisfy

$$
\sum_{a=0}^{k-1} R_{dk}(j+ad)=R_d(j).
$$

Thus a supplied coarse reading and any $k-1$ of its children fix the remaining child. The restriction falls on the refinement factor $k$ alone. The fixed product 221 illustrates why it matters. At $d=1,j=0$, the coarse reading is 192. Refining by 13, a divisor of 221, gives a sum of zero. [Exact refinement theorem](../PrimeFactors/JacobiLagRefinement.lean) · [Counterexample replay](../tests/test_jacobi_lag_refinement.py)

The arithmetic uses the function $b(x)=1-2\{x\}$, with $\{x\}$ the fractional part. Each slope for $N=pq$ at $x=j/d$ is $Nb(x)-p\,b(qx)-q\,b(px)+b(Nx)$. For any multiplier $m$ coprime to $k$, the $k$ lifts permute all residues modulo $k$ in the $b(mx)$ term. Summing that row recovers the original term, including when $mx$ is integral. This is the degree-one Bernoulli multiplication formula in finite integer form. [Proof for each term](../PrimeFactors/JacobiLagRefinement.lean) · [Raabe's multiplication formula](https://dlmf.nist.gov/24.4.E18)

## Why does the first quarter suffice?

Write the even width as $W=2M$ and abbreviate $R_W(j)$ by $f(j)$. On proper sites, reflection gives $f(W-j)=-f(j)$. Refinement by two gives

$$
f(j)+f(W-2j)=f(M-j), \qquad 0<j<M.
$$

For $W/4<j<W/2$, the right-hand index is already in the first quarter. If the other unknown index $W-2j$ is still above the quarter, its distance from $W/3$ doubles. The iteration therefore reaches a known site, apart from the fixed point $j=W/3$. There the equation reads $2f(W/3)=f(W/6)$. The midpoint is zero by reflection. The zero numerator, whose slope is the totient, is a separate reading. For two real profiles satisfying the relations and differing by at most $\varepsilon$ on the first quarter, the difference at every proper site is at most $s\varepsilon$ whenever $2^s>W$. [Quarter reconstruction](../PrimeFactors/JacobiLagQuarter.lean) · [Error propagation](../PrimeFactors/JacobiLagQuarterExtension.lean)

For the **two stated linear relations alone**, every assignment of rational numbers at the first $\lfloor W/4\rfloor$ sites extends uniquely on the proper grid. Over the integers there is exactly one restriction when $6\mid W$ — the entry at $W/6$ must be even. Thus omitting any one of these coordinates permits different abstract profiles, even if all the others are supplied. Actual Jacobi slopes carry further arithmetic constraints, and additional refinements can introduce further identities. [Construction and integral extension criterion](../PrimeFactors/JacobiLagQuarterExtension.lean)

The pinned Riemann repository suggested asking how measurements change when a level is refined. Its Hecke class-sum theorem compares weighted sums over double cosets at two levels. It assumes finite class spaces and stabilizers, compact open levels, a subgroup/conjugacy condition, and values compatible with the map to the coarser classes. The Jacobi result uses the public coprimality test and an elementary permutation of residues. All its proofs here are independent of RH. [Pinned class-sum theorem and proof](https://github.com/leanprover-community/riemann-hypothesis/blob/4ec62d087b09beb83e6ca15f4441809e34248b43/src/Lib/Adelic/Hecke/ClassSums.lean#L263-L287)
