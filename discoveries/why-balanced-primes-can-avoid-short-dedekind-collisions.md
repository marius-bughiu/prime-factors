# Why balanced primes can avoid short Dedekind collisions

For $27029=151\cdot179$, both primes have eight bits. Checking every starting residue, the first useful collision between fractional Dedekind scores occurs at distance $755=5\cdot151$. Every smaller distance misses. More generally, for **every** integer $K\ge1$, there are arbitrarily large pairs of primes $p<q$ with the same bit length and no useful collision at any distance $1\le h\le Kp$. The gap $q-p$ stays below a constant depending only on $K$. This settles the equal-width case left open by the earlier construction with $q>Kp$. [Bounded examples](../tests/test_dedekind_balanced_lag_avoidance.py) · [Earlier unrestricted construction](how-long-can-a-mixed-dedekind-collision-take.md)

The result rules out a fixed search radius for this particular comparison. These constructed products become easy for Fermat's method. If $q-p\le D$ and $p>D^2$, put $a=(p+q)/2$ and $b=(q-p)/2$. Then $(a-1)^2<pq\le a^2$ and $a^2-pq=b^2$. The first square test at $\lceil\sqrt{pq}\rceil$ gives both factors. The existence proof grows the prime sizes without prescribing a particular width such as 1,024 bits, and gives no frequency among randomly chosen pairs. [Lean proof of the first-midpoint split](../PrimeFactors/DedekindBalancedLagAvoidance.lean)

## What blocks both kinds of distance

Two units $a,a+h$ have the same fractional score exactly when $pq\mid h(a(a+h)-1)$. A *mixed* collision excludes identical residues and the case $a(a+h)\equiv1\bmod pq$. A mixed collision therefore needs $p\mid h$ or $q\mid h$. If $h=kp$ shares only $p$, then $(2a+h)^2\equiv h^2+4\bmod q$. Writing $d=q-p$, the right side is $(kd)^2+4\bmod q$. Interchanging $p,q$ gives the same integer discriminant modulo $p$ when $h=kq$. For $h\le Kp$, both multipliers are at most $K$. Making each discriminant a nonsquare at both primes thus removes all starts at once. [Girstmair's equality criterion](https://arxiv.org/pdf/2102.06374#page=2) · [Lean transfer in both directions](../PrimeFactors/DedekindBalancedLagAvoidance.lean)

## How to choose close primes with these properties

Fix $J=50$. Consider a list of $J$ offsets $2Bi$ for $0\le i<J$. Two prime values in a translate of this list differ by $2B(j-i)$. For every possible pair $i<j$ and multiplier $1\le k\le K$, the corresponding discriminant is

$$
(2Bk(j-i))^2+4=4m_u,\qquad m_u=(uB)^2+1,\qquad u=k(j-i)\le KJ .
$$

Take $B$ to be an even factorial divisible by all primes through a threshold $L$, and by all integers through $2KJ$. The $m_u$ are odd nonsquares and pairwise coprime. A common prime of two would divide $(u-v)(u+v)$ and hence $B$, whereas $m_u$ is 1 modulo each prime divisor of $B$. Each prime divisor of any $m_u$ also exceeds $L$. Choose an invertible residue $y$ with Jacobi symbol $(y/m_u)=-1$ simultaneously for every $u$, by prescribing one negative Jacobi value on each coprime odd nonsquare. [Finite construction](../PrimeFactors/DedekindLagAvoidance.lean) · [Nonprincipal Jacobi character](../PrimeFactors/AffineNonsquareSign.lean)

For every prime $\ell$ dividing $M=\prod_u m_u$, choose a translate $z_\ell$ so that all $J$ values $z_\ell+2Bi$ have the same Legendre sign as $y$ modulo $\ell$. Peralta's Corollary 5 gives at least $\ell/2^J-J(3+\sqrt\ell)$ translates for a prescribed consecutive sign pattern, counting zero as a residue. Discard at most $J$ translates to ensure all entries are units. Taking $L\ge(2^{J+1}J)^2$ gives a positive count for $\ell>L$. The step $2B$ is invertible modulo $\ell$, so scaling a consecutive run supplies either required sign. Matching each local sign also matches its contribution with multiplicity in the composite Jacobi symbol. [Peralta, Corollary 5 and the zero convention](https://cr.yp.to/bib/1992/peralta.pdf#page=6)

Choose $W=2^r>1+2BJ$. The Chinese remainder theorem supplies $c\equiv1\bmod W(2B)$ and $c\equiv z_\ell\bmod\ell$ for every $\ell\mid M$. Put $A=W(2B)M$. All $J$ forms $An+c+2Bi$ have negative Jacobi value modulo every $m_u$. The forms are admissible. At every prime dividing $A$ their constants are units. Every other prime exceeds $J$ and each form rules out only one residue of $n$. The forms have positive common slope and distinct constant terms. Ford's general-linear-forms version of the Maynard–Tao/Polymath theorem supplies two primes in these forms for arbitrarily large $n$. [Ford, formulation and Appendix A](https://ford126.web.illinois.edu/wwwpapers/phink.pdf#page=2) · [Polymath8b, Theorem 16(i)](https://link.springer.com/article/10.1186/s40687-014-0012-7)

For those two primes, reciprocity gives $(m_u/p)=(m_u/q)=-1$ since $m_u\equiv1\bmod4$, and the square factor 4 preserves the sign. Their distance is at most $2BJ$. The tuple lies in a single block of the form $[Wt,W(t+1))$, with residues $1+2Bi$ inside the block. For $t\ge1$, no power of two lies strictly inside such a block, so both primes have the same binary width. [Lean proof of the construction and width](../PrimeFactors/DedekindBalancedLagAvoidance.lean)

## What Lean checks

The transfer theorem `balanced` takes two hypotheses. `CharacterRuns` asserts existence of the required unit sign patterns, and `PrimePairs` supplies two primes in admissible common-coefficient linear forms. Lean now also proves `CharacterRuns` from finite coloring and arithmetic. The combined theorem `balanced_of_prime_pairs` therefore has only the prime-pair theorem as an external input. Peralta’s estimate above remains a quantitative way to obtain the runs. The finite theorem `exclude_lags` just needs the prime factors, their difference, and the nonsquare discriminants. [Elementary proof and explicit sign runs](why-the-quadratic-sign-runs-need-no-analytic-estimate.md) · [Transfer statements](../PrimeFactors/DedekindBalancedLagAvoidance.lean)

## A three-form arithmetic check

With $J=3,K=1,B=30$, the two needed moduli are $m_1=901=17\cdot53$ and $m_2=3601=13\cdot277$. Take $A=6229441920$ and $c=3285959041$. Across the three offsets $0,60,120$, the local Legendre signs are uniformly negative at 17 and 277, and uniformly positive at 53 and 13. At $n=2$ the first two forms give the primes $15744842881$ and $15744842941$. They have 34 bits each, and their product $247900078292066953021$ splits at the first Fermat midpoint. This chosen example checks the finite construction directly. The infinitude theorem uses fifty forms. [Exact local signs and lag controls](../tests/test_dedekind_balanced_lag_avoidance.py)
