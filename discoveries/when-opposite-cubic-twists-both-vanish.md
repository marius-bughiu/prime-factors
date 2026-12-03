# When opposite cubic twists both vanish

At \(N=3{,}105{,}671=2351\cdot1321\), the two translated cubic readings with constants \(+1\) and \(-1\) **both equal zero modulo \(N\)**. Their gcds with the product return \(N\). Lean and a separate direct binomial check both find that the constant \(2\) gives gcd \(2351\). Thus the first two constants alone cannot guarantee a distinction. Lean also proves a positive result for nearby factors. Among the mixed products described below, **the negative twist succeeds for every absolute factor gap up to 24**. At the next even gap, \(3823-3797=26\), it can fail. [Opposite-twist certificate](../PrimeFactors/CubicHassePairedTwistsControl.lean) · [Sharp gap threshold](../PrimeFactors/CubicHassePairedTwistsGapControl.lean) · [Independent arithmetic checks](../tests/test_cubic_hasse_paired_twists.py)

The input is an odd product \(N=pq\). Its factors satisfy \(p\equiv5\bmod6,\ q\equiv1\bmod6,\ p<2q\). We study
\[
 H_b(N)=[X^{2h}]\big((X+1)^3+b\big)^h,\qquad h=(N-1)/2.
\]
At either public constant \(b=\pm1\), the reading is always zero modulo \(p\). A nonzero value modulo \(q\) makes the gcd equal \(p\). The prime labels in the proofs explain the outcome after the fact. Computing the reading is a separate expense. [Mixed cubic criterion](../PrimeFactors/CubicHasseSeparation.lean)

## Which pairs of twists can disappear together?

Write \(p=6a+5\). For a unit \(b\bmod q\), a previously checked identity reduces the relevant cross coefficient to \(b^a P(1/b)\). Here \(P\) has every coefficient nonzero from 0 through its exact degree
\[
 d=\min\!\left(a,\left\lfloor(q-3-((p-1)\bmod q))/3\right\rfloor\right).
\]
The two readings with constants \(b,-b\) therefore fail together exactly when \(X^2-b^{-2}\) divides \(P\) over the field modulo \(q\). Equivalently, writing \(P(X)=E(X^2)+X O(X^2)\), both \(E(b^{-2})\) and \(O(b^{-2})\) vanish. At \(p=233,\ q=157\), exactly three unit constants fail individually, namely \(50,107,153\). The first two are opposites. [Reciprocal identity](../PrimeFactors/CubicHasseUnitTwists.lean) · [Exact support](../PrimeFactors/CubicHasseUnitTwistDegree.lean) · [Orbit divisibility](../PrimeFactors/CubicHassePairedTwists.lean)

More generally let the supplied reciprocal constants be all \(m\) distinct roots of \(X^m-A\) for some nonzero \(A\bmod q\). They all fail precisely when \(X^m-A\) divides \(P\). If it divides, write \(P=(X^m-A)Q\). A quotient of degree less than \(m-1\) would leave the coefficient of degree \(m-1\) zero when \(d\ge m\). This contradicts the dense support. Thus a whole orbit can fail only when \(d+1\ge 2m\). A complete orbit with \(2m>d+1\) is guaranteed to work at least once. In particular every opposite pair works when \(d\le2\). The threshold from dense support alone is sharp because \((X^m-1)(1+X+\cdots+X^{m-1})\) has degree \(2m-1\), all coefficients nonzero, and vanishes at every \(m\)-th root of unity. Realizing a large orbit modulo an unknown \(q\) requires additional information. The two public signs are available immediately. [Checked orbit threshold and cubic application](../PrimeFactors/CubicHassePairedTwists.lean)

## An exact test indexed by the factor gap

Let \(i=|p-q|/2\) and define positive integers
\[
 U_0=U_1=1,\qquad U_{i+1}=12iU_i+3(2i-1)^2U_{i-1}\quad(i\ge1).
\]
Then \(\gcd(N,H_{-1}(N))=p\) **if and only if** \(q\) does not divide \(U_i\). For each fixed gap, all exceptional ordinary primes belong to the finite list of prime divisors of one specified positive integer. The bound \(U_i\le15^i i!\) gives a sufficient success condition even without factoring \(U_i\). The criterion uses the factor gap and \(q\) as parameters. Computing \(U_i\) takes \(i-1\) scalar recurrence updates for \(i\ge1\). [Gap criterion and size bound](../PrimeFactors/CubicHassePairedTwistsGap.lean)

To see where the integer comes from, put \(T_j=[X^j](X^2+3X+3)^j\) and \(k=(q-1)/2\). At the ordinary prime, the central and next coefficients satisfy \(T_k=T_{k+1}\ne0\bmod q\). The recurrence for \(T_{k+i}\), with its odd denominators cleared, gives
\[
 (2i-1)!!\,T_{k+i}\equiv U_iT_k\pmod q .
\]
The empty double factorial is 1. Reflection gives \(T_{k+i}\equiv(-3)^iT_{k-i}\pmod q\). Since \(i\le k\), all the factors in the double factorial are units. The target cross coefficient is \(T_{k+i}\) or \(T_{k-i}\), according to which prime is larger. This proves the equivalence in both factor orderings. [Equal split-prime neighbors](../PrimeFactors/CubicHasseWindowNeighbor.lean) · [Cleared midpoint recurrence](../PrimeFactors/CubicHasseWindowProduct.lean) · [Reflection](../PrimeFactors/CubicHasseWindowReflection.lean)

The eligible offsets through 12 are \(1,2,4,5,7,8,10,11\). Lean checks a common factorization bound for these eight integers and eliminates each possible ordinary prime using its residue, the bound \(2i<q\), and primality of the partner. For example, \(177019\) divides \(U_7\), but the required partner would be \(177005\), a multiple of five. At \(i=13\), \(3823\mid U_{13}\) and \(3797\) is an eligible partner. In this example the positive twist succeeds. Fermat's elementary square test also recovers this specially close pair at its first midpoint. [Finite exclusion and first failing gap](../PrimeFactors/CubicHassePairedTwistsGapControl.lean) · [Sign comparison](../tests/test_cubic_hasse_paired_twists.py)

## What the two readings cost

At \(2351\cdot1321\), the target index is \(1{,}552{,}835\) and the compressed local degree is 96. Lean checks the 97 local coefficients needed to certify both zeros using the known example factors. Starting from the product alone, expanding the translated cubic at either sign gives 517,612 binomial terms. Both signs can share one pass by accumulating the terms whose exponent of \(b\) is even separately from the odd ones, then taking their sum and difference. The term count remains \((N+1)/6\), exceeding \(2^{2044}\) for the full-width mixed inputs. These are counts for this expansion. A faster method for the general product-only coefficient remains open. [Numerical certificate](../PrimeFactors/CubicHassePairedTwistsControl.lean) · [Full-width literal cost](../PrimeFactors/CubicHasseSexticCounts.lean)

An opt-in census covers every inert prime \(5\le p\le9000\) and ordinary prime \(p/2<q<2p\), with each mixed pair counted once. Among 199,798 pairs, 199,691 had neither reading zero modulo \(q\), 58 had only the positive twist zero, 48 had only the negative twist zero, and one had both zero. The counts apply to these specified finite ranges. Reproduce them with `python3 experiments/cubic_paired_twists.py --limit 9000`. [Census source](../experiments/cubic_paired_twists.py)
