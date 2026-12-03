# When does one cubic trace determine the other?

At the smaller prime in a twin pair, one trace value determines the other for every irreducible norm-one cubic. A pass on the first check can still accompany a failure on the second. For example, among all 3,852 eligible cubics over the field of 107 elements, 36 pass the first check at the product index $107\cdot109$. Exactly two pass both. [Exact count](../PrimeFactors/CubicSingleTwinCount.lean) · [Independent census](../tests/test_cubic_single_trace.py)

## What the two checks measure

Take a monic cubic $X^3-AX^2+BX-1$. Its three roots have product one. Their sum is $A$, and the sum of their inverses is $B$. After raising the roots to a power, call these two sums $A'$ and $B'$. The checks ask whether $A'=A$ and $B'=B$. Both equalities together say the same three roots occur with the same multiplicities. [Root permutation proof](../PrimeFactors/CubicRootPermutation.lean)

If $A'=A$, **the second check passes exactly when the two cubics share a root**. Subtract their polynomials to get $(B'-B)X$. Every common root is nonzero. On a reciprocal input, where $A=B$, the root 1 persists under every power, so the first check alone suffices. Over the field of five elements the cubic with $(A,B)=(1,3)$ gives the opposite outcome. At index $5\cdot7=35$ its powered coefficients are $(1,4)$, and both cubics are irreducible. [General proof and checked example](../PrimeFactors/CubicSingleTrace.lean)

Repeated roots provide another exact comparison. Write the triple as $(a,a,a^{-2})$. Its traces are $F(a)=2a+a^{-2}$ and $G(a)=2a^{-1}+a^2$. If two nonzero choices give $F(a)=F(b)$, then $2a^2b^2(G(b)-G(a))=(b-a)^3$. Thus each distinct pair with a shared first reading has different second readings. At an odd prime $p\equiv2\pmod3$ there are exactly $p-3$ **ordered** pairs of this kind. This counts arbitrary pairs of repeated roots. In the powered example $p=17$, raising 7 to the 23rd power gives 12. Both forward traces are 5, while the backward traces are 8 and 11. [Repeated-root count](../PrimeFactors/CubicSingleRepeated.lean) · [Example](../tests/test_cubic_single_trace.py)

## The exact twin-prime count

Fix an odd prime $p$, use index $N=p(p+2)$, and consider cubics irreducible modulo $p$. Their roots cycle under $u\mapsto u^p$. At this index the resulting trace values satisfy $A'+B'=AB-3$. Supplying the value of $A'$ therefore determines $B'$. If the supplied value equals $A$, the second check passes precisely when $(A-1)(B-1)=4$ in the field. The positive and negative power sums, the cyclic resolvent $A'+B'=AB-3$, and the two repeated-root expressions above already occur in the classical theory of cubic signatures. [Trace identities at the product index](../PrimeFactors/CubicSingleTwinTrace.lean) · [Grantham, *Frobenius pseudoprimes*, §2](https://cr.yp.to/bib/2001/grantham.pdf#page=5)

Exactly $\lfloor(p+1)/3\rfloor$ irreducible cubics pass the forward check. To see the count, write the conjugate roots as $u,v,w$, put $x=uv, y=v$, and use $uvw=1$. The forward equation becomes

$$
x^3+y^3+1-x^2-xy^2-y=0.
$$

The line joining $(x,y)$ to the double point $(1,1)$ has slope $t=(y-1)/(x-1)$. Frobenius forces $t^p(1-t)=1$. This polynomial equation has $p+1$ distinct roots in the algebraic closure. Each regular slope reconstructs the original root $u$. At most two slopes are exceptional, where $t^2-t+1=0$. Three distinct slopes are counted per irreducible cubic. The interval from $p-1$ to $p+1$ contains just one multiple of three. [Slope construction](../PrimeFactors/CubicSingleTwinSlope.lean) · [Converse and exact count](../PrimeFactors/CubicSingleTwinCount.lean)

When $p>3$ and $p+2$ is prime, there are $p(p+1)/3$ eligible cubics. A uniformly chosen one passes the forward check with probability **$1/p$**. Exactly two of the forward passes also pass the reciprocal check if $p\equiv2\pmod7$, and zero do otherwise. These frequencies concern coefficient choices over one specified prime field. Computing a trace modulo a supplied product takes $O(\log N)$ fixed-size matrix multiplications by binary powering. Applying the local count to a particular row requires its irreducibility at the specified factor. For the special input promise $N=p(p+2)$, the factors already follow from $(p+1)^2=N+1$. [Denominator](../PrimeFactors/CubicIrreducibleFamilyCount.lean) · [Both checks](../PrimeFactors/CubicSingleTwinCount.lean)
