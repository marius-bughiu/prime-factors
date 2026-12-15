# Can the reflected series supply the first two signed readings?

**For every 2,048-bit product with the opposite signs specified below, one of the first two readings misses by at least 1/1,250 if both are computed by matching weighted sums on indices coprime to the product.** The 128-reading schedule allows only 1/524,288. This rules out a specific shortcut even when we choose between the direct series and its Fourier reflection separately at each height.

## The attempted shortcut

Take the [signed Euler readings](two-signed-euler-readings-per-scale.md) for a nonprincipal primitive real character $\chi$ of level $m$ with $\chi(p)=1$, $\chi(q)=-1$, and $N=pq$ for two distinct primes. Let $\eta$ be its lift to level $mN$, $z=it$, $c=t\log(N)/2$ and $u=t(\log q-\log p)/2$. The reading is
$$
\sin c-\tfrac12\operatorname{Im}\left(e^{ic}\frac{L(z,\eta)}{L(z,\chi)}\right)=\sin u.
$$

The original series at real part zero does not generally converge. One reason to try reflection is that it moves the calculation to real part one. Write $\widehat f$ for the unnormalized finite Fourier transform on the period of $f$, using negative exponents. The [functional equation for periodic coefficients](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/ZMod.html#ZMod.LFunction_one_sub) gives
$$
\frac{L(z,\eta)}{L(z,\chi)}
=N^{-z}\frac{L(1-z,\widehat\eta)}{L(1-z,\widehat\chi)}.
$$
The gamma and parity factors cancel because the characters agree at $-1$. The ratio of their level powers is $N^{-z}=e^{-2ic}$. This calculation uses the actual periods, including $mN$ for the lifted character.

At either height, choose a finite set $S$ of indices and complex weights $w_k$. Replace numerator and denominator by weighted sums of their respective coefficients, using the same $S$ and $w_k$ for both and requiring the denominator to be nonzero. Allow a fresh choice of weights, indices and side of the functional equation at the second height.

## Where the factors enter

At direct indices coprime to $N$, the lifted coefficient is exactly $\chi(k)$. On the reflected side the exact transform is
$$
\widehat\eta(k)=\chi(N)\widehat\chi(k)c_N(k),\qquad
c_N(k)=(1-p\mathbf1_{p\mid k})(1-q\mathbf1_{q\mid k}).
$$
Indeed, the map $(a,b)\mapsto Na+mb$ from the two residue rings to the ring modulo $mN$ is a bijection. The exponential splits into the two Fourier kernels, and the lifted character contributes $\chi(N)\chi(a)$ times the principal mask at $b$. The [principal transform](../PrimeFactors/FourierAccess.lean) gives $c_N$. At unit indices $c_N(k)=1$ and $\chi(N)=-1$.

Consequently, using only unit indices makes the matched direct ratio $1$ and the matched reflected ratio $-e^{-2ic}$ after including the level power. Their rotated imaginary parts are identical, so both estimators give $\sin(c)/2$. Any real affine combination of the two ratios gives the same answer.

## A public error floor

Let $E$ be the larger absolute error at heights $t$ and $2t$. Writing $a=\sin c$ and $b=\sin u$ gives
$$
|b-a/2|\le E,\quad |2b\cos u-a\cos c|\le E,\quad |a(\cos u-\cos c)|\le3E.
$$
Multiply this identity by $a$ and use the triangle inequality.
$$
\tfrac34 a^2=(\cos u-\cos c)(\cos u+\cos c)+(b-a/2)(b+a/2).
$$
This gives $|\sin c|^3\le10E$. For the first pair and any $2^{2047}\le N<2^{2048}$, $0.21\le226\pi-\log(N)/2\le\pi/2$. Therefore $|\sin c|\ge1/5$ and $E\ge1/1250$. No distributional or zero-location assumption enters.

For two 1,024-bit factors the first exceptional index in an ascending positive scan is at least $2^{1023}$. For arbitrary supports in $1,\ldots,N-1$, Lean proves that attaining the required accuracy forces at least one selected index $k\ge\min(p,q)$ with $1<\gcd(k,N)<N$. A multiple of $N$ lies outside that range and has $c_N(k)=\varphi(N)$. This result puts no lower bound on methods using different weights at different levels, extra correction terms, or other ways to aggregate whole blocks.

## What if we compute the denominator separately?

Let $D$ be a nonzero independent denominator on the chosen side of the functional equation. Let $A$ be the sum of the **base** coefficients using the same weights and indices as the proposed numerator. Assume $|A-D|\le |D|/1024$ at each height. On indices coprime to $N$, the numerator is exactly $A$ on the direct side or $-A$ on the reflected side. Consequently, replacing $A$ in the denominator by $D$ changes the rotated ratio by at most $1/1024$ in complex modulus. The normalized reading shifts by at most $1/2048$.

The larger of the two remaining errors is at least $1/1250-1/2048>1/524288$. Thus the obstruction also applies with an exact denominator whenever the proposed weights approximate its own base series this closely. The argument does not assert such an approximation for any particular cutoff.

## Small checks

For the character modulo four, a [finite-transform control](../experiments/signed_euler_cost.py) constructs the full public mask and evaluates selected coefficients directly. The factors recovered during that scan serve to verify the predicted Fourier values and exact target readings. Counts include the zero index.

| $N$ | First mismatch | Gcd tests | Fourier terms | Larger error at heights 1 and 2 |
| ---: | ---: | ---: | ---: | ---: |
| 35 | 5 | 140 | 840 | 0.531185 |
| 8,611 | 79 | 34,444 | 275,552 | 0.494369 |
| 39,407 | 157 | 157,628 | 1,261,024 | 0.909964 |

The [Lean proof](../PrimeFactors/SignedEulerCost.lean) contains the functional equation, error bounds and gcd conclusion. The shorter GRH proof’s [`New.sum_lambdaKResidueClass_mul_posPart`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean#L38-L42) expresses a smoothed prime sum as a main term plus a remainder. Its explicit cutoff weight motivated asking whether a different choice of finite weights could recover the signed readings. The exact conclusion here concerns linear sums of character or reflected coefficients matched across two levels. It does not apply to every analytic approximation.
