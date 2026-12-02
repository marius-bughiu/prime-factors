# What a shifted Jacobi-prefix covariance can add

For a product $N=pq$ of distinct odd primes, the covariances of the signed Jacobi prefix at all lags near half its period share a single unknown value. If both primes have 1,024 bits, this holds on a contiguous block of $2^{1023}$ lags. Subtracting two measurements anywhere in that block gives a quantity computable from $N$ and the two lags alone. At short lags a different scalar survives, the totient $\varphi(N)=(p-1)(q-1)$. [All-lag and midpoint theorems](../PrimeFactors/JacobiPrefixLagCovariance.lean)

## Exact expression at any lag

Let $S(x)$ be the sum of the signed Jacobi values from 0 through $x$, using cyclic endpoint indices modulo $N$. Write $C(h)$ for the mean over $x$ of $(S(x+h)-\bar S)(S(x)-\bar S)$. Its value at zero is the variance $V$. For any lag $h$ and period $m>0$, set $r=h\bmod m$ and $P_m(h)=r(m-r)$. The full sum of squared prefix changes is

$$
E(h)=\sum_{x\bmod N}(S(x+h)-S(x))^2
    =2N\,[V-C(h)]
    =P_N(h)-P_p(h)-P_q(h).
$$

The first equality with the covariance follows by expanding the square and shifting the index. For the arithmetic equality, expand the prefix change as a window of $h$ consecutive symbols. At displacement $u$, the sum of the products of two Jacobi symbols is $(p\,1_{p\mid u}-1)(q\,1_{q\mid u}-1)$. Pairs in the window contribute with triangular weights. For each of the periods $m=N,p,q$, summing $m\,1_{m\mid u}-1$ against those weights gives $P_m(h)$, including when the window is longer than a full period. The formula evaluates the total from three remainders if the primes are supplied. Only the remainder modulo $N$ is immediately available from the public product. [Exact shifted moments](../PrimeFactors/JacobiPrefixLagCovariance.lean) · [Jacobi autocorrelation](../PrimeFactors/JacobiPrefixFourierBudget.lean) · [Window-moment identity](../PrimeFactors/FilterSwapPhaseMoment.lean)

## The neighborhoods of zero and half a period

For $0\le h\le\min(p,q)$, the formula reduces to $E(h)=h(\varphi(N)+h-1)$. Thus a supplied exact nonzero short-lag increment energy gives the totient. Conversely, knowing the totient gives every one of these energies. Already at lag one, a direct computation counts all nonzero Jacobi symbols in a full period. [Short-lag theorem](../PrimeFactors/JacobiPrefixLagCovariance.lean)

At the opposite side of the period, put $L=(N-1)/2$. For $j\ge0$ with $2j+1<\min(p,q)$,

$$
C(L-j)=C(L+1+j)=-\frac V2-\frac{j(j+1)}{2N}.
$$

Indeed, write $k=2j+1$. Each midpoint lag is $(N-k)/2$ or $(N+k)/2$. Modulo any of $m=N,p,q$, its representative is $(m-k)/2$ or $(m+k)/2$, since $N/m$ is odd. Hence $4P_m(h)=m^2-k^2$. The known relation $12NV=(p^2-1)(q^2-1)$ gives the displayed covariance. Both central lags have value exactly $-V/2$. If the two primes are at least $2^{1023}$, the two positions for each $0\le j<2^{1022}$ fill the stated block of $2^{1023}$ consecutive lags. An absolute reading there is still as informative as a reading of $V$ at the corresponding precision. The extra readings cannot supply a second independent exact statistic in that block. [Midpoint formula and full-width specialization](../PrimeFactors/JacobiPrefixLagCovariance.lean) · [Ordinary variance](../PrimeFactors/JacobiPrefixVariance.lean)

## A difference that costs just one gcd

For each lag $u$ that is nonzero modulo $N$, let $g=\gcd(u,N)$. The centered second difference satisfies

$$
N[C(u+1)-2C(u)+C(u-1)]=
\begin{cases}
-1 & g=1,\\
g-1 & g>1.
\end{cases}
$$

This difference costs one gcd to evaluate directly. Whenever it changes from the value at a coprime lag, that gcd itself is already a proper factor. The easy evaluation of the differences gives no cheap evaluation of an absolute covariance. [Public curvature theorem](../PrimeFactors/JacobiPrefixLagCovariance.lean)

For $77=7\cdot11$, the squared-increment sums at lags 3, 36, 38, 39 and 41 are 186, 1446, 1440, 1440 and 1446. The variance is $480/77$. The corresponding midpoint covariances are $-243/77$ at 36 and 41 and $-240/77$ at 38 and 39. The scaled second differences at lags 3, 7 and 11 are $-1,6,10$. [Checked arithmetic control](../PrimeFactors/JacobiPrefixLagCovariance.lean)

## A first difference at one third can carry a sum or a gap

Write $D(h)=E(h+1)-E(h)=-2N[C(h+1)-C(h)]$. For primes $p,q>3$, take $h=\lfloor N/3\rfloor$. The public residue $N\bmod3$ tells which quantity a supplied exact slope gives.

| Public residue | Quantity obtained |
| --- | --- |
| $N\equiv1\pmod3$ | $\lvert 3D(h)-(N+1)\rvert=p+q$ |
| $N\equiv2\pmod3$ | $\lvert 3D(h)-(N-1)\rvert=\lvert p-q\rvert$ |

The absolute values remove the remaining choice of the individual prime endings. For example, $N=91,55,77$ all give $D(\lfloor N/3\rfloor)=24$. The first two products give sums 20 and 16. The third gives gap 4. Direct squared-increment totals at the two adjacent lags are 1784 and 1808, 632 and 656, and 1264 and 1288 respectively. These classroom products were chosen to cover the three residue patterns. [One-third readout and checks](../PrimeFactors/JacobiRationalLagSlopes.lean)

More generally let $d>0$, $j\ge0$, and $h=\lfloor jN/d\rfloor$. Then

$$
dD(h)=[d-2(j\bmod d)]N+
      [2(jq\bmod d)-d]p+
      [2(jp\bmod d)-d]q+d-2(jN\bmod d).
$$

For example, the carry that comes from the period $p$ satisfies $d(h\bmod p)=p(jq\bmod d)-(jN\bmod d)$. Substituting these identities in the three periodic quadratics gives the formula. Its factor-dependent coefficients at a general denominator need information about the prime endings. [Rational-lag theorem](../PrimeFactors/JacobiRationalLagSlopes.lean)

The one-third signal has an exact accounting from the public second differences. For any $0\le h<N$,

$$
D(h)=\varphi(N)+2h-2\sum_{\substack{1\le u\le h\\ \gcd(u,N)>1}}\gcd(u,N).
$$

All slopes follow from the same initial value $D(0)=\varphi(N)$ and the subsequent gcd events. At one third, literal summation tests $\lfloor N/3\rfloor$ indices and still requires the initial totient. Conversely, an individual nonunit encountered in that sum already gives a proper divisor. A direct evaluation using complete prefix data visits $N$ origins. These operation counts describe the displayed methods. Finding a cheaper evaluation of a supplied-precision absolute slope remains open. [Cumulative-gcd theorem](../PrimeFactors/JacobiRationalLagSlopes.lean)
