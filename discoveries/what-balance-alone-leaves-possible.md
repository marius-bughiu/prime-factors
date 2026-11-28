# What balance alone leaves possible

Can the product and a bound on the ratio of its factors rule out most first multipliers in Lehman’s search? Fix the product $N$ and allow its two factors to be positive real numbers with $x y=N$ and $x\le y\le2x$. **Every multiplier $k=ab$ within the search cap that has coprime positive weights $b\le a\le2b$ can be first.** For each fixed 2,048-bit product and its integer cube-root cap, **more than $2^{668}$ distinct multipliers** can individually be first in this model. Each wins throughout an explicit interval of possible factor ratios. The real factors can differ from one multiplier to the next. Integer factorization still has to identify the pair belonging to the input. [Centered realization in Lean](../PrimeFactors/QuotientStripRealFirst.lean) · [Earlier restriction on possible multipliers](which-multipliers-can-produce-the-first-square.md)

## Why a multiplier has room to win

Lehman’s window puts a bound on the difference $|ux-vy|$ between the weighted factors. Take $r$ as the largest multiplier searched and $w=r+1$. For a multiplier $h=uv$, the exact upper bound on the squared difference is $N(16hw+1)/(16hw^2)$. The corresponding real weighted sum is $ux+vy$. [Equivalence with the original trace window](../PrimeFactors/QuotientStripRealFirst.lean)

For the desired multiplier, set $c=\sqrt{N/k}$, $x=bc$ and $y=ac$. The weighted difference $ax-by$ vanishes. An earlier pair has difference $c(ub-va)$. Since $a,b$ are coprime, equality $ub=va$ would make $(u,v)$ a positive multiple of $(a,b)$ and give $uv\ge k$. Every earlier pair therefore misses by at least $c$, while its entire window allows a difference strictly smaller than $c$. This argument covers every earlier positive pair of weights, including pairs with a common factor. [Determinant and center proofs](../PrimeFactors/QuotientStripRealFirst.lean)

The center has a margin. With $\theta_0=a/b$, set

$$
E=\min\!\left(\frac{w-k}{4kw},\frac{1}{\sqrt{kw}}\right).
$$

Every balanced ratio $\theta$ strictly between $\theta_0/(1+E)$ and $\theta_0(1+E)$ works at this same $N$. The factors are $x=\sqrt{N/\theta}$ and $y=x\theta$. To see why the margin applies uniformly, put $t=\max(\theta/\theta_0,\theta_0/\theta)$. After exchanging the two sides when necessary, the rival’s squared difference in units of $c^2$ is $(m-nt)^2/t$, where $m,n$ are $ub,va$ in one order. They are distinct integers with $mn=kuv<k^2$. Only the case $m>n$ can move toward zero as $t$ increases, and then $n<k$. Thus the numerator’s magnitude stays at least $1-k(t-1)$. The first term in $E$ keeps that difference outside every earlier window. The second keeps the intended weights inside their own window. [Explicit interval theorem in Lean](../PrimeFactors/QuotientStripRealNeighborhood.lean)

## What changes at an integer label

For $N=299=13\cdot23$, multiplier 6 wins at real factor ratio $3/2$. Its integer search window is empty. The lower endpoint rounds up to 85 and the upper endpoint rounds down to 84. A different product illustrates the next hurdle. For $N=1{,}517=37\cdot41$, multiplier 6 has the integer label 191. It passes the parity test and is coprime to 6. Its discriminant is $191^2-24N=73$, between $8^2$ and $9^2$. Both examples use the integer cube root of the product as the cap. [Checked integer examples](../PrimeFactors/QuotientStripRealNeighborhood.lean)

In the second example one can recover real factors from the label itself. For any positive weights with $ab=k$ and a positive label $z$ with $D=z^2-4kN\ge0$, take $x=(z+\sqrt D)/(2a)$ and $y=(z-\sqrt D)/(2b)$. They satisfy $xy=N$ and $ax+by=z$. The signs can be exchanged. For $z=191$ the irrational square root prevents either choice from giving integer factors. Keeping the sum integral consequently has a different effect from keeping both factors integral. [Integer square and factor-pair connection](../PrimeFactors/QuotientStripGlobalSquare.lean)

## A consequence for primes when the product can vary

Fix one coprime pair with $1<a/b<2$ and allow the prime product to grow. For every sufficiently large prime $p$, the short-interval theorem of Baker, Harman and Pintz supplies a prime $q=(a/b)p+O(p^{0.525})$. Take $N=pq$ and $r=\lfloor N^{1/3}\rfloor$. The relative displacement of $q/p$ from $a/b$ is $O(p^{-0.475})$. For fixed $k$, the radius $E$ is eventually $1/\sqrt{kw}$, of order $p^{-1/3}$. The chosen ratio lies inside it, and $p<q<2p$. [Baker, Harman and Pintz, *The Difference Between Consecutive Primes, II*](https://doi.org/10.1112/plms/83.3.532)

Here $z=ap+bq$ is integral, has square discriminant $(ap-bq)^2$ and satisfies Lehman’s parity condition. Conversely, any earlier square at weight $h<k$ would give positive integers $A,B$ with $AB=hpq$ and $A+B$ in the earlier window. With $k$ fixed, that sum grows only on the order of $\sqrt N$, so both entries are smaller than $pq$ for sufficiently large $p$. The distinct primes $p,q$ must divide opposite entries. This gives an earlier allocation of these very same factors, which the interval theorem excludes. Thus each such **fixed** multiplier is first on infinitely many actual balanced semiprimes. This last deduction uses the published prime-interval theorem outside Lean. It gives no numerical threshold at 2,048 bits, frequency for random inputs, or way to choose the winning multiplier from an arbitrary product. [Integer pair from a square](../PrimeFactors/QuotientStripGlobalSquare.lean) · [Exact search window and parity](../PrimeFactors/QuotientStripMultiplierSupport.lean)
