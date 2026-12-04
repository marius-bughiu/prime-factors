# What the low product bits reveal about sparse complements

A prime can have hundreds of set bits and still sit a short binary description below a power of two. Suppose the unknown factors of a product are odd, have the same bit width $h$, and can be written as $p=2^h-x$ and $q=2^h-y$. Then the last $h$ product bits are the last $h$ bits of $xy$. The product itself supplies $h$ under the equal-width assumption.

## Locating the missing bits

Write $P=N\bmod 2^h$. Let $c$ be the number of set bits in $P$. If the two complements have at most $T$ pairs of set bits between them, the raw multiplication starts with at most $T$ binary powers. Adding two equal powers moves a bit up by one and reduces the number of powers by one. A raw bit that ends at a visible set bit can have moved up by at most $D=T-c$ positions.

A raw bit that crosses the cutoff consumes an extra unit of this budget because at least one final bit is outside the visible prefix. Thus every set bit $a$ of either complement obeys one of two conditions.

- Some visible set bit $b$ satisfies $a\le b\le a+D$.
- The bit lies strictly within $D$ positions of the cutoff, so $h<a+D$.

Both odd complements have a set bit at position zero, which is why the pairwise rule also restricts their individual bits. Altogether at most $c(D+1)+\max(D-1,0)$ positions survive, including position zero. If $c>T$, the assumed weights are impossible. The cutoff exception is necessary. For $x=y=3$ and $h=3$, $xy=9$ leaves only the lowest bit visible. A raw position at one can still cross the cutoff. [Lean carry and cutoff proof](../PrimeFactors/TruncatedBinaryCarryPositions.lean)

For $56{,}792{,}347=7{,}159\times7{,}933$, the width is 13 and the two complements are $1+2^3+2^{10}$ and $1+2+2^8$. Its low word is 5,403 with seven set bits. The nine-term rule excludes position five from both complements. The benchmark separately certifies both primes. This small example illustrates the constraint. Testing whole candidate divisors still costs work.

## An entire class of 1,024-bit candidates is composite

Suppose $h=2^m\ge4$ and $p=2^h-1-2^i-2^j$ is an $h$-bit integer with $0<i<j<h$. Write $j-i=2^t u$ with $u$ odd. Then $F=2^{2^t}+1$ divides $2^h-1$, and it divides $2^i(1+2^{j-i})$. Consequently $F$ divides $p$. Also $1<F<p$. This supplies a proper divisor even when $F$ is composite. At width 13 the argument does not apply, as the example above shows. [Lean divisor and classification](../PrimeFactors/ThreeBitComplementObstruction.lean)

At width 1,024 a one-bit complement would give $2^{1024}-1$, which is also composite. Therefore any prime of that width with at most three complement bits has gap exactly $1+2^i$, for $1\le i\le1022$. This leaves 1,022 candidate integers. For a uniformly chosen sorted pair of distinct 1,024-bit primes conditioned on a 2,048-bit product, fewer than one pair in $2^{997}$ has even one factor of this form. With at most four complement bits allowed on each side, the fraction is below $2^{-1967}$. These bounds count eligible prime pairs. Runtime and the fraction of all possible products are different quantities. [Population proof](../PrimeFactors/SparseComplementPopulation.lean)
