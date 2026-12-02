# What signed increments near a grid point can detect

For $N>1$ with $N\equiv1\pmod8$, one signed Jacobi increment near $jN/64$ can be read using a denominator that depends on the distance from that grid point. A window of radius $R$ only requires odd denominators up to $64R+63$, however large $N$ is. The complete window across all 64 grid positions gives exactly the individual Jacobi values $(N/\ell)$ for the odd primes $\ell\le64R+63$, once $N\bmod64$ is fixed. Each value may be $-1,0$ or $1$. [Evaluation and exact information theorem](../PrimeFactors/CenteredJacobiIncrements.lean)

Set $x=\lfloor jN/64\rfloor+t$, $r=jN\bmod64$, and $g=64t-r$. Then $64x=jN+g$. Multiplying a Jacobi numerator by 64 preserves its value at odd $N$. The signs of $-1$ and 2 at $N$ are both positive. Consequently, if $g\ne0$ and $u$ is the odd part of $|g|$, quadratic reciprocity gives

$$
\left(\frac{x}{N}\right)=\left(\frac{u}{N}\right)=\left(\frac{N\bmod u}{u}\right).
$$

A zero gap gives zero. At a positive integer $x$, this is exactly the difference between the inclusive signed prefixes at $x$ and $x-1$. Per term, the calculation needs the residue $N\bmod64$, the smaller residue $N\bmod u$, and a Jacobi calculation with denominator $u$. Computing the residue of a large input still requires reading that input. To recover a prefix value from a window of increments, one also needs a starting prefix value. [Proof and prefix convention](../PrimeFactors/CenteredJacobiIncrements.lean) · [Earlier absolute-distance identity](../PrimeFactors/DyadicJacobiPrefixDescent.lean) · [Earlier shifted parity result](../PrimeFactors/RationalPrefixOffsetParity.lean)

The converse explains exactly which finite information a whole window contains. For each odd prime $\ell\le64R+63$, choose the unique $0\le j<64$ with $jN\equiv\ell\pmod{64}$ and take $t=-\lfloor\ell/64\rfloor$. This $j$ is odd, $|t|\le R$, and the gap is $-\ell$. Hence even the 32 odd grid positions recover every one of these prime symbols. Multiplicativity reconstructs all window entries, including zeros. The theorem uses integer-valued increments. It also covers negative sample coordinates by periodicity of the Jacobi symbol. [Converse and reconstruction](../PrimeFactors/CenteredJacobiIncrements.lean)

A public period for the entire grid is $64\prod_{3\le\ell\le64R+63,\ \ell\ {\rm prime}}\ell$. Among periods divisible by 64 and valid for all $N>1$ equal to one modulo eight, this is the smallest. If such a candidate period $T$ omitted $\ell$, the inputs $\ell^2$ and $\ell^2+T$ would be congruent modulo $T$. Their readings at $\ell$ would differ because only the first input is divisible by $\ell$. This minimality statement uses the full input class, including squares and numbers with small prime divisors. [Public period and minimality](../PrimeFactors/CenteredJacobiIncrements.lean)

At radius one, these 30 odd-prime symbols suffice for all 192 observations. Two distinct-prime products give identical signed words across the whole grid.

| Product | Prime factors | Product modulo 256 | Factor sum modulo 8 |
| --- | --- | ---: | ---: |
| 1,648,730,393 | 36,571 × 45,083 | 25 | 6 |
| 1,541,708,057 | 37,441 × 41,177 | 25 | 2 |

Both products have 31 bits and all four primes have 16 bits. At $j=19$ their center increments equal $-1$ and their next increments equal $+1$. Lean checks all 30 prime comparisons and uses them to prove agreement for every $j$ at offsets $-1,0,1$. This gives a finite example in which the full local signed data and product byte leave the ordinary sum orientation ambiguous. [Checked products and signed observations](../PrimeFactors/CenteredJacobiIncrements.lean)
