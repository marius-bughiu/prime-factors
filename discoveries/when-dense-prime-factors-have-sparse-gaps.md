# When dense prime factors have sparse gaps

Each of the six 1,024-bit primes in these three constructed products has **1,021 set bits**. Their gaps below $2^{1024}$ each have only four. The [truncated carry theorem](what-the-low-product-bits-reveal-about-sparse-complements.md) therefore applies to the gaps even though direct sparse-factor search would miss the primes.

The search takes the product, infers the common factor width as half its bit length rounded up, and tries gap weights one through four. For each tested weight $w$ it allows up to $4w$ schoolbook bit pairs. It tests the resulting exponent tuples in increasing lexicographic order and accepts a divisor only after checking its companion has the required width and gap weight. The same rule is used for all four examples. Without the carry filter there are 177,911,294 odd gap words of these weights at width 1,024. The table counts the actual divisions up to the first split. [Inputs, decimal prime factors and measurements](../benchmarks/sparse-complement-positions.json)

| Constructed product | Divisions | First common-remainder sum | Sum from the low bits alone | Only try visible gap positions |
| --- | ---: | --- | --- | --- |
| 198 bits | 41 | Misses by 37,815,870,448,763,838,618,470 strides | Misses | Misses |
| 2,048 bits, high exponents | 18,300 | Splits | Splits | Splits |
| 2,048 bits, mixed exponents | 9,314 | Misses by 263,173 strides | Misses | Splits |
| 2,048 bits, hidden position 557 | 13,328 | Misses by 4,100 strides | Misses | Misses |

The first comparator takes $M$ equal to the largest power of two dividing $N-1$. It tries the first sum at least $2\sqrt N$ congruent to $-N-1$ modulo $M^2$. The second tries $2^{h+1}-1-(N\bmod 2^h)$. Each comparator checks whether the discriminant of its proposed sum is a square. The visible-only heuristic tries exactly the set positions of the low word as possible nonzero exponents in the gaps. A carry can erase a true position.

The hidden-position example illustrates why the carry allowance matters. The two gaps are $1+2^{496}+2^{557}+2^{650}$ and $1+2^{524}+2^{557}+2^{1015}$. Both contain position 557. The two copies carry to 558, so neither true gap appears in the visible-only search. Ordinary Fermat search would require a 1,004-bit count of midpoint tests on this product. All three full-width products were deliberately constructed and are pairwise coprime. The four-bit gap assumption holds on fewer than one in $2^{1967}$ of the repository's eligible random prime pairs. [Exact population bound](../PrimeFactors/SparseComplementPopulation.lean)

## Verifying that the discovered divisors are prime

A short trace certificate avoids trial-dividing these large factors. Start with a residue $s$ modulo the candidate $n$ and repeatedly replace it by $s^2-2\bmod n$. If the $k$th iterate equals $-2$, every odd prime divisor $\ell$ of $n$ has $2^{k+1}$ dividing either $\ell-1$ or $\ell+1$. Thus an odd $n>1$ below $(2^{k+1}-1)^2$ is prime. At $n=9$ the target can be reached precisely at the forbidden size boundary. This is a Lucasian primality argument. [Lean checker](../PrimeFactors/TracePrimeCertificate.lean) · [Riesel's classical criteria](https://doi.org/10.1090/S0025-5718-1969-0262163-1)

Two of the full-width primes need a larger witnessed order than the power of two available from $n+1$. For a supplied auxiliary prime $r$, let $t$ be the trace after $k$ doublings and write $V_r(t)$ for the trace raised to degree $r$. Requiring $V_r(t)\equiv-2\pmod n$ and $\gcd(t^2-4,n)=1$ forces the **same** lifted unit at each prime divisor to have order $r2^{k+1}$. The size bound then uses $r2^{k+1}-1$. At $57=3\cdot19$ the trace equation passes while the gcd equals three. The two full-width mixed certificates use $r=2^{31}-1$, whose primality the kernel also verifies. [Lean mixed-order proof](../PrimeFactors/MixedTracePrimeCertificate.lean)

The reproducible experiment generates witnesses from the factors it actually discovers. Its four proof artifacts each verify the whole factorization, including primality. The trace work certifies a proposed answer. The carry restriction supplies the search rule. [Receipt generator](../experiments/sparse_complement_receipt.py)
