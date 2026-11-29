# Reading the factor sum from two modular divisor prefixes

If $N=pq$ for distinct 1,024-bit primes, two exact residues of at most **1,019 bits each** suffice to recover $p$ and $q$. Each residue describes a sum over many integers. The product and those two readings determine the factors by modular arithmetic and a square root. Computing the readings from the product remains the expensive step. [Lean reconstruction](../PrimeFactors/ModularDivisorPrefix.lean) · [Modular evaluator](../experiments/modular_divisor_prefix.py)

## What the two readings contain

Let $P(D)=\sum_{n=2}^D (\sigma(n)-n-1)$, where $\sigma(n)$ is the sum of the positive divisors of $n$. The difference $P(N)-P(N-1)$ leaves only the proper divisors of $N$ other than 1. For distinct primes these divisors are $p$ and $q$. Take the odd modulus $m=2^{1019}-1$ and supply

$$
b=P(N-1)\bmod m,\qquad u=P(N)\bmod m.
$$

Then $(u-b)\bmod m$ gives $s=p+q$ modulo $m$. The odd product provides a second congruence for free, $s\equiv N+1\pmod4$, since $(p-1)(q-1)$ is divisible by four. Together the two congruences specify $s$ modulo $4m$. [Integer prefixes and the jump](../PrimeFactors/ModularDivisorPrefix.lean) · [Product congruence](../PrimeFactors/SumIntervalExclusion.lean)

## Choosing the right integer

Put $H=\lfloor\sqrt N\rfloor$ and $L=2^{1023}$. If $L\le p<q<2L$, Lean proves

$$
2H\le s,\qquad 5s<10(H+1)+L.
$$

For the upper bound, write $g=q-p$. Since $g<L\le p$, expanding the square gives $(10p+4g)^2\le100pq$. Hence $10p+4g<10(H+1)$, and adding $g$ gives the claimed bound for $5s$. The interval has width below $4m$. Compute the least nonnegative offset $d$ satisfying $d\equiv N+1-2H\pmod4$ and $d\equiv u-b-2H\pmod m$. The true offset $s-2H$ is in $[0,4m)$, so $s=2H+d$. The two factors are $(s\pm\sqrt{s^2-4N})/2$. [Public interval and executable decoder](../PrimeFactors/ModularDivisorPrefix.lean)

## Two examples where the subtraction wraps

At $N=323$, the exact prefixes $P(322)=33{,}087$ and $P(323)=33{,}123$ give residues 12 and 3 modulo 15. Subtraction gives $3-12\equiv6\pmod{15}$. The offset from $2H=34$ is 2, giving the sum 36 and factors 17 and 19. Lean checks the original prefix values, both residues and the recovered factors. [Checked example](../PrimeFactors/ModularDivisorPrefix.lean)

At $N=32{,}881$, the two residues are 5 and 2 modulo 7. The public sum interval is $[362,389]$. The integers in it congruent to $2-5\equiv4\pmod7$ are 368, 375, 382 and 389. Evenness leaves 368 and 382. The product gives $s\equiv2\pmod4$, selecting 382 and yielding 131 and 251. This was the first product in the exhaustive eight-bit census, sorted by product, with both subtraction wrap and at least two admissible even lifts modulo 7. [Census and exact prefix values](../benchmarks/modular-divisor-prefix.json)

## What exact residues save

A real approximation to $P(N)$ and an exact remainder of $P(N)$ are different inputs. For $N\ge2^{2047}$ the larger prefix exceeds $2^{4091}$. A uniform relative-error guarantee for independently rounding this prefix to its exact integer must be tighter than $2^{-4092}$ to ensure an absolute error below one half. The modular evaluator gets the remainder directly, reducing the accumulator after every row. An approximate real measurement alone supplies no such exact remainder. [Prefix magnitude](../PrimeFactors/VariableWheelCutoff.lean) · [Arithmetic used for each modular row](../experiments/modular_divisor_prefix.py)

The census covers all **148** 16-bit products of two distinct eight-bit primes. All 148 were recovered modulo 7. In 62 cases the upper residue was smaller than the lower. Every case had multiple even lifts before using the product modulo four. Reduced accumulators used at most three bits, intermediate products six bits and accumulator updates five bits. The independent check computed ordinary prefixes requiring up to 31 bits. [Recorded counts](../benchmarks/modular-divisor-prefix.json) · [Replay tests](../tests/test_modular_divisor_prefix.py)

Across both prefixes, the evaluator used 60,120 row divisions and 120,240 modular products for the whole census. The balanced trial search used 1,442 remainder tests on the same inputs. The accumulator bound concerns one scalar. The evaluator still stores the product, row index and quotient, with sizes determined by the input. At full size the upper prefix alone visits at least $2^{1023}-1$ rows. Its only changed quotient endpoint in the adjacent difference occurs at the smaller prime. The measurements reduce the number of output bits required while leaving this row search in place. [Folded evaluator costs](../benchmarks/modular-divisor-prefix.json) · [Full-size row bound and changed endpoint](../PrimeFactors/VariableWheelCutoff.lean)

The subsequent grouped evaluator computes the same residues on blocks of rows. Its arithmetic count grows like the cube root of the cutoff up to logarithms. On measured cutoffs through 52 bits, the optimized scalar loop was faster. [Grouped method, independent holdout and timing comparison](grouping-rows-of-the-exact-divisor-prefix.md)

The modulus can also depend on the public product. Two readings of at most 1,017 bits each suffice across all distinct 1,024-bit prime pairs, and 1,016 bits suffice when the product is three modulo four. [Sharper interval and exact decoder](choosing-the-prefix-modulus-from-the-product.md)
