# Combining leading and trailing bits leaves at most three candidates

Suppose $N$ is a 2,048-bit product of two distinct 1,024-bit primes. Take the remainder $C=\binom{N-1}{2\lfloor\sqrt N\rfloor}\bmod N$, written as a 2,048-bit integer with leading zeros allowed. **Supply any combination of $a$ leading and $b$ trailing bits with $a+b=1{,}022$. At most three candidate integers remain for the larger prime.** This includes a reading of 511 bits from each end that leaves the entire middle 1,026 bits unknown. The result is conditional on obtaining those end bits. [Lean candidate bound](../PrimeFactors/PascalResidueMixed.lean)

## How to construct the list

The high bits place $C$ in a half-open interval $[z,z+W)$ where $W=2^{2048-a}$. The low bits specify the larger prime $q$ modulo the stride $d=2^{b+1}$. This follows by inverting a cubic congruence with odd slope. At most nine modular Newton updates suffice for these suffix widths. [Suffix inversion](../PrimeFactors/PascalResidueSuffix.lean)

The identity $q=\lfloor\sqrt{2C}\rfloor+3$ gives a public search interval. Its endpoints are $\lfloor\sqrt{2z}\rfloor+3$ and $\lfloor\sqrt{2(z+W-1)}\rfloor+3$. Intersect it with the known factor width and the part above $\sqrt N$. At most four values in the required residue class fit. A multiplication test then removes any $x$ for which

$$2zx\ \le\ x(x-1)(x-2)-2N\ <\ 2(z+W)x$$

fails. The true factor satisfies it because $2C=(q-1)(q-2)-2p$. At most three integers pass, even allowing composite candidates and candidates that do not divide $N$. Exact division of the public product checks them. The work after the observation is at most three roots for the interval bounds, nine modular updates, four multiplication tests and three divisions to check candidates. These counts exclude acquisition of the observed bits. [Public list construction](../experiments/pascal_residue_mixed.py)

## Why the list stays short

Put $H=2^{1023}$. The bit budget gives $W=4Hd$. Every eligible $x$ above the product square root satisfies $3x\ge4H$ because $x^2\ge N\ge2H^2$. If distinct positive integers $x<y$ both pass the multiplication test, subtracting the two inequalities after clearing their positive denominators gives

$$(y-x)(x+y-3)<2W.$$

Four surviving points on a stride-$d$ progression would give $y-x\ge3d$. Their span would violate the inequality. A similar argument for the looser square-root endpoints excludes five points before the multiplication test. This argument bounds the whole candidate list independently of the difficulty of testing divisibility. [Finite counting proof](../PrimeFactors/PascalResidueMixed.lean)

## Does the third candidate actually occur?

For $8{,}549=83\cdot103$, the two prime factors have seven bits. The remainder is $5{,}068$. Reading its leading four bits in the 14-bit word gives 4; reading its lowest bit gives 0. The search tests 95, 99 and 103. The last divides the product. Across 64 small prime pairs, all 351 divisions of the specified bit budget recovered the larger factor. In 41 cases the multiplication test retained three candidates. The small census computed each binomial before reducing it modulo the product. [Exact census](../experiments/pascal_residue_mixed.py)

We also replayed all 1,023 possible divisions of the bit budget on a previously certified 2,048-bit fixture. The refined list contained one candidate on 20 divisions, two on 87 and three on 916. With 511 bits from each end it retained three and the last divided the product. We selected this fixture after examining existing examples. Its known factors supplied the observation through the proved integer identity. The decoder received only the product, the widths and the end bits. **This replay measures decoding and demonstrates a three-candidate full-width example. It does not compute the observed bits from the product.** [Fixture and how it was selected](when-the-top-zero-split-residual-is-guaranteed.md) · [Reproducible mixed-bit experiment](../experiments/pascal_residue_mixed.py)
