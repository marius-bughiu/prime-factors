# How often two different cubic inputs have the same output

At a fixed eligible 2,048-bit product, two uniformly chosen **distinct** coefficient pairs have probability at most \(2^{-3071}\) of returning the same two cubic recurrence values. Choosing the product uniformly from the eligible population first lowers the probability below \(2^{-4077}\). Even \(2^{64}\) independent uniform input draws on that same random product have probability below \(2^{-3950}\) of exhibiting any such collision. The event here is a visible equality of both outputs at different inputs. These bounds concern that event specifically. [Fixed-product and population proofs](../PrimeFactors/CubicPowerCollisionPopulation.lean) · [Sampling proof](../PrimeFactors/CubicPowerCollisionSampling.lean)

## What changes between the local field and the product

Write \(N=pq\). At the prime \(p\), suppose \(q>3\) divides \(M=p^2+p+1\) and is coprime to \(p^2-1\). Put \(g=\gcd(3,p-1)\) and let \(H_p\) count ordered pairs of different inputs that give equal outputs modulo \(p\). The exact count simplifies to

\[
9H_p=(q-1)\bigl(3M-2g(q-1)\bigr).
\]

A target with \(v\) preimages contributes \(v(v-1)\) ordered collisions. There are \((M/q-g)/3\) surviving irreducible targets with \(q\) preimages each. The \(g\) triple-root targets each have \((q+2)/3\) preimages. Each other output has zero or one preimage. This also explains how a map can miss around one third of the local outputs and still make collisions hard to observe at the product. [Local moment proof](../PrimeFactors/CubicPowerCollision.lean) · [Preimage counts and published value-set formula](where-the-cubic-power-map-loses-a-third-of-the-plane.md)

Write \(H_q\) for the corresponding distinct-input count on the other field. For any two different primes the Chinese remainder theorem gives exactly
\[
H_N=(p^2+H_p)(q^2+H_q)-N^2.
\]
There are \(N^2(N^2-1)\) ordered pairs of distinct inputs modulo \(N\). If the \(q\) component permutes its coefficient pairs, \(H_q=0\) and \(H_N=q^2H_p\). Two distinct inputs must first agree in **both input coefficients** modulo \(q\) before a local collision modulo \(p\) can be visible at \(N\). The chance of meeting this first condition is \((p^2-1)/(N^2-1)\). Conditional on doing so, the chance of a visible collision is \(H_p/[p^2(p^2-1)]\). Independent draws with replacement agree in their \(q\) component with probability \(1/q^2\), and repeat the entire input with probability \(1/N^2\). [CRT count](../PrimeFactors/CubicPowerCollisionCRT.lean) · [Connection to the two public recurrences](../PrimeFactors/CubicPowerPermutationProduct.lean)

## The sampling population

Both primes have 1,024 bits, are distinct and in increasing order, and their product has 2,048 bits. Each eligible product gets equal weight. At most one local component can fail to permute, and the share of products where either component fails is less than \(2^{-1006}\). The local formula gives \(2H_p\le p^2(q-1)\). Combining this with \(N\ge2^{2047}\) and \(p\ge2^{1023}\) yields the fixed-product bound above in either orientation. For \(t\) independent uniform coefficient draws, each of the \(\binom t2\) pairs can contribute a genuine collision. The finite-word proof counts all completions at each pair of positions, allowing arbitrary repeats elsewhere. It requires no independence between the collision events. An observed collision certifies failure of injectivity. A short sequence of distinct outputs can also occur on an exceptional product. [Exceptional population proof](../PrimeFactors/CubicCyclotomicPartners.lean) · [Finite sampling proof](../PrimeFactors/CubicPowerCollisionSampling.lean)

The public calculation takes a coefficient pair modulo \(N\) and returns two values at index \(N\). Evaluating a batch costs one such map evaluation per input and requires comparing the outputs. The local counts use \(p,q\) to evaluate the frequency for one specified product. The population upper bound needs only the width and sampling assumptions. It gives no comparable guarantee for outputs inspected using other statistics or for specially chosen input pairs.

At \(N=77=7\cdot11\), the local distinct-input counts are 0 and 258. Enumerating all 5,929 input rows at the product gives exactly 12,642 ordered collisions, equal to \(49\cdot258\). At \(p=47,q=61\), the local count is 44,340 and the probability of a genuine collision for a uniformly chosen distinct pair at the product is \(3,695/1,513,107,566\), about 0.0002442%. At $61\cdot97=5{,}917$, the formula gives 114,912 local ordered collisions at 61 and 1,081,207,008 modulo the product. The independent checks evaluate the recurrence directly, group equal outputs, and remove self-pairs. The toy product 39 also checks the general CRT identity with two noninjective components. [Reproducible tests](../tests/test_cubic_power_collision.py)
