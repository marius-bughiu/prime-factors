# Why one sharp Jacobi prefix has a large absolute Fourier tail

For a 2,048-bit product N of two distinct odd primes, consider the signed Jacobi sum through ⌊N/8⌋. Expand this one sharp interval in its ordinary discrete Fourier series. We can choose whichever frequencies to keep and add each pair of conjugate terms exactly before estimating the rest. If the certificate rounds the sum by bounding the omitted pairs by their absolute magnitudes, **it must retain more than a fraction 1−2^−507 of all unit pairs**. For eligible products the parity of this sum gives a quadratic-residue decision. [Full-width fraction](../PrimeFactors/RationalPairedJacobiTail.lean) · [First-eighth square criterion](what-the-first-eighth-of-a-character-sum-reads.md)

For a small example, take N=697 and ⌊N/8⌋=87. If each discarded frequency is charged individually, the certificate must retain at least 505 out of 640 unit frequencies. A direct scan of this example takes 87 Jacobi evaluations. [Single-endpoint theorem and checked 697 bound](../PrimeFactors/SharpJacobiAbsoluteTail.lean)

More generally let N=pq for distinct odd primes, let L be the interval length including position zero, and let m count omitted unit frequencies. Whenever L is coprime to N, an absolute tail below one half requires

$$
m^2 < N\sqrt N.
$$

The zero position has Jacobi symbol zero; including it makes the interval [0,L) encode the inclusive sum through L−1. For a proper rational endpoint floor(jN/d), with 0<j<d, gcd(d,N)=1 and d smaller than both primes, both floor(jN/d) and L=floor(jN/d)+1 are coprime to N. A common prime divisor would divide the nonzero difference between a multiple of d and jN, whose absolute value is less than d. [Endpoint unit proof](../PrimeFactors/SharpJacobiAbsoluteTail.lean) · [Offset identity](../PrimeFactors/RationalPrefixOffsetParity.lean)

## What forces so many terms to remain

Write r(x) for the distance of a residue to zero on the N-cycle. The Jacobi Fourier coefficient has magnitude √N on every unit. The geometric sum for the sharp interval has magnitude at least 2r(Lk)/N at frequency k. Its numerator is the chord length of Lk and its denominator is at most two. After inverse-transform normalization the omitted term costs at least 2r(Lk)/(N√N) in the absolute tail. [Jacobi spectrum](../PrimeFactors/JacobiPrefixFourierBudget.lean) · [Interval and chord proofs](../PrimeFactors/BoxSmoothedJacobiPrefix.lean)

Multiplication by L permutes the residues. Among the m omitted units, at most two have any particular positive radius. To see the resulting cost, compare every ordered pair of omitted sites by radius. At least half the m² comparisons are weakly increasing. A site at radius r has at most 2r predecessors, including itself. Hence 4Σr≥m². Combining this with the per-term lower bound gives the stated constraint. Since √697<26.5 and 136²>697·26.5, at most 135 terms can be omitted in the example. [Rank and rounding proof](../PrimeFactors/SharpJacobiAbsoluteTail.lean)

## Allowing conjugate frequencies to cancel first

For a real signed sum, the contributions at k and −k are complex conjugates. One can add those two terms before taking an absolute value. Now m counts omitted pairs, one representative per pair. If both L and 2(L−1) are coprime to N, the corresponding half-unit certificate still forces

$$
m^3 < 16 N^2\sqrt N.
$$

Reflection of the sharp interval supplies a phase at (L−1)k. The Jacobi transform is either even or odd, so pairing adds the factor |1+z| or |1−z| for a unit complex number z. Each is at least |1−z²|/2. This gives a second radius, r(2(L−1)k), alongside r(Lk). At each radius map, at most two sites can take a given nonzero value. At least half the omitted sites consequently have both radii at least m/8, which gives the cubic bound. Thus even after exact cancellation within each pair, the number of omitted unit pairs grows at most on the order of N^(5/6). [Paired-frequency theorem](../PrimeFactors/PairedSharpJacobiTail.lean)

## At the first-eighth endpoint

For every product of two distinct odd primes, set L=⌊N/8⌋+1. At this specific length the conjugate-pair bound strengthens to

$$
m^2 < 16N\sqrt N.
$$

For a 2,048-bit N this allows fewer than 2^1538 omitted unit pairs. There are φ(N)/2 such pairs, so the discarded fraction must be **smaller than 2^−507**. This applies to every such product in the stated width. The proof uses the public first-eighth endpoint and requires no congruence assumption on either prime. [First-eighth theorem and full-width fraction](../PrimeFactors/RationalPairedJacobiTail.lean)

To see what changes, write 8L=N+r with r one of 1, 3, 5 or 7. Let z be the unit complex phase at frequency k, and set u=z^L and v=z^(L−1). Then z v=u and u^(8−r) v^r=1. The sharp interval supplies |1−u|/|1−z|. Pairing supplies either |1−v| or |1+v|. In the minus case the triangle inequality gives |1−z|≤|1−u|+|1−v|. In the plus case odd r gives u^(8−r)(−v)^r=−1. A telescoping product along the unit circle bounds the distance 2 between 1 and −1 by (8−r)|1−u|+r|1+v|. Since |1−z|≤2, either sign bounds the normalized product of chords from below by one eighth of the smaller numerator chord. [Phase and single-frequency inequalities](../PrimeFactors/RationalPairedJacobiTail.lean)

The two chord bounds now give a single smaller cyclic radius at 2Lk and 2(L−1)k. For an integer dilation a, let g=gcd(a,N). Positive reduced residues of ak are multiples of g, each with at most g inverse images. Thus there are at most g⌊s/g⌋≤s sites with a positive reduced residue at most s. Including the other sign allows at most 2s sites. At the first-eighth cutoff, both dilation factors are nonzero modulo N and k is a unit, so neither radius vanishes. Applying the count to both radii bounds the number at height s or below by 4s and gives the quadratic result. The same proof works with 8 replaced by any d≥2 satisfying dL≡r modulo N with odd 1≤r≤d and both dilations nonzero. Its bound is m²<2dN√N. [Counting and general rational endpoint](../PrimeFactors/RationalPairedJacobiTail.lean)

These bounds count terms in a specific rounding certificate. A parity calculation from the product alone remains open. Signed cancellation across larger groups, or a structured evaluation of many terms at once, falls outside this counting model. Smoothing the interval and correcting its edges separately changes the coefficients and already gives a square-root-scale estimate for one endpoint. The earlier uniform bound addressed a single function approximating *all* signed prefixes. [Smoothing one endpoint](smoothing-one-jacobi-prefix-at-a-time.md) · [All-endpoint bound](why-a-short-fourier-series-cannot-round-every-jacobi-prefix.md)

For the chosen product 1,058,441 = 1,009 × 1,049 there are 528,192 unit-frequency conjugate pairs. The first-eighth bound permits at most 131,995 omitted pairs, so this absolute-error certificate must retain at least 396,197. The inclusive sum through position 132,305 can instead be evaluated directly. A midpoint search found these chosen factors in one test. [Checked example](../PrimeFactors/RationalPairedJacobiTail.lean)
