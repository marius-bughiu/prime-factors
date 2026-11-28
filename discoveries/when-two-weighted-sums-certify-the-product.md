# When two weighted sums certify the exact product

For $N=125,102,401$, one of 32 prespecified ratio intervals gives weighted sums $z=7x+6y$ and $w=x+y$. The scan derives the bounds $144998\le z\le145048$ and $22393\le w\le22408$ from the product and that interval. Every integral pair reconstructed inside this rectangle has product between **125,051,920 and 125,164,800**. Only one integer in that range is congruent to $N$ modulo 65,537. A modular lift at $(z,w)=(145013,22402)$ therefore gives the exact factors $10,601$ and $11,801$. The scan tries all 32 intervals and receives no indication of which contains the factors. [Kernel-checked rectangle and witness](../PrimeFactors/QuotientStripRectangleExtrema.lean) · [Per-input data](../benchmarks/quotient-strip-neighbor-certificate.json)

## The certificate

Choose weights with $\Delta=av-bu=\pm1$ and take the two sums $z=ax+by$, $w=ux+vy$. The integer inverse is $x=\Delta(vz-bw)$ and $y=\Delta(aw-uz)$. Thus $F(z,w)=(vz-bw)(aw-uz)$ is the product. Let $k=ab$ and $s=av+bu$. The identity

$$4kF(z,w)=z^2-(2kw-sz)^2$$

transfers a modular square root into a product residue, provided the modulus is coprime to $4k$. When the entire rectangle satisfies $N-M<F(z,w)<N+M$, every proposed pair whose product agrees with $N$ modulo $M$ has product exactly $N$. The bounds are strict because equality permits the neighboring multiples. A result still needs a modular lift and a proper factor in the queried interval. [Inverse, modular implication and exactness proof](../PrimeFactors/QuotientStripNeighborCertificate.lean)

One bound takes the largest and smallest possible squared gap across the rectangle. A sharper bound uses dependence between the gap and the sum. With one sum fixed, $F$ is concave in the other, so its minimum over the rectangle is attained at a corner. For its upper bound, any point of positive product with positive sums can move along the same ray until one of the sums reaches its upper endpoint. Scaling the two sums by $t\ge1$ scales $F$ by $t^2$. It is enough to bound two outer edges. The largest value on each edge follows by clipping the vertex of its quadratic to the edge interval. This tighter calculation certifies the opening example at modulus 65,537 alone. [Corner and upper-edge proofs](../PrimeFactors/QuotientStripRectangleExtrema.lean)

Both prime factors are odd. Checking the parities of the two traces forces both reconstructed coordinates to be odd, which also checks the product modulo two. A small table can instead check the two traces against the four odd units modulo eight. Combining the local check with an odd auxiliary prime $P$ allows $M=2P$ or $8P$ in the same strict product bound. The comparable one-sum calculation tests the same local residues. [Parity and composition of congruences](../PrimeFactors/QuotientStripNeighborCertificate.lean) · [Exact comparisons](../experiments/quotient_strip_neighbor_certificate.py)

## What changed on 40 products

The cohort comprises 40 synthetic semiprimes of 24–27 bits selected with a fixed seed. Each scan receives only $N$ and the balanced-prime promise. All 32 bins are searched for each input. Of the 1,280 bins, 1,259 have a nonempty first-sum interval. Forty contain a genuine in-range lift. The replay checks every rectangle lift and both signs against direct integer enumeration. [Selection, signed gaps and validation](../benchmarks/quotient-strip-neighbor-certificate.json)

| Auxiliary modulus and extra check | Final rectangle product probes | One-sum CRT gap-square probes | CRT with the second-sum bound | Boxes certified among the 40 containing the true factors |
|---|---:|---:|---:|---:|
| 1,021 alone | 96 | 65 | 64 | 2 of 40 |
| 1,021 and parity | 65 | 51 | 50 | 5 of 40 |
| 1,021 and modulo eight | 43 | 43 | 42 | 17 of 40 |
| 65,537 alone | 40 | 40 | 40 | 37 of 40 |
| 65,537 and parity | 40 | 40 | 40 | 40 of 40 |

With 65,537 alone the simpler independent gap bound certified 35 occupied boxes. The stronger bound raised that to 37, using 5,036 corner products and 2,289 edge maxima across the batch. The prime square table cost 32,769 modular squarings at 65,537, versus 511 at 1,021. At 1,021, with the modulo-eight check, adding the second trace to the matched CRT calculation saved **one** final gap-square probe. These operation counts establish the certificate's scope and its cost on small inputs. A general runtime gain remains open. [Operation counts, all three readers](../benchmarks/quotient-strip-neighbor-certificate.json)

For $102,234,593$ the single-sum candidate at $z=49,543$ implies $w=20,598$, above the second interval's maximum of 20,596. Its reconstructed product exceeds $N$ by exactly $24\cdot1021$. This exemplifies why finding a modular solution alone is insufficient. [Checked false lift](../PrimeFactors/QuotientStripNeighborCertificate.lean)
