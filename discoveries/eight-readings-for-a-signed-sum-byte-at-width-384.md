# Eight readings determine a signed sum byte on the width-384 grid

Eight parities and the public remainder $N\bmod768$ determine the signed factor sum modulo 256 when $N=pq\equiv1\pmod8$ and $p,q$ are distinct primes. Read the inclusive Jacobi-symbol sums through $\lfloor jN/384\rfloor$ at **$j=4,8,17,20,23,24,29,35$**. Choose the sign of $p+q$ that gives 2 modulo 8. The last reading reaches $35/384$ of the product, just $1/4224$ beyond one eleventh. [Lean decoder](../PrimeFactors/ThreeDyadicSignedByte.lean) · [Fixed-width census](../benchmarks/three-dyadic-signed-byte.json)

The earlier five-bit menu uses seven numerators, $4,8,15,17,20,24,35$. Those seven already give the signed sum modulo 128 because they include $24/384=1/16$. The general eight-bit upgrade then uses $3,6,15,30$ on this grid. Only 15 was already supplied, giving a ten-reading solution by composition. Each of the other three additions distinguishes a pair of genuine prime products that agree at the other nine sites. These pairs were selected for that property. [Seven-bit upgrade](../PrimeFactors/NinthPrefixSevenBits.lean) · [Eight-bit upgrade](../PrimeFactors/NinthPrefixEightBits.lean) · [Direct character-sum controls](../benchmarks/three-dyadic-signed-byte.json)

| Omitted numerator | Products agreeing on the other nine readings | Shared $N\bmod768$ | Possible signed sums modulo 256 |
|---:|---|---:|---|
| 3 | $23\cdot863$ and $239\cdot263$ | 649 | 138 and 10 |
| 6 | $11\cdot83$ and $227\cdot251$ | 145 | 162 and 34 |
| 30 | $103\cdot239$ and $23\cdot1471$ | 41 | 170 and 42 |

The eight-site solution drops the old numerator 15 and adds 23 and 29. To check it, Lean tabulates the difference between the oriented sum and the product, modulo 256. For a fixed product class modulo 384, this difference has at most four values. Each eight-bit observation selects one value, which the decoder adds to the public product byte. If $3\mid N$, then one prime is 3 and $N\bmod768$ alone gives the other prime modulo 256. [Kernel-checked table and the public branch](../PrimeFactors/ThreeDyadicSignedByte.lean)

## Which parts are sharp?

**Last endpoint.** At every numerator below 35 the readings can all agree, even with the full public remainder modulo 768 and with primes above any prescribed bound. For example, $79\cdot383=30257$ and $11\cdot307=3377$ both give remainder 305 modulo 768. Their first 34 readings have even parity, but their signed sums are 50 and 194 modulo 256. At numerator 35 the signed Jacobi sums are 30 and 13. [Arbitrarily large witnesses](../PrimeFactors/EleventhPrefixObstruction.lean) · [Specialization to the byte](../PrimeFactors/ThreeDyadicSignedByte.lean) · [Direct small witness](../benchmarks/three-dyadic-prefix-menus.json)

**Number of fixed readings.** The independent exhaustive census checks 8,320 unordered unit-residue pairs across 64 eligible product remainders modulo 768. For two rows with the same public remainder and different signed sums, form the set of sites where their readings differ. A successful fixed menu must meet every such set. The census checks all smaller menu sizes against 12,215 distinct sets and finds eight is the minimum among subsets of numerators 1 through 35. If all seven original numerators must remain, no single addition suffices. There are 53 successful two-site additions, including 5 and 6. The minimum concerns a fixed menu shared by all eligible products. [Search implementation](../experiments/three_dyadic_signed_byte.py) · [Receipt](../benchmarks/three-dyadic-signed-byte.json)

**Public precision.** The products $5\cdot13=65$ and $13\cdot389=5057$ both give remainder 65 modulo 384 and agree at all 383 proper grid numerators. Their signed bytes are 18 and 146, and their remainders modulo 768 are different. Lean checks that omitting the extra public bit can therefore leave two answers. [Public-bit proof](../PrimeFactors/ThreeDyadicSignedByte.lean)

The shared direct scan still visits $\lfloor35N/384\rfloor$ positions. For any 2,048-bit product this exceeds $2^{2043}$ positions, even though the decoder retains only eight measured parities. [Prior scan comparison](crossing-one-ninth-with-a-factor-of-three-in-the-grid.md)
