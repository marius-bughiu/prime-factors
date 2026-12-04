# When a quadratic sieve increases the table

On the balanced product $903{,}042{,}877{,}286{,}993$, one search row has just **11** possible integer table indices. Changing the row so the modulo-seven sieve can discard indices leaves **at least 625** after sieving. A specific row attains 625. These bounds cover every eligible row and every translation on one factor-remainder class at the stated coefficient limit. The comparison measures the stored indices for that class. [Exact survivor count in Lean](../PrimeFactors/SieveSlopeResidueCount.lean)

## Why the short row loses its sieve

Use the public remainder class $j=1\bmod m$, with $m=1547=7\cdot221$. A quadratic search row encodes coefficients $1\le a\le39$ and $t\equiv as\bmod m$, where $s=j^2/N\bmod m$. Here $s=1327=1+221\cdot6$. More generally, if $m=rM,\ s=1+Mc$, then
$$
 t=a+Mh,\qquad h\equiv ac\pmod r.
$$
When $c$ is invertible modulo $r$, any row with $r\nmid a$ has $|t|\ge M-K$ for $1\le a\le K<M$. On this class the shortest row has $(a,t)=(7,7)$. Its index polynomial is linear and takes every value modulo seven. The best row that can discard residues has $(a,t)=(36,-185)$. [General bound and exact minimum](../PrimeFactors/DegenerateSieveSlope.lean)

For a possible factor $P$, the label is $(aP+tN/P+B)/m^2$, with $B$ fixed by the row. The first and last candidates on this class are 21,249,593 and 30,050,476. Their label difference is independent of $B$. Lean proves a minimum width of about 1094.50 for usable rows. For the minimizing row the label is monotone across the interval, so both endpoints give its entire range. [Endpoint and monotonicity proofs](../PrimeFactors/SieveSlopeWindow.lean)

| Row | Integer label interval for one lift | Accepted residues mod 7 | Indices kept |
| --- | ---: | --- | ---: |
| Shortest, $(7,7)$ | 176 through 186 | All seven | 11 |
| Best with $7\nmid a$, $(36,-185)$ | −2964 through −1871 | 1, 2, 3, 5 | 625 |

Any different usable coefficient pair forces at least 1,099 integer slots and keeps at least 628. Translating a row moves its indices and its residue set by the same amount, preserving the count. The comparison fixes the modulus, the factor-remainder class, a contiguous table, the coefficient cap, and a single sieve prime. It leaves open other moduli, interval subdivisions, and other representations of the table. [Exact lower bound and both witnesses](../PrimeFactors/SieveSlopeResidueCount.lean)

## How often the issue appeared

Both actual primes, 30,011,801 and 30,089,593, belong to classes whose shortest row is $(7,7)$. The second factor has remainder 443, where the best usable row is $(38,-183)$. Of 144 distinct public slopes for this product and modulus, 15 had an optimum with $7\mid a$. All 15 required $|t|>38$ to use the sieve at seven. The coefficients were computed from the product before identifying the true classes. At the smaller modulus 105, the seven-sieve works on every optimized row exactly when $N\bmod5$ is 2 or 3 for $N$ coprime to 105. This explains why 125 of the earlier 255 products could use that single shared sieve. [Reproducible census](../experiments/sieve_slope_obstruction.py) · [Earlier complete searches](combining-vertex-sieving-with-shared-collision-powers.md) · [Stănică's quadratic-image sieve](https://arxiv.org/html/2611.06580v1#S3)
