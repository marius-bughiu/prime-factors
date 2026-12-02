# How signed relations connect possible factor rows

Fix a nonzero public product residue $n$ at an odd prime width $d$. Two ordered candidate endings $a,b$ with $ab=n$ have the coordinate

$$t=\frac{(a+b)^2}{4n}\pmod d.$$

Every coordinate encodes exactly one unordered row up to changing both signs. The possible coordinates are precisely those for which both $nt$ and $n(t-1)$ are squares, including zero. Indeed these quantities are the squared midpoint and squared half-gap. Conversely, if their square roots are $s,g$, the endings $s+g,s-g$ have product $n$. [Realization and uniqueness](../PrimeFactors/SignedRowCoordinates.lean)

**Two distinct classes satisfy a signed sum relation with coefficients $\pm1$ exactly when their coordinates differ by one modulo $d$.** For example, $a-b=c+e$ equates one row's squared half-gap with the other row's squared midpoint. Taking both possible signs gives every such relation. Thus each row has at most two rivals covered by this particular test. The complete graph of these comparisons is determined by $n$ and $d$. [Exact equivalence](../PrimeFactors/SignedRowCoordinates.lean)

The first-third theorem says that no two consecutive coordinates can give the same sequence of readings. Let $V$ count the possible coordinates and let $E$ count edges between consecutive ones. At least $\lceil E/2\rceil$ coordinates must be discarded for any single observed word, since each discarded coordinate can cover at most two edges. When $d\equiv3\pmod4$, the exact counts are $4V=d+1$ and $8E=d-1+2\chi(2)$, where $\chi$ is the Legendre symbol. In particular at most $\lfloor(3d+5-2\chi(2))/16\rfloor$ classes can survive the supplied first-third readings. [Survivor bound](../PrimeFactors/SignedRowSurvivors.lean) · [Character count and its endpoint convention](counting-adjacent-square-sign-sites.md)

At width 1,019, both product residues 1 and 2 give 255 possible classes and 127 edges. The formula limits one word to **191** classes. For these two inputs, counting the lengths of the 128 runs improves the graph limit to **169**. Comparing every predicted first-third word gives **one** class per word in both examples. This last number is an exhaustive result for those two inputs. The general changing-word uniqueness question remains open. [Direct enumeration](../tests/test_signed_row_coordinates.py)

The selected actual prime products 1,664,099 and 3,261,611 have public product residue 24 modulo 257. Their ending classes occupy coordinates 76 and 77. They first disagree at site 22. The coordinate of a proposed pair can be checked with modular arithmetic, and enumerating the graph from $n$ costs a scan over $d$ residues using square tests. Selecting the correct coordinate requires information beyond the public product residue. [Signed measurements and acquisition cost](the-first-third-separates-zero-sum-grid-rows.md)
