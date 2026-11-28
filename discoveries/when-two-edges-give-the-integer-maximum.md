# When do two edges give the largest integer product?

The largest product in an integer rectangle of two weighted sums can occur strictly inside it. Take $z=5x+3y$, $w=2x+y$, with $73\le z\le75$ and $26\le w\le28$. At the center, $(z,w)=(74,27)$ decodes to $(7,13)$ and gives 91. Every integer point on the four edges gives at most 90. The distinction matters when a proof uses the largest possible product to rule out a neighboring multiple of a modulus. [Lean counterexample and exact bound](../PrimeFactors/QuotientStripIntegerExtrema.lean)

## A sufficient test using two edges

For $z=ax+by$, $w=ux+vy$ with $av-bu=\pm1$, write $A=uv$, $B=ab$, $S=av+bu$. The product in trace coordinates is

$$F(z,w)=Szw-Az^2-Bw^2.$$

On an edge with one coordinate fixed this is an affine or concave quadratic in the other. For a concave quadratic, round the vertex to a nearest integer and clamp it to the interval. For an affine edge, take the endpoint selected by the slope. Let $E$ be the larger of the two resulting maxima on $z=z_{\max}$ and $w=w_{\max}$. On a nonnegative rectangle with $A,B\ge0$, those two evaluations give the **exact** integer maximum whenever

$$A z_{\max}+B w_{\max}\le2E.$$

For the proof, choose a maximizing point with the largest possible $z+w$. At an interior point, moving one unit to the right or up must strictly lower the value. The two forward differences bound the corresponding slopes, and the identity $zF_z+wF_w=2F$ bounds the product itself. The displayed condition prevents an interior point from beating $E$. When the decoded coordinates are positive and all four weights are nonnegative, the proof also gives outer strips to inspect. Increasing $x$ or $y$ by one would otherwise stay in the rectangle and increase the product. [Integer vertex, edge criterion and strip proof](../PrimeFactors/QuotientStripIntegerExtrema.lean)

## A certificate that uses the integer bound

For $N=61,876,949$, one public ratio bin gives $101958\le z\le101961$ and $15774\le w\le15790$ with $z=7x+6y$, $w=x+y$. The integer products range from **61,872,696 to 61,881,219**. The continuous upper bound is $3,465,348,507/56$, slightly above 61,881,223. Using modulus 4,271 gives $N+4,271=61,881,220$, exactly one above the integer maximum. Only $N$ in this range can have the target residue. Exactly one of the 68 points passes the congruence, giving $7,243\times8,543$. We chose this modulus after inspecting the data. [Checked example](../PrimeFactors/QuotientStripIntegerExtrema.lean) · [All 68 points checked by the replay](../experiments/quotient_strip_integer_extrema.py)

The sufficient edge test held on all 1,259 nonempty rectangles from the existing 40-input scan. It improved the floor of the real upper bound on 261. At the six previously chosen modulus settings, the number of additional certified rectangles was **zero**. On a separate set of 31,009 small $3\times3$ rectangles, even all four integer edges missed the maximum 1,522 times. Searching successive pairs of edges and bounding the remaining interior agreed with full enumeration on every rectangle. It used 71,901 integer line maxima and 35,712 bounds on the remaining rectangle, compared with 279,081 individual products in the exhaustive reference. These counts concern the certification work once a region has been proposed. [Cohorts, counts and costs](../benchmarks/quotient-strip-integer-extrema.json)
