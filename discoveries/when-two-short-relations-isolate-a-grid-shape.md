# When two short relations isolate a grid shape

At a prime width $p$, consider two supplied residue pairs $(a,b)$ and $(c,e)$ with the same product and $a\ne0$. Dividing all four coordinates by $a$ gives $(1,xy,x,y)$, where $x=c/a$ and $y=e/a$. If two independent linear relations among the original four coordinates are supplied, **their common solutions in $(x,y)$ number at most two, unless the entire intersection is a single vertical or horizontal line**. In the line case, a further relation that fails anywhere on that line leaves at most one solution. These counts apply to the entire field, including zero coordinates. [Normalization](../PrimeFactors/ShortOddBilinearRelations.lean) · [Classification](../PrimeFactors/BilinearRelationIntersection.lean) · [Third relation on a line](../PrimeFactors/BilinearResultantRulings.lean)

## The two coordinate tests

Write one relation as $f=\alpha+\beta xy+\gamma x+\delta y$ and the other as $g=A+Bxy+Cx+Dy$. Eliminate $y$ by taking the determinant of their constant and linear terms in $y$. Every common solution satisfies

$$
(\alpha D-A\delta)
+(\alpha B+\gamma D-A\beta-C\delta)x
+(\gamma B-C\beta)x^2=0.
$$

Exchanging the coefficients of $x$ and $y$ gives the corresponding test in $y$. In the generic case, $Bf-\beta g$ supplies a linear equation that assigns one $y$ to each of the at most two candidate $x$ values. Actual candidate points can be checked in both original equations. The proof covers missing mixed terms, constant equations and empty intersections. If the rows are proportional in the field, they give only one independent constraint. [Coordinate polynomials and degenerate cases](../PrimeFactors/BilinearRelationIntersection.lean)

The two coordinate polynomials have the same discriminant, even over the integers before reduction. When both quadratic coefficients are nonzero modulo an odd prime, every $x$ root yields exactly one point. There are zero points for a nonsquare discriminant, one for zero, and two for a nonzero square. This test needs a quadratic-residue decision on the supplied relations. [Discriminant identity and exact count](../PrimeFactors/BilinearResultantRulings.lean)

When $\beta\ne0$ and the relations are independent, the $x$-polynomial is identically zero exactly when the common solutions form a horizontal line. A shared horizontal line has $y=-\gamma/\beta$, and a shared vertical line has $x=-\delta/\beta$. An extra equation $h_0+h_1xy+h_2x+h_3y=0$ on $x=t$ determines $y=-(h_0+h_2t)/(h_3+h_1t)$ whenever it has a solution and fails somewhere on that line. [Vanishing resultant and explicit restriction](../PrimeFactors/BilinearResultantRulings.lean)

If every integer coefficient has absolute value at most $R$, the three coefficients of either coordinate polynomial are bounded by $2R^2,4R^2,2R^2$. If the eight supplied coefficients are odd, all these coefficients are even. Dividing by two gives bounds of $R^2,2R^2,R^2$ and preserves the coordinate constraint at odd primes. Integer independence survives reduction at an odd prime $p>R^2$, since a nonzero even minor divisible by $p$ would have absolute value at least $2p$. For general coefficients, $p>2R^2$ suffices. [Integral heights and normalization](../PrimeFactors/ShortOddBilinearRelations.lean) · [Halved heights and rank threshold](../PrimeFactors/OddBilinearCoefficientHeight.lean)

At $p=29$, take $(1,-3,-3,-3)$ and $(1,-3,1,3)$. The halved coordinate polynomials are $3-3x+6x^2$ and $2+3y+9y^2$. Testing the original equations leaves **exactly $(4,7)$ and $(11,12)$**. Neither coordinate of either point is a ratio of two integers of absolute value at most three modulo 29. For a line example, the rows $(1,1,1,1)$ and $(1,-1,1,-1)$ have the 29 solutions $x=-1$. Adding $(1,3,-1,1)$ leaves just $(-1,1)$. [Independent enumeration](../tests/test_bilinear_relation_menu.py)

## Counting all isolated choices in a menu

Suppose a menu contains $m$ distinct field coefficient vectors. At a given shape, keep the menu rows that vanish there. Count this shape if those rows include two independent vectors and fail to share either coordinate line through the point. The number of such shapes is at most $2\binom m2$. Short odd coefficients of radius $R$ give at most $(2\lceil R/2\rceil)^4$ row vectors, hence **at most $(2\lceil R/2\rceil)^8$ isolated ordered shapes**. The all-menu bound uses independence directly in the finite field and counts each shape once. [Pair witnesses and finite bound](../PrimeFactors/BilinearRelationMenu.lean)

The two line failures may come from different rows. Choose one vanishing row that misses the vertical line and one that misses the horizontal line. If they are independent, they already give a suitable pair. If they are proportional, the first row misses both lines and can be paired with another independent row from the menu. Thus the count needs only unordered pairs of rows, even if identifying the two failures initially involved three or more rows. [Selection theorem](../PrimeFactors/BilinearRelationMenu.lean)

For prime widths above 625, two inequivalent equal-product rows matching through the first third necessarily have two independent vanishing coefficient rows in the signed odd box of radius 25. Indeed, if all minors vanish in the field, the even-minor height bound makes them vanish over the integers. Removing the gcd of a nonzero row gives a primitive integer direction. Every integral row in its span is an integral multiple of that direction, and the one-line separation theorem gives a differing reading. [Transfer from equal readings to field rank](../PrimeFactors/OddGridBilinearRankBridge.lean) · [First-third separation on one line](when-one-short-relation-still-separates-two-rows.md)

The bounded replay enumerates all 780 pairs of distinct projective coefficient vectors over the field of three elements, including the affine cases. Exactly 18 intersections are vertical lines and 18 are horizontal lines. The other 744 have at most two points. Over the field of five elements it checks all 2,016 pairs of projective rows with four nonzero coordinates. These are counts of normalized residue shapes. The relations are supplied mathematical conditions. Finding such relations for unknown factors and obtaining the original parity readings remain separate tasks. [Replay](../tests/test_bilinear_relation_menu.py)
