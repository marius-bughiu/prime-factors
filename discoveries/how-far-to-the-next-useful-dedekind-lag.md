# How far to the next useful Dedekind lag?

For $N=pq$ with distinct primes $5\le p<q$ and $q\ge16384$, consider the distances $p,2p,3p,\ldots,(q-1)p$. **Every window of $32\lceil\sqrt q\rceil$ successive multipliers contains at least $2\lceil\sqrt q\rceil$ distances with a useful mixed match.** Thus one occurs by distance $32p\lceil\sqrt q\rceil$. A separate result shows that no fixed multiple of $p$ suffices for every pair, even when both primes have the same number of bits. [Window proof](../PrimeFactors/DedekindLagWindow.lean) · [Examples that delay a match](why-balanced-primes-can-avoid-short-dedekind-collisions.md)

For a mixed match at a distance $h=kp$ with $1\le k<q$, the coordinates at $p$ agree and their common value must differ from $0,1,-1$. At $q$ we need two inverses $y,y+h$. Equivalently, $-y$ and $y+h$ have product $-1$ and sum $h$. Conversely, any two field elements with that product and sum give a mixed match by choosing the common coordinate 2 at $p$ and using the Chinese remainder theorem. The problem of counting these multipliers becomes a count of the locally possible sums for product $-1$ along a progression. [Mixed-match criterion and conversion](../PrimeFactors/DedekindLagWindow.lean)

Put $R=\sqrt q$ and $W=32\lceil R\rceil$. If $A$ positions pass, a bound on short sums gives
$$
|2A-W|\le(2R+2)\log(4e^8W/R).
$$
Here $R\ge128$, so $W/R\le32(1+1/128)$. Substituting these inequalities yields $A\ge W/16$. The previous formalization of this short-sum bound takes Weil’s complete Kloosterman estimate and the short-sum theorem of Fouvry, Kowalski, Michel, Raju, Rivat and Soundararajan as explicit inputs. Both estimates have published proofs. [Weil’s complete-sum estimate](https://doi.org/10.1073/pnas.34.5.204) · [Short sums, Theorem 1.1](https://arxiv.org/html/1508.00512#S1.Thm1) · [Lean deduction and hypotheses](../PrimeFactors/ShortDiscriminantWindow.lean)

On the selected $280513223=16411\cdot17093$, the window consists of 4,192 multipliers. Enumerating all inverse pairs modulo 17,093 gives between **2,043 and 2,158** successful positions over the 12,901 possible starting windows. The theorem guarantees at least 262. Along multiples of 16,411, the first useful distance is $6\cdot16411=98466$. The starting values 226,701,556 and 226,800,022 give the same fractional score and their difference has gcd 16,411 with the product. Along multiples of 17,093 a match comes earlier, at distance 34,186. [All windows and exact score witness](../tests/test_dedekind_lag_window.py)

The bound also implies $h^4\le33^4N^3$ for some useful distance $h$. This ceiling can be computed without knowing the factors. If a window crosses a multiple of $q$, at most one position from the count can be lost there. [Product bound and wrapped windows](../PrimeFactors/DedekindLagWindow.lean)

The bound concerns where a witness exists. The stride $p$ and the successful positions are unknown when only $N$ is given. A proposed useful distance would already yield a factor by taking its gcd with $N$. Across equal-width 1,024-bit primes, the guaranteed first-window endpoint is below $2^{1541}$, and every useful distance is at least the smaller prime. These are bounds on positions, with no fast method here for finding the correct one. [Exact count at a known distance](which-dedekind-score-gaps-can-reveal-a-factor.md)
