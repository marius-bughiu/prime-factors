# When to skip the two-division Fermat update

For **every 2,048-bit input**, the [two-division estimate](when-two-divisions-replace-the-next-fermat-square-root.md) falls short in each of the first $2^{200}$ transitions. It always has to compute the next square root anyway. We can avoid both divisions from the outset. **We still have to test each midpoint.** A failed estimate says nothing about whether that midpoint reveals the factors.

## A factorization exactly where the estimate fails

We chose two nearby primes whose product is $N=1{,}000{,}140{,}020{,}000{,}980{,}091$. The integer square root of the product is $s=1{,}000{,}070{,}007$. Fermat's method tries successive midpoints $a=s+j$, starting at $j=1$, and checks whether $a^2-N$ is a square.

The first two midpoints miss. From the second, the update tries a root of 69,694 for the third. The actual root is **70,003**, and the square is exact. Subtracting and adding 70,003 to the third midpoint gives

$$
1{,}000{,}070{,}010^2-70{,}003^2 =
1{,}000{,}000{,}007 \times 1{,}000{,}140{,}013.
$$

The general bound below flags the second transition before either division. The ordinary square test then finds both primes. This is a deliberately close pair at 60 bits.

## What Lean proves

Write $D=a^2-N$, $r=\lfloor\sqrt D\rfloor$ and $R=D-r^2+2a$. The next discriminant is $T=r^2+R+1$. The update uses a cap $w$ derived from the bit length of $R$ and two quotients

$$
w=2^{\lceil\operatorname{bitlength}(R)/2\rceil},\qquad
u=\min(w,\lfloor R/(2r+1)\rfloor),\qquad
k=\lfloor R/(2r+u)\rfloor.
$$

It can return either $r+k$ or $r+k+1$ without another root. [The proof](../PrimeFactors/FermatEarly.lean) gives $(r+k+2)^2\le T$ under either of the following conditions.

* **General bound.** $j\ge2$ and $2^{23}j^5\le s$. In this range the cap is inactive. The square-root and quotient inequalities give $2r^2\le5js$ and $s\le2kr$. Raising them to powers five and six respectively gives $32r^2\le k^3$. Together with $k(2r+u)\le R<(u+1)(2r+1)$, this forces $k(u-k)\ge4r+4k+3$. Expanding the square proves the claim.
* **First transition at exactly 2,048 bits.** Here $j=1$. The cap may bind. With $L=2^{512}$ we get $L^2\le R\le 7L^2/3$, $r\le2L$ and $w=2L$. Both $u$ and $k$ are at least $L/7$. If $u=2L$, then $k\le7L/6$. Otherwise, assuming $u<k+128$ in the quotient inequalities gives $ku<256r+u+1$, contradicting $ku\ge L^2/49$. In both cases $u\ge k+128$, enough for the same square bound.

The extra width condition matters. On $N=(2^{31}-1)^2-2$, the first update correctly returns 65,536 with remainder one, even though $s\ge2^{23}$.

## How much work changes?

One bit-length calculation suffices to select a block. For $s>0$ take $h=\max(0,\lfloor(\lfloor\log_2 s\rfloor-23)/5\rfloor)$. Use direct square roots from $j=2$ through $2^h$. For exactly 2,048 bits, $h=200$ and the first transition is covered too.

| Current offset $j$ on a 2,048-bit input | What we can guarantee |
| --- | --- |
| $1$ to $2^{200}$ | Skip both divisions and compute the next square root directly. |
| $2^{200}<j<2^{206}$ | These bounds leave the outcome open. The guard checks each estimate. |
| $2^{206}$ to $s$ | The [later-range proof](../PrimeFactors/FermatRootUpdate.lean) guarantees that the estimate needs no fallback. |

On the [synthetic 2,048-bit product](../benchmarks/sparse-product-positions.json), the first 256 updates originally took 512 divisions and 256 fallback roots. The revised rule took **zero divisions and 256 direct roots** after the same seed. A separate check at $2^{200}$ also bypassed both divisions. A window seeded directly at $2^{206}$ needed no fallback in 256 updates. We did not scan the gaps between windows.

Run `python3 -m experiments.fermat_root_update` to reproduce these counts. The [driver](../experiments/fermat_root_update.py) recomputes each root independently to check the result. Those checks are excluded from the counts. The saving is relative to trying the estimate at every step. Ordinary Fermat already computes the early roots directly, and this result leaves its search length unchanged.
