# When a reciprocal cubic gives only one quadratic reading

Choose the same coefficient $r$ in both positions of $X^3-rX^2+rX-1$. The ordinary and reciprocal traces now give the same answer at every index. Exactly **25 of the 187** coefficient residues pass at $187=11\cdot17$. At the selected twin-prime product $11{,}663=107\cdot109$, **3,025 residues** pass. This difference has an exact explanation in terms of four greatest common divisors. [Cubic reduction](../PrimeFactors/CubicReciprocalSlice.lean) · [Independent controls](../tests/test_cubic_reciprocal_slice.py)

The polynomial factors as $(X-1)(X^2-(r-1)X+1)$. Write the roots as $1,u,u^{-1}$. The trace after raising them to the $j$th power is $1+D_j(r-1)$, where the Dickson polynomial satisfies $D_j(u+u^{-1})=u^j+u^{-j}$. Inversion simply exchanges the last two roots. A single quadratic evaluation therefore gives both original cubic readings. The identity also holds when roots coincide and before reduction modulo any integer. [Integer recurrence proof](../PrimeFactors/CubicReciprocalSlice.lean)

## Counting the passing residues

For distinct odd primes $p,q$, define
$$
K=\frac{\gcd(p-1,q-1)+\gcd(p-1,q+1)+\gcd(p+1,q-1)+\gcd(p+1,q+1)}2-2.
$$
At the product index $N=pq$, exactly $K$ coefficients pass over each of the two prime fields. Consequently **$K^2$ of the $pq$ diagonal coefficients pass modulo $N$**. Requiring distinct roots at both primes leaves **$(K-2)^2$ of $(p-2)(q-2)$**. The cubic discriminant on the diagonal is $(r+1)(r-3)^3$. Thus the two omitted local coefficients are $-1$ and $3$, where the quadratic roots are $-1$ and $1$, respectively, each repeated. [Local count](../PrimeFactors/CubicReciprocalSliceCount.lean) · [CRT, numerator and denominator](../PrimeFactors/CubicReciprocalSliceCRT.lean)

Over the field of $p$ elements, Frobenius fixes $u$ or sends it to $u^{-1}$. The order of $u$ divides $p-1$ or $p+1$. The partner power gives a fixed trace precisely when $u^q=u$ or $u^q=u^{-1}$, accounting for $q-1$ and $q+1$. Inversion identifies pairs of roots. The elements $1$ and $-1$ account for the endpoint correction. This is the classical Chebyshev fixed-point count. The Lean proof transfers it to the actual product-index cubic reading through the change of parameter $Q=1/(r+1)$ on the regular rows. [Finite-field Chebyshev dynamics](https://arxiv.org/abs/1803.06539) · [Four-gcd formula](https://arxiv.org/abs/2605.04417) · [Formal transfer](../PrimeFactors/CubicReciprocalSlice.lean)

## Forced passes and the full-width average

For any index $j>1$ coprime to six, exactly five **integer** coefficients pass before modular reduction. They are $-1,0,1,2,3$. For example, choosing $r=1$ always returns 1 at an odd index. These five reduce to distinct residues at each prime above 3, giving 25 CRT combinations of automatic local passes, nine of them regular. The five can be entered directly from the product. Matching different fixed coefficients at the two primes via CRT additionally uses those primes. The count 25 is attained at $187$. [Integer classification and forced counts](../PrimeFactors/CubicReciprocalSliceEndpoints.lean)

For twin primes $q=p+2$, the shared neighbor $p+1$ gives $K=(p+1+\gcd(p-1,4))/2$. More than one quarter of all diagonal residues pass for **each** twin pair. At $107\cdot109$ the regular-only count is $2{,}809$ of $11{,}235$. The smaller selected twin pair $71,73$ gives 1,369 unrestricted passes out of 5,183. The twin condition already gives $(p+1)^2=N+1$. [Twin formula](../PrimeFactors/CubicReciprocalSliceEndpoints.lean) · [Control](../tests/test_cubic_reciprocal_slice.py)

For the full-width average, first choose uniformly among unordered pairs of distinct 1,024-bit primes whose product has 2,048 bits. Then choose one diagonal coefficient uniformly modulo that product. **The probability of a simultaneous pass is below $2^{-997}$**, also when the coefficient draw is conditioned on distinct roots at both primes. Products of different half-gcds in the expansion of $K^2$ contribute only a term linear in the prime band. The existing second-moment estimates bound the rest. The published bound for two independently drawn cubic coefficients is $2^{-999}$. These upper bounds apply to different draws. A deliberately chosen coefficient such as $r=1$ produces a known value for every eligible product. [Diagonal population proof](../PrimeFactors/CubicReciprocalSlicePopulation.lean) · [Two-coefficient population](../PrimeFactors/CubicCoefficientPopulation.lean)

Computing one coefficient's reading by binary powering takes $O(\log N)$ fixed-size modular multiplications. The four-gcd count uses the individual primes and gives the frequency of a full pass. It supplies no unknown factor from the five forced equalities. [Cubic reading](../PrimeFactors/CubicPartnerReadings.lean)
