# Choosing a modulus to avoid degenerate sieve rows

For the product $903{,}042{,}877{,}286{,}993$, changing the auxiliary modulus from 1,547 to 1,687 makes the modulo-seven sieve usable on every shortest row. The choice needs only the product. The new modulus has 360 distinct slopes to visit, up from 144. The certificate concerns the eligibility of the rows. A speed claim would require timing the complete search with its new modulus. [Test on four moduli and 255 other products](../experiments/sieve_direction_nonresidues.py)

## How the product certifies every short row

Write $m=7T$. If the leading coefficient $a$ of a row is divisible by seven and the input $N$ is coprime to seven, the other coefficient $t$ is divisible by seven too. Put $a=7d$ and $t=7e$. On a factor-remainder class $j$, the required congruence implies
$$
 dj^2\equiv eN\pmod T,\qquad (dj)^2\equiv Nde\pmod T .
$$
A prime divisor of $T$ at which $Nde$ is a quadratic nonresidue rules out these two coefficient values on every class. A different prime may give the obstruction for each pair. A Jacobi character at level $4|Nde|$ can help look for such a prime. Selecting it as a divisor of $T$ changes the modulus and the coefficient cap. The formal least-prime interface takes its analytic estimate as a hypothesis. [Projection, exclusions and signed witnesses](../PrimeFactors/ProjectedSlopeNonresidues.lean) · [Least-prime estimate, Theorem 1.1](https://arxiv.org/html/1309.3595v3#S1.SS1)

Choose $T=241$. At $m=1687$ the cap is $K=\lfloor\sqrt m\rfloor=41$. The usual approximation bound supplies a row with $0<|t|\le\lfloor m/(K+1)\rfloor=40$ on each unit slope. If both coefficients were multiples of seven, their quotients would satisfy $1\le d\le5$ and $1\le |e|\le5$. All ten nonzero signed integers of absolute value at most five are squares modulo 241. Thus when $N$ is a nonsquare modulo 241, all fifty coefficient pairs are impossible. Lean checks the conclusion for all rows in the bounded box. Both this product and $902{,}701{,}260{,}090{,}041$ have the required character sign. [All-class certificate in Lean](../PrimeFactors/SieveDirectionChoice.lean)

On the original product there are 1,440 unit classes modulo 1,687 and 360 distinct slopes. None of their optimal rows is degenerate at seven. On the fixed 255-product cohort, the rule of trying primes $\ell\le251$ with $7\ell\ge1547$ found a certificate for 132 inputs. The other 123 did not pass this bounded rule. At modulus 371, ruling out just the directions $(1,1)$ and $(1,-1)$ leaves 10 degenerate optima among 78 slopes. [Reproducible selection rules, controls and census](../experiments/sieve_direction_nonresidues.py)

## How an excluded direction returns

The magnitude of a coefficient pair matters. For squarefree $T$ coprime to $7N$ and a primitive signed direction $(d,e)$, let $B$ be the product of those primes $\ell\mid T$ for which $\ell\mid de$ or $Nde$ is a quadratic nonresidue modulo $\ell$. Lean proves that $(7ud,7ue)$ is admissible on some unit class modulo $7T$ **exactly when $B$ divides $u$**. At a prime dividing the scale the congruence vanishes. At the other primes it requires a nonzero square root, and the Chinese remainder theorem combines the local choices. This characterizes possible classes without asserting that a factor occupies any particular one. [Exact least-scale theorem](../PrimeFactors/ProjectedSlopeScalePrice.lean)

On the first input, adding 5 to the companion $13\cdot17$ changes the least scale of $(1,1)$ from 1 to 5. All 32 signed coefficient pairs through four are excluded at the new modulus. Two unit classes nevertheless select $(35,35)$. Separately, a three-prime choice excludes all 128 signed coefficient pairs through eight, then raises the admissible quotient limit to 351. A class at that modulus selects $(49,-70)$. The complete box at the *new* modulus must be checked before inferring eligibility. [Controls for changing scale and modulus](../experiments/sieve_direction_nonresidues.py)
