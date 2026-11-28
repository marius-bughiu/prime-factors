# Which prime products share a Fourier bin?

Even if we could remove every coefficient except products of two 1,024-bit primes, a short Fourier grid would usually mix the desired sum with many others. Lean proves that for **more than 127 out of 128** eligible inputs, **every** period from 1 through $2^{40}$ keeps at least **65,536 other** eligible products within distance $2^{128}$ of the target. The period may be chosen after reading every bit of the input. The statement counts all eligible inputs once each and uses no Riemann-hypothesis assumption. [Population theorem](../PrimeFactors/PrimeGridWindowPopulation.lean)

## Why the surviving products matter

At $N=pq$ the polynomial used in our experiments has coefficient $c_N=p+q$. The average on a grid of period $m$, with the phase chosen for $N$, retains every coefficient at exponents congruent to $N$ modulo $m$. If another eligible product $v=rs$ passes, it contributes $r+s$ to that same average. Imagine an ideal filter that keeps only eligible products within distance $2^{128}$ of the target. Each surviving sum is at least $2^{1024}$, while the target sum is less than $2^{1025}$. For the inputs described above, the other coefficients together contribute **more than 32,768 times the target sum**. This is a bound on the single uncorrected bin. A separate way to compute and subtract their total would change what can be extracted. [Coefficient and mass bounds](../PrimeFactors/PrimeGridWindowPopulation.lean) · [Phase-bin identity and subtraction](../PrimeFactors/DivisorGridControls.lean)

## A pair of inputs eight units apart

Take $37{,}909=167\cdot227$ and keep every 16-bit product of two distinct 8-bit primes less than 300 away. For period 7 the other candidates include $37{,}769=179\cdot211$, $37{,}979=163\cdot233$ and $38{,}021=193\cdot197$. All three have the same remainder as the target, and none shares one of its factors. Every period through 8 has at least three such alternatives. Eight units away, the same radius and period 7 isolate $37{,}901=151\cdot251$. We selected both examples by enumerating the entire small population. Lean checks the witnesses and the completeness of the isolation claim. [Worked examples and prime table](../PrimeFactors/PrimeGridWindowExamples.lean)

## Counting all choices of period

Partition the product interval into blocks of width $W$. Two products in the same block differ by less than $W$. Within one block there are at most $m$ remainders modulo $m$. A remainder class with fewer than $K$ other products holds at most $K$ targets with that property. With $T$ blocks, at most $TmK$ targets can therefore have fewer than $K$ neighbors for that period. Summing over every available period through $B$ gives the bound $TKB(B+1)/2$. Multiple counting here makes the bound conservative. We divide by a proved lower bound for the number of distinct eligible semiprimes. [General block count and specializations](../PrimeFactors/PrimeGridWindowPopulation.lean) · [Unconditional prime count](../PrimeFactors/ChebyshevPrimeSample.lean)

| Window radius | Available positive periods | Other eligible products retained for every period | Fraction of targets that can fall below the count |
| --- | --- | ---: | ---: |
| $2^{128}$ | Through $2^{40}$ | 1 | Less than $2^{-23}$ |
| $2^{128}$ | Through $2^{40}$ | $2^{16}$ | Less than $2^{-7}$ |
| Entire product interval | Through $2^{40}$ | $2^{1900}$ | Less than $2^{-42}$ |
| Entire product interval | Through $2^{512}$ | $2^{960}$ | Less than $2^{-38}$ |

A particular product can be exceptional, as the small isolation example illustrates. The proof bounds how often a period *exists*, without charging for finding it. Signed combinations of several bin averages can cancel unwanted terms. [What signed combinations retain](what-cancels-when-we-combine-fourier-grids.md) [All four counts](../PrimeFactors/PrimeGridWindowPopulation.lean)
