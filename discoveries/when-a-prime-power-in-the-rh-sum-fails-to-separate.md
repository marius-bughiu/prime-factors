# When a prime power in the RH sum fails to separate the factors

For $N=2{,}257=37\times61$, a smoothed prime sum can have exactly one nonzero term, coming from $47^3$. **Even knowing that term and its prime base, every gcd with $47^j-1$ or $47^j+1$ misses a proper factor.** The reason is that 47 has order three modulo both primes. A second supplied root, 30,181, produces both factors because it agrees with 47 at just one of the primes. [One-base proof](../PrimeFactors/CubicPrimePowerIsolation.lean) · [Two-base proof](../PrimeFactors/CubicBaseAgreement.lean)

## What the pinned release supplies

For an auxiliary prime $d$, progression modulus $M>0$ and positive integer endpoint $T$, the **uncentered** finite sum used in the compact release is
$$
F_{d,M}(T)=\sum_{\substack{1\le n\le T\\n\equiv1\pmod M}}
\Lambda(n)\bigl(1-(n/d)\bigr)\left(\frac1n-\frac1T\right).
$$
Here $(n/d)$ is the Legendre symbol. For $n=r^e$ with $r$ prime and $e\ge1$, the von Mangoldt weight is $\log r$. The reciprocal weight vanishes at $n=T$. The upstream centered remainder subtracts $\log(T)/\varphi(M)$ and a logarithmic-derivative constant from $F$. Its pole theorem additionally requires $d\equiv7\pmod8$ and $\gcd(d,M)=1$. [Pinned weight, finite identity and pole hypotheses](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/New/Endgame/PrimeError.lean#L18-L60)

Our example uses the legitimate finite sum at $M=N$. The compact proof's final deduction for a character of modulus $q$ passes to $M=18{,}480q$ and an auxiliary-prime class. For $q=2{,}257$, this is $41{,}709{,}360$. No odd power of $47\equiv3\pmod4$ is one modulo that lifted modulus. The zero-location deduction therefore uses a different progression from the one in this example. [Pinned final deduction](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/New/Main.lean#L152-L172)

## One contribution, computed exactly

Set $d=383$, a prime congruent to 7 modulo 8 and coprime to $2{,}257$. Here $47^3=103{,}823=1+46N$. Among the 45 progression entries $1+jN$ for $1\le j<46$, the only prime powers are the five primes $9{,}029$, $22{,}571$, $40{,}627$, $63{,}197$, and $90{,}281$. All five have Legendre symbol $+1$ at 383, so their weights vanish. The initial entry $1$ has von Mangoldt weight zero. At $47^3$ the symbol is $-1$. Consequently,
$$
F_{383,N}(103{,}823)=0,\qquad
F_{383,N}(103{,}824)
=2\log(47)\left(\frac1{103823}-\frac1{103824}\right)
=\frac{\log(47)}{5{,}389{,}659{,}576}.
$$
The control enumerates all 46 nontrivial progression entries and stores rational coefficients of logarithms, so the equality involves no floating-point comparison. The endpoint was chosen one after the known cube. [Exact finite census](../tests/test_cubic_prime_power_isolation.py)

Lean also proves isolation for an arbitrary finite cutoff. For every cutoff $T$ and lower bound $L$ it constructs an auxiliary prime $d>\max(T,L,N)$ such that below the endpoint the only nonzero class-one terms are precisely $47^{3(2j+1)}$ that fit. It prescribes quadratic symbols at all primes through $T$. The constructed congruence modulus contains the product of those primes, and the proof uses the existence of a prime in the resulting residue class. This is an existence result for a $d$ chosen for each cutoff. The small explicit $d=383$ above was checked directly at its stated endpoint. [Auxiliary prime and support theorem](../PrimeFactors/CubicPrimePowerIsolation.lean)

## What the two roots tell us

The powers of 47 modulo $N$ cycle through $1,47,2{,}209$. For every $j\ge0$, $\gcd(N,47^j-1)$ is $N$ if $3\mid j$ and 1 otherwise. The plus-sign gcd is always 1. In contrast, the prime $b=30{,}181$ satisfies $b\equiv47\pmod{61}$ and $b\equiv47^2\pmod{37}$. Consequently $\gcd(N,b-47)=61$ and $\gcd(N,b-47^2)=37$. Its cube is also one modulo $N$ and has Legendre symbol $-1$ at 383. An isolated positive term from one base supplies no second base with this required pattern of congruences. [All-exponent gcd](../PrimeFactors/CubicPrimePowerIsolation.lean) · [Paired-root classification](../PrimeFactors/CubicBaseAgreement.lean) · [Numerical controls](../tests/test_cubic_prime_power_isolation.py)

A positive uncentered sum certifies that at least one summand is positive. In this example the exhaustive support calculation identifies which one. Given the exact scalar and the established single-term coefficient, exponentiating $5{,}389{,}659{,}576F$ recovers 47 in this case. Recovering a term list or a second usable root from an unlabeled aggregate requires an additional argument. Literal enumeration through $30{,}181^3=27{,}491{,}654{,}419{,}741$ would visit $12{,}180{,}617{,}820$ nontrivial progression entries. Given the second base, its congruences and gcds can instead be checked directly. The upstream identity does not supply that base or an inexpensive rule for acquiring it. [Finite identity](https://github.com/lsernau/grh-lean/blob/72fead10/grh/src/New/Reduction/PrimeSums.lean#L30-L46)

On the existing 2,257 benchmark, the small-prime prepass finds the factors before the Fermat loop. Plain Fermat needs two midpoint tests, 48 and 49. A fresh equal-width control is $132{,}931=307\times433$. For the supplied prime base 631, the relation $631^3=1+1{,}890N$ again gives local order three at both primes. With $d=23$ its cube contributes at a strictly later endpoint, and the same two signed-power tests fail throughout a full period. Other contributing terms are allowed in this control. Plain Fermat takes six midpoint tests, 365 through 370. [Existing benchmark](../benchmarks/cases.json) · [Fresh arithmetic control](../tests/test_cubic_prime_power_isolation.py)
