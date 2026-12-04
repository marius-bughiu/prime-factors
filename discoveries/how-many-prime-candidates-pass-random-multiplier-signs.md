# How often do the divisor signs leave only the true primes?

Fix a product of two 1,024-bit primes. Three independent public multipliers give 1,200 Jacobi tests whose chance of admitting **any other 1,024-bit prime is at most $2^{-171}$**. Both true primes always pass. In the interval for the smaller factor of a product of distinct primes, this leaves a unique prime except with the stated probability. Finding it still requires a search. Checking a supplied prime against the product already takes one remainder. [Lean proof](../PrimeFactors/DivisorSignMultiplierRuns.lean) · [Earlier fixed-multiplier experiment](when-every-divisor-candidate-passes-independent-sign-tests.md)

## What changes with the multiplier?

Choose $k$ and a positive integer $h$. Set $a=4Nk!$ and $d_i=ahi-1$ for $1\le i\le k$. The test on a candidate prime $r$ asks for $(r/d_i)=+1$ at every index. A genuine odd prime divisor always passes. For an odd prime $r>k$ coprime to $N$, reciprocity gives $(r/d_i)=\chi_r(1-iz)$ with $z=ah\bmod r$. Multiplication by $a$ permutes the field. At $z=0$, all signs are $+1$. Else put $t=z^{-1}$. Since $1-iz=z(t-i)$, passing means that the $k+1$ consecutive Legendre symbols at $t,t-1,\ldots,t-k$ share the same nonzero sign. Thus the exact number $A_k(r)$ of passing multiplier residues is one plus the number of such windows. It depends only on $r$ and $k$. [Reciprocity and the exact bijection](../PrimeFactors/DivisorSignMultiplierRuns.lean) · [Peralta on consecutive Legendre patterns](https://cr.yp.to/bib/1992/peralta.pdf#page=3)

For a count bound, each passing $z$ contributes $2^k$ to $\prod_{i=1}^{k}(1+\chi_r(1-iz))$. Every other contribution is nonnegative, including when a symbol vanishes. Summing and expanding over index subsets gives $r$ from the empty subset. A nonempty subset of size $m$ gives a character sum of a polynomial with $m$ distinct simple roots, since $k<r$. Weil's bound on its absolute value is $(m-1)\sqrt r$. Summing those coefficients gives $k2^{k-1}-2^k+1$. In particular,

$$
\frac{A_k(r)}r\le 2^{-k}+\frac{k/2-1+2^{-k}}{\sqrt r}.
$$

Lean checks the expansion inequality and its coefficient given the published character-sum estimates. The bounded controls also expand every subset directly and count the contributions at zeros separately. [Weil bound, Theorem A.1](https://doi.org/10.1007/s40879-021-00521-5) · [Exhaustive controls](../tests/test_divisor_sign_multiplier_runs.py)

## From a count to a probability

Fix $N$ before drawing the multipliers. Each draw uses 1,024 independent fair bits interpreted as an integer, plus one, hence is uniform on $1,\ldots,H$ with $H=2^{1024}$. Set $k=400$. For $2^{1023}\le r<H$, each residue occurs at most twice. Also $1/\sqrt r\le 2^{-511}$, so the complete passing fraction is less than $2^{-400}+200\cdot2^{-511}<2^{-399}$. A single draw has at most $2^{626}$ passing seeds for this $r$, a fraction at most $2^{-398}$. Three independent draws cube that upper bound. Summing over at most $2^{1023}$ candidate primes yields $2^{1023-3\cdot398}=2^{-171}$. This covers both factors' width simultaneously and requires no independence between distinct candidate primes. Composite candidates can survive. For instance, an odd square passes every test whose modulus is coprime to its root. [Positive seed range, numeric bounds and ordered sample count](../PrimeFactors/DivisorSignMultiplierRuns.lean)

The three draws use 3,072 random bits. Given a prime candidate, one can reduce $ah$ modulo that prime and subtract this residue repeatedly to obtain the 400 character arguments. This avoids constructing the large $d_i$ individually. It still needs a candidate and its modular character evaluations.

On the earlier $N=10{,}947{,}763$ example, the actual smaller-factor interval contains 78 primes. At $k=12$, 69 of its 77 false primes passed only at $h=0\bmod r$. Across the first 4,096 positive $h$, exactly 3,979 left the true prime 2,897 alone and the other 117 each admitted one false prime. At $h=1$, screening until the first failed sign took 188 Jacobi evaluations across the 78 primes. Directly testing all 78 remainders identified the factor. Across the original 317 odd candidates the corresponding counts were 738 Jacobi evaluations or 317 direct remainders. These are operation counts on the supplied candidate lists. The probability bound needs no such list to evaluate, but it gives no way to jump to a passing prime or locate its position. [Reproducible interval and work comparison](../tests/test_divisor_sign_multiplier_runs.py)

For a separate eight-bit control, the product 36,503 has nine smaller-prime candidates from 144 through 191. Trying each multiplier from 1 through 256 with four signs left 173 as the sole prime on 168 draws. It left two to five primes on the remaining 88. The baseline separately verifies $36{,}503=173\cdot211$. [Direct Jacobi evaluations](../tests/test_divisor_sign_multiplier_runs.py)
