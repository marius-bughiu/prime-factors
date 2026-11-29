# When one factor-sum reading determines a stronger remainder

Suppose $N=pq$ and a measurement gives $s\\equiv p+q\\pmod m$. For an odd squarefree $m$ coprime to $N$, the product and this single residue determine a sum residue modulo $mg$, where
$$g=\\gcd(m,|s^2-4N|).$$
This is computable before either prime is known. If $g=1$ the measurement stays at its original precision. If $g=m$ the new modulus is $m^2$. The input to the result includes the initial residue. [Lean decoder and correctness](../PrimeFactors/RamifiedSumResidue.lean)

## Why some digits are free

For the true sum $S$, the discriminant $S^2-4N=(p-q)^2$. Since $m$ is squarefree, every prime of $m$ dividing the observed discriminant divides the actual difference. In fact $g=\\gcd(m,|p-q|)$. Writing a candidate sum as $s+mt$ and requiring its discriminant to be divisible by $g^2$ gives
$$2s(m/g)t\\equiv-(s^2-4N)/g\\pmod g.$$
The coefficient is invertible modulo $g$. One extended gcd therefore computes $t$ and the resulting sum class. For $N=22{,}879$ and $s=-11\\pmod{105}$, the gain is 15 and the result is $304\\pmod{1575}$. [Digit, inverse and signed example](../PrimeFactors/RamifiedSumResidue.lean)

The class is the **entire** support of this local model. Given the observed sum residue and the exact product modulo $m^2$, every integer in the decoded class can be the sum of two signed integer representatives with this product modulo $m^2$. Even fixing the individual factor classes modulo $m$ still allows every such sum. These local representatives may have other integer products and need not be primes. [All locally attainable sums](../PrimeFactors/ObservableLiftSupport.lean) · [Exact witnesses for a fixed pair of factor classes](../PrimeFactors/FactorSumLiftSupport.lean)

## How often a gain occurs

Fix $N$ and choose a uniform unit $u$ modulo $m$, taking its partner to be $N/u$. At an odd prime $\\ell\\mid m$, the gain includes $\\ell$ just when $u^2=N\\pmod\\ell$. There are two such units for a nonzero square residue and none for a nonsquare. The Chinese remainder theorem makes these choices independent between primes. If $N$ is a square at $r$ primes of $m$, the mean gain in this finite population is $3^r$. For the same example modulo 105, 24 of 48 unit choices give gain 3 and the other 24 give gain 15. The minimum is 3 precisely when $3\\mid m$ and $N\\equiv1\\pmod3$, and 1 otherwise. This model samples residue classes. Actual prime pairs have a different sampling rule. [Exact distribution, mean, minimum and control](../PrimeFactors/SumResidueGainPopulation.lean)

## A census with actual readings

The census covered all 5,530 full-width products of two distinct eleven-bit primes, with $m=15$ fixed in advance. It computed both divisor-prefix readings from the product. The baseline used the known common factor width, the public sum modulo four, the extra modulo-eight rule when available, and the free zero sum modulo three when applicable. Here “one candidate” means the congruences select the sum before a discriminant check.

| On the same 5,530 products | Using the observed sum modulo 15 | After lifting |
| --- | ---: | ---: |
| Total candidate sums | 8,053 | 6,498 |
| Products with one candidate | 3,569 | 4,778 |
| Discriminant checks through the true sum | 6,167 | 5,778 |

For $N=2{,}097{,}299$, readings 1 and 7 give $s=6\\pmod{15}$. The gcd is 5. The stronger class $36\\pmod{75}$ selects $S=3036$, yielding 1,063 and 1,973. For $N=2{,}098{,}637$, three sums still survive. Independently enumerating all unit pairs modulo 225 gives the same lifted class on every input in the census. Without using any measurement, the corresponding product-only local test already determines 2,208 of the sums. [Census, controls and baseline counts](../benchmarks/ramified-sum-residue.json)

The two readings cost 18,224,320 row divisions across the census. Balanced trial division found all the factors in 418,824 remainders and used fewer such operations on every input. The lift is a saving in the search **after obtaining the readings**. [Independent replay](../experiments/ramified_sum_residue.py)
