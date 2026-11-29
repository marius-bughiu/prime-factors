# What survives local tests on the two norm charts

For $N=830903$, six candidates still look like squares modulo $1155=3\cdot5\cdot7\cdot11$. None is an integer solution. At 2,048 bits, **at least $2^{953}$ distinct even-coordinate candidates survive** every squarefree odd wheel $W\le 2^{128}$ coprime to $N$, even if $W$ is chosen after seeing $N$. A wheel tests whether a candidate is a square modulo each of its primes. [Wheel count and full-size lower bound](../PrimeFactors/QuadraticNormChartWheel.lean)

The original decision applies to squarefree $N\equiv7\pmod8$. Its first chart tests whether $2y^2-N$ is an integer square for even $y$ in $(\sqrt{N/2},\sqrt{4N/7}]$. Its second tests $(u^2-N)/2$ for $u$ in $(\sqrt N,\sqrt{9N/7}]$ with $u^2\equiv N+2\pmod{16}$. An integer solution on either chart certifies that $+2$ is a square modulo $N$. For a product of distinct odd primes, that decision determines the fourth bit of the prime sum. [Decision and exact chart ranges](reading-four-sum-bits-with-two-quadratic-forms.md)

## Exactly how many coordinates pass?

Let $\ell$ be an odd prime with $\ell\nmid N$, and let $\chi$ be its Legendre symbol. Over a complete period modulo $\ell$, the exact numbers of distinct passing coordinates are

| Chart | Passing residues modulo $\ell$ |
|---|---:|
| Even $y$ | $(\ell+1-\chi(2)+\chi(2N))/2$ |
| Odd $u$ | $(\ell+1-\chi(2)+\chi(N))/2$ |

Zero counts as a square. To see why the two answers differ, write both tests as $2t^2-b$. On the odd chart use $b=2N$, which multiplies the original radicand by the invertible square $4$. The character sum of $2t^2-b$ is $-\chi(2)$, and its zeros contribute a correction of $1+\chi(2b)$. The Chinese remainder theorem multiplies the coordinate counts for distinct wheel primes. [Prime formulas and CRT proof](../PrimeFactors/QuadraticNormChartWheel.lean)

Each prime retains at least $\sqrt\ell$ residues, so each complete wheel period retains at least $\sqrt W$. The even chart has length at least $2^{1017}+2^{128}$ **in even-coordinate steps** for every $N\ge2^{2047}$. Dropping the partial last period leaves at least $2^{1017}$ steps, with a guaranteed passing fraction of at least $2^{-64}$. This gives the $2^{953}$ floor without any statistical assumption. When $N$ is squarefree, $N\equiv7\pmod8$ and $+2$ is a nonsquare modulo $N$, every one of those survivors is a false positive. [Finite-interval and false-positive theorems](../PrimeFactors/QuadraticNormChartWheel.lean)

## Moving the cutoff after testing modulo three

For $3\nmid N$, the modulo-three test saves work on exactly one chart. Including the original parity and modulo-eight restrictions, let $\alpha$ and $\beta$ denote the respective fractions of all integer coordinates that pass. The optimal continuous cutoffs for the remaining square checks are

| $N\bmod 3$ | Even density $\alpha$ | Odd density $\beta$ | Upper $y^2$ | Upper $u^2$ | Leading checks per $\sqrt N$ |
|---:|---:|---:|---:|---:|---:|
| 1 | $1/3$ | $1/4$ | $25N/41$ | $49N/41$ | 0.0478914 |
| 2 | $1/2$ | $1/6$ | $25N/46$ | $64N/46$ | 0.0449741 |

At a split point $N=2y^2-x^2$, the corresponding upper coordinate on the other chart is $u=2y-x$. The part of the leading count that changes with the split is $\alpha y+\beta u$. Its minimum occurs at $(\alpha+2\beta)x=2\beta y$. These coefficients concern an exhaustive scan with the adjusted real cutoffs. Integer rounding, filter setup and early stopping affect an actual run. [Weighted optimum and cutoff identities](../PrimeFactors/QuadraticNormChartWheel.lean)

## Two finite checks

For this comparison we kept the **original chart ranges fixed** and enumerated every square residue at each wheel prime. Entries count passing even and odd coordinates separately. Comparing the same ranges shows exactly what adding the prime 11 removes. [Checked finite enumeration](../PrimeFactors/QuadraticNormChartWheel.lean) · [Original case selection](../benchmarks/two-norm-sum-readings.json)

| $N$ | Before wheel | Wheel 105 | Wheel 1,155 | Exact integer solutions |
|---:|---:|---:|---:|---:|
| 568,759 | 19 even, 26 odd | 4 even, 11 odd | 2 even, 5 odd | 1 even, 1 odd |
| 830,903 | 22 even, 30 odd | 9 even, 3 odd | 5 even, 1 odd | 0 |

On 568,759 the actual witnesses are $2\cdot542^2-137^2=N$ and $803^2-2\cdot195^2=N$. On 830,903 the last surviving odd coordinate is $u=971$. Its candidate radicand, 55,969, agrees with $23^2$ modulo 1,155 and lies strictly between $236^2$ and $237^2$. [Modular witness and integer bounds](../PrimeFactors/QuadraticNormChartWheel.lean) · [Control decisions](../PrimeFactors/PositiveTwoNormScan.lean)
