# The exact denominator for products of distinct reciprocals

The second symmetric coefficient of $1,1/2,\ldots,1/10$ contains 45 terms $1/(ij)$ with $i<j$. Their least common denominator is **151,200**. Squaring the least common multiple of the ten integers gives 6,350,400. The smaller number clears every term because an index cannot be used twice. Adding the terms gives $177133/50400$, whose reduced denominator is smaller still. [Lean proof](../PrimeFactors/PascalSubsetDenominator.lean) · [Integer and rational checks](../tests/test_pascal_subset_denominator.py)

Write $L(t)=\operatorname{lcm}(1,\ldots,t)$ with $L(0)=1$. For any $v,r\ge0$, the least common multiple of every product of at most $r$ distinct integers in $[1,v]$ is

$$D_r(v)=\prod_{j=1}^r L(\lfloor v/j\rfloor).$$

For a fixed prime $\ell$, the $j$-th largest valuation of an integer from $1$ to $v$ is $\lfloor\log_\ell(\lfloor v/j\rfloor)\rfloor$ when $j\le v$. Indeed, at least $j$ integers are divisible by $\ell^t$ exactly when $j\ell^t\le v$. Summing these largest valuations yields the exponent of $\ell$ in $D_r(v)$, with zero terms after $j=v$. A different subset may attain the maximum for each prime. The Lean proof establishes divisibility for every allowed product and necessity for every common multiple. For $r\ge v$ the result is $v!$. [Valuation, attaining subsets and leastness](../PrimeFactors/PascalSubsetDenominator.lean)

For the isolated second coefficient $E_2(v)=\sum_{1\le i<j\le v}1/(ij)$, the universal denominator is $L(v)L(\lfloor v/2\rfloor)$. Multiplying $E_2(v)$ by it gives an integer that also bounds every similarly scaled positive subsum. This upper bound remains below $2^{1023}$ through $v=466$. Using $L(v)^2$ gives the same guarantee only through 352. At 467 the bound has 1,029 bits while the full coefficient’s reduced numerator still has only 1,016 bits. These counts apply to the isolated quadratic coefficient. Recovering it from a Pascal entry requires accounting for the lower-order terms. [Exact cutoff computation](../tests/test_pascal_subset_denominator.py)

For a selected bounded control, $259{,}435{,}433=16{,}103\cdot16{,}111$ is coprime to $D_2(10)$. Multiplying $E_2(10)$ by that denominator gives 531,399 and taking its gcd with the product gives 16,103. This example deliberately uses a prime dividing the fixed numerator. Testing the reduced numerator 177,133 gives the same factor directly. [Direct rational control](../tests/test_pascal_subset_denominator.py)
