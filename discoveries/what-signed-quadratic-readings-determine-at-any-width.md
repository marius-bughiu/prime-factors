# What signed quadratic readings determine at any width

Suppose two distinct odd primes have a product that is 1 modulo 8. Eight signed quadratic readings determine the last six bits of each prime, up to swapping the primes or changing both signs. Sixteen readings give seven bits per prime. Lean proves the same doubling rule at every width. Acquiring the readings is still expensive. These results explain how much factor information the observations carry and the price of extending this construction by one bit. [All-width theorem](../PrimeFactors/AllWidthNativeClassification.lean) · [Integer measurements and modular candidates](../PrimeFactors/AllWidthObservedDigits.lean)

| Bits per prime | Number of signed readings | Precision per reading | Last order |
| ---: | ---: | ---: | ---: |
| 3 | 1 | 3 bits | 0 |
| 4 | 2 | 7 bits | −2 |
| 5 | 4 | 16 bits | −6 |
| 6 | 8 | 35 bits | −14 |
| 7 | 16 | 74 bits | −30 |
| 8 | 32 | 153 bits | −62 |

For $k=d+3$ bits per prime, write $D=2^d$ and $L=8D$. Each of the $D$ readings is the sum of the two quadratic Bernoulli values at a single order, starting at zero and proceeding through the negative even integers. The input consists of the public remainder $N\bmod L$ and integer representatives of these sums modulo $2^B$, with $B=5D-d-2$. Their divisibility uses an ordinary finite identity and odd-denominator rationals. It requires no hypothesis about zeros of the zeta function. [Precision identity and binary transform](../PrimeFactors/PlusGridNewtonInversion.lean) · [Analytic assumptions elsewhere in the project](../docs/research.md)

The degree-$r$ polynomial $\prod_{j<r}(X-1-16j)$ gives an integer combination of the readings at indices zero through $r$. Divide that integer by $2^{4r+v_2(r!)+2}$ and retain its parity. Lean proves that the resulting bit equals a weighted sum of ordinary floor quotients on the factor residues. The proof uses an auxiliary power-of-two period long enough for both the coefficient precision and the requested residue width. Folding that long period gives the floor formula on $L$. The binary binomial transform then distinguishes every unordered pair of canonical residues up to simultaneous negation. The actual prime residues always match the extracted coordinates. [Finite-period proof](../PrimeFactors/AllWidthGridScale.lean) · [Floor formulas and sign symmetry](what-all-positive-grid-parities-determine.md)

For a check with unequal products, take $1529=11\cdot139$ and $9593=53\cdot181$. Both products leave remainder 121 modulo 128. The first has equal prime endings 11, the second equal endings 53. The two 16-bit words of projected parities are 41039 and 8271. Only their last bit differs. Their original signed readings at order zero are already different, 84 and 164 respectively. The sharpness example concerns the selected parity at each degree. It leaves open what other information can be extracted from the remaining bits of the measurements. [Eight small prime products and 5,460 modular pairs](../benchmarks/all-width-native-endings.json) · [Independent direct scans and Bernoulli evaluations](../experiments/all_width_native_endings.py)

At 1,024 bits per prime this sufficient schedule uses $2^{1021}$ readings. Even counting one operation per reading makes this schedule impractical. Its precise scaling gives a test for a different theory. A practical improvement must reduce the work of obtaining information about the factors from the public product.
