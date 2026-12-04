# Crossing two signed digit groups to recover both primes

On a constructed 2,048-bit product, **every single signed-digit group and every cyclic interval at every stride missed both primes**. Reading two groups together found both 1,024-bit primes after 616 digit additions, 41 group-pair tests and **one exact multiplication**. The search used only the product. Each prime deliberately had all but one of its signed digits on a stride-16 grid. The two exceptional digits broke grid alignment in both primes. [Two-group search](../experiments/crossed_signed_groups.py) · [Full-width inputs, counters and expected primes](../benchmarks/crossed-signed-groups.json)

## How to put the pieces back together

Write $p=A+a2^u$ and $q=B+b2^v$, where $A,B$ are positive odd integers and $a,b$ are signs. Suppose two groups of the public signed product have sums $S=a2^u B$ and $T=b2^v A$. Let $\operatorname{step}(x)$ be the largest power of two dividing $|x|$, with the sign of $x$ attached. Let $\operatorname{odd}(x)$ be the positive odd part of $|x|$. Then

$$p=\operatorname{odd}(T)+\operatorname{step}(S),\qquad q=\operatorname{odd}(S)+\operatorname{step}(T).$$

One group supplies the main part of a prime, and the other supplies its missing signed power. A public search can try both groups in a fixed order and check the product. Lean proves sufficient conditions for the two equalities before ever inspecting the final product digits. The signed expansions for $A,B$ lie on a grid, and the normalized digits of $AB+ab2^{u+v}$ have a gap around both exceptional residue classes. Their three component expansions then merge without changing either selected class. A separate theorem covers a mixed term visible in its own group. [Protected groups and exact reconstruction](../PrimeFactors/SignedCrossedDigitGroups.lean)

A small example is $12{,}707=131\cdot97=(127+4)(129-32)$. At stride seven the three nonempty groups are $16{,}255$, $516$, and $-4{,}064$, each coprime to the product. The odd part of $-4{,}064$ is 127 and the signed power of two in 516 is $+4$, giving 131. Reversing the groups gives $129-32=97$. [Kernel-checked example](../PrimeFactors/SignedCrossedDigitGroups.lean)

## What happened on the two full-size controls?

| Constructed inputs | First successful groups | Group-pair tests | Digit additions | Candidate products checked |
| --- | ---: | ---: | ---: | ---: |
| 12 and 14 digits, mixed term separate at stride 16 | stride 16, residues 5 and 9 | 419 | 1,290 | 1 |
| 12 and 14 digits, mixed term joins the regular part | stride 8, residues 3 and 5 | 41 | 616 | 1 |

In the second example the exceptions are $+2^{741}$ and $-2^{779}$. Their product has exponent 1,520, a multiple of 16. The jointly normalized regular part occupies offsets 0, 1, and 2 modulo 16. The two protected sums remain visible even after reducing the stride to eight. Requiring a separate group for the mixed term misses this input throughout the fixed search menu. In the first example, intervals already split the product at stride eight, while every singleton at every stride misses on both examples. [Fixtures and counts](../benchmarks/crossed-signed-groups.json)

The large primes were selected independently within the stated families before testing the product. The regular words have units $+1$, leading term $+2^{1024}$, and nine or eleven signed interior positions drawn from multiples of 16 between 528 and 1,008. The search tries strides 2 through 16 and all pairs of occupied nonzero residues, with a final width and product check. To verify the all-interval comparison independently after recovery, the receipt compares prefix sums modulo each recovered prime. In the second control 169,125 occupied prefix positions across all relevant strides yielded no pair separated by a successful interval. Strides beyond the leading position only give ordinary intervals or their complements. [Search, full-width comparison and certificates](../experiments/crossed_signed_groups.py)

## How often could this formula work?

For uniformly selected distinct 1,024-bit primes conditioned on an actual 2,048-bit product, the share on which **the two formula outputs are the two primes** is below $2^{-380}$ across every stride and choice of groups. At fixed stride 16 it is below $2^{-1800}$. Even asking for only one prime output and obtaining its companion by division has a separate bound below $2^{-186}$ across all strides of at least two. These bounds cover incidental outputs as well as primes satisfying the grid construction. [Population bounds](../PrimeFactors/SignedCrossedGroupPopulation.lean)

The reason is visible in the formula. Stripping the lowest binary power from a group leaves a signed sum at multiples of the stride. Adding one signed power can only produce a member of a limited set of residues modulo $2^{1024}$. Higher positions disappear in that modulus, and the factor width identifies the candidate in the upper half. In the width-four-through-ten census with full-width products, 19 of 2,472 eligible prime pairs split; seven of the 19 escaped every cyclic interval at every stride. [Exhaustive small census](../experiments/crossed_signed_groups.py)
