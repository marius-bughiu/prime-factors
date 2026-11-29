# When uncancelled divisor terms sum to zero

At $N=437=19\cdot23$, subtracting one modular bin from another leaves 109 other composite numbers with nonzero weights. Their actual contributions add to exactly zero. We found these two bins by computing the divisor sums and looking for a match. Reusing them at a product with the same residues leaves an error of 1,017,524. [Exact replay and selection procedure](../experiments/periodic_wheel_controls.py) · [Recorded measurements](../benchmarks/periodic-wheel-controls.json)

The bins collect the coefficients $c_d=\sigma(d)-d-1$ through degree $4N$. The first takes degrees congruent to 6 modulo 13. The second takes degrees congruent to 7 modulo 12. At each degree $d=hx$, remove all powers of 2 and 3 into $h$. The remaining divisor sum enters with weight $\sigma(h)$ because $h$ and $x$ are coprime. The public part accounts for $-d-1$ and the terms where $x$ is 1 or prime. The table shows what remains from composite $x$ other than the target. [Bin construction](../experiments/coupled_divisor_bins.py) · [Lean proof for the wheel weights](../PrimeFactors/WheelCoreCollision.lean)

| After subtracting the second bin | $437=19\cdot23$ | $3713=47\cdot79$ |
| --- | ---: | ---: |
| Weight on the target divisor sum | 7 | 7 |
| Other composites with positive weight | 45 | 526 |
| Other composites with negative weight | 64 | 655 |
| Sum of their positive contributions | 73,448 | 7,314,980 |
| Sum of their negative contributions | −73,448 | −6,297,456 |
| Net contribution from those composites | **0** | **1,017,524** |

At 437 the two bins contain 75,318 and 12,088. Their difference of 63,230 equals the public part, 59,870, plus seven times $\sigma(437)=480$. This gives $p+q=480-437-1=42$. At 3,713 the target keeps weight seven because the two products agree modulo 156. The 437 equality alone gives no way to predict the other composites’ total from the new product. Both measurements were checked by independently summing every ordered proper divisor pair. [Complete bin totals](../benchmarks/periodic-wheel-controls.json)

## Moving the degree cutoff

At $N=41{,}989=199\cdot211$ with period 5, nine constructed composite numbers between $4N/5$ and $N$ have the target’s entire bin column at cutoff $4N$. The nearest of the nine is 41,509. At cutoff 41,508, that number and the target are both absent. At 41,509 it appears and the target is still absent, distinguishing all nine from the target. Raising the cutoff to $N$ puts all nine back in the same bin as the target. [Cutoff measurements](../benchmarks/periodic-wheel-controls.json) · [Exact cutoff criterion](../PrimeFactors/VariableWheelCutoff.lean)

Summing all bins at cutoff $N$ gives 568,468,179. At $N-1$ the sum is 568,467,769. Subtracting yields $410=199+211$. The direct evaluator used 203 rows for each prefix. Only row 199 changed its endpoint, since $\lfloor N/a\rfloor$ differs from $\lfloor(N-1)/a\rfloor$ exactly when $a$ divides $N$. [Checked prefix and row identities](../PrimeFactors/VariableWheelCutoff.lean) · [Bounded replay](../experiments/periodic_wheel_controls.py)
