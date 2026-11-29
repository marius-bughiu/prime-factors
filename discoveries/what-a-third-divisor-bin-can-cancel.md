# What can a third divisor bin cancel?

At 221, three bins let us recover the prime sum with **29 rounded real readings**, down from 36 with two bins and 48 with one. The third bin lets us cancel a second independent unknown. Across the 36 products we tested, that trade gave a shorter grid eight times. Constructing the readings at 221 still visited 4,376 ordered products. Ordinary trial division found 13 in four remainder tests. [Lean identities](../PrimeFactors/TripleDivisorBin.lean) · [Measurements and complete census](../benchmarks/triple-divisor-bins.json)

## How three bins give 13 and 17

Write $\sigma(v)$ for the sum of all positive divisors of $v$. For a product $N=pq$ of two distinct primes, $c_N=\sigma(N)-N-1=p+q$. The experiment groups degrees $2\le v\le4N$ by their remainder modulo a period $M$. The bin $A_r$ is the sum of $c_v$ at the degrees with remainder $r$. A Fourier average gives the value of that bin. To choose bins, the search removes powers of 2 and 3 from each degree. It can compute the divisor sum of a remaining part that equals 1 or a prime. It keeps each other remaining part as a separate unknown and always leaves the target $N$ unevaluated. [Fourier bin identity](../PrimeFactors/DivisorGridControls.lean) · [Bin selection rules](../experiments/coupled_divisor_bins.py)

At $N=221$ and $M=56$, the two sums $\sigma(25)$ and $\sigma(95)$ enter the selected bins with identical weights. Write $X=\sigma(25)+\sigma(95)$ and $Y=\sigma(55)$. Lean checks the three equations

$$
\begin{aligned}
A_{32} &= 7234 + 15X,\\
A_{44} &= 3515 + 7X + 28Y + 7\sigma(221),\\
A_{48} &= 7523 + 15Y.
\end{aligned}
$$

Only the middle bin contains the target. Multiplying it by 15 gives coefficients $105$ on $X$ and $420$ on $Y$. Subtracting $7A_{32}$ removes the first, and subtracting $28A_{48}$ removes the second. Every rational choice of weights that cancels both unknowns is a multiple of $(-7,15,-28)$. The resulting identity is

$$
-7A_{32}+15A_{44}-28A_{48}=-185247+105c_{221}.
$$

The rounded measurements put $c_{221}$ within 0.261 of 30.014. The only even integer in that interval is 30. Since $30^2-4\cdot221=16$, the two factors are $(30-4)/2=13$ and $(30+4)/2=17$. [Checked symbolic cancellation](../PrimeFactors/TripleDivisorBin.lean) · [Exact rational intervals and independent trial split](../benchmarks/triple-divisor-bins.json)

## What it costs to find and read the three bins

The search tries every period from 1 upward. On each grid it records which unknowns occur in each bin. If an unknown occurs in only one remaining bin, cancellation forces that bin’s weight to zero. Removing it can reveal another such bin. Lean proves that this elimination preserves every possible cancellation. After elimination, the search checks whether three remaining bins cancel two independent unknown directions with all three weights nonzero and still retain the target. [Elimination proof](../PrimeFactors/TripleDivisorBin.lean) · [Search and work counters](../experiments/triple_divisor_bins.py)

| Stage at 221 | Work performed |
| --- | --- |
| Prepare degrees 2 through 884 | 3,082 divisions with remainder to remove factors of 2 and 3, then 3,763 trial remainders to classify the remaining parts |
| Search through period 56 | 49,448 assignments of a degree to a bin. The search indexed 16,263 occurrences of unknowns and removed 16,247 during elimination. Two triples reached the arithmetic test. |
| Check the selected identity independently | 47 degrees in the three chosen bins, 276 divisions with remainder to remove 2 and 3, and 84 primality-test remainders |
| Compute the 29 direct readings digitally | 4,376 ordered products, including products equal to 221, then 168 updates to combine bins and 1,624 cosine-weighted additions |
| Factor by direct trial under the same input promise | Four product remainders, at 5, 7, 11 and 13 |

The 29-reading count assumes the instrument can measure one chosen real projection at each representative of a conjugate pair of grid nodes. The projection divides the weighted signal by $7+15+28=50$. A uniform error of $\varepsilon$ in the projected readings therefore gives at most $(50/105)\varepsilon$ error in the recovered prime sum. A device that instead rounds the real and imaginary components before combining them needs 56 real component readings at 221. Its certified sum interval also isolates 30. [Rational replay of both measurement models](../benchmarks/triple-divisor-bins.json) · [Two-bin comparison](cancelling-shared-divisor-sums-between-two-bins.md)

## All 36 products

The census uses every product of two distinct primes from 5 through 31. For each input, each search tries all periods up to its first success. A single bin must resolve the target on its own. Two bins must cancel at least one shared unknown. Three bins must cancel two independent directions with all three weights nonzero. These conditions make the first success for each number of bins a separate measurement. [Census and per-product minima](../benchmarks/triple-divisor-bins.json)

| First three-bin period versus the shorter of the one- and two-bin periods | Count | Products |
| --- | ---: | --- |
| Shorter | 8 | 55, 85, 145, 155, 209, 221, 323, 713 |
| Same | 7 | 65, 91, 95, 217, 253, 437, 527 |
| Longer | 21 | 35, 77, 115, 119, 133, 143, 161, 187, 203, 247, 299, 319, 341, 377, 391, 403, 493, 551, 589, 667, 899 |

At 77 the first periods were 15, 20 and 25 for one, two and three bins, requiring 8, 11 and 13 direct readings. At 323 the periods fell from 165 to 120 to 105, requiring 83, 61 and 53 readings. The shorter three-bin grid at 323 multiplied uniform reading error by **3**, compared with **19/84** for the pair. With integer-rounded raw components its certified interval contained four even sums, **34, 36, 38 and 40**. The directly measured projection isolated 36. Thus the acquisition model and its precision affect which grid recovers a unique answer. [Control results and error bounds](../benchmarks/triple-divisor-bins.json) · [Two-bin precision](../benchmarks/coupled-divisor-bins.json)

For a 2,048-bit input, the same rules for recognizing divisor sums face a separate obstruction. On any fifty grids with periods up to $2^{40}$, at least $2^{31}$ composite remaining parts enter every bin with exactly the target’s weights. Adding a third bin on these grids gives each of those unknowns the same coefficient as the target. Isolating the target there would require additional information about the divisor sums. [Full-size theorem](../PrimeFactors/SimultaneousWheelCoreCollision.lean)
