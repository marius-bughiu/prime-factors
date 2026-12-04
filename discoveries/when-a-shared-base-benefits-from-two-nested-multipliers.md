# When a shared base benefits from two nested multipliers

For two cyclic groups of sizes 18 and 30, raise a uniformly chosen pair to the power 588. A subsequent cube kills exactly one coordinate for 432 of the 540 pairs. Testing the first power as well, on the **same pair**, brings that count to 504. The remaining 36 pairs have already become the identity in both groups. Every further exponent leaves them there.

## Counting a shared sample

Let the group sizes be $P,Q$, and first raise each coordinate to a common exponent $E$. Write $g=\gcd(P,E)$, $h=\gcd(Q,E)$, $r=P/g$, and $s=Q/h$. For a finite set $M$ of exponents and an element order $d$, record the subset $S_M(d)=\{k\in M:d\mid k\}$. At least one exponent kills exactly one coordinate precisely when the two subsets differ. The exact number of original pairs with this property is

$$
gh\sum_{d\mid r}\sum_{e\mid s}\varphi(d)\varphi(e)
\,\mathbf{1}_{S_M(d)\ne S_M(e)} .
$$

A cyclic image of size $r$ has $\varphi(d)$ elements of order $d$ for each divisor $d$. Every element of that image has $g$ preimages. The second group contributes its own multiplicity independently. All cuts in the menu inspect the same two orders. [Order multiplicities](../PrimeFactors/PoweredOrderCounts.lean) · [Menu theorem](../PrimeFactors/SharedMultiplierMenu.lean)

## When a middle exponent can be removed

Suppose $a\mid k\mid b$. The existing menu contains $a,b$, and each of its entries divides $a$ or is a multiple of $b$. In cyclic groups of sizes $P,Q$, with no preliminary power, put $\Delta_P(a,b)=\gcd(P,b)-\gcd(P,a)$. Inserting $k$ adds exactly

$$
\Delta_P(a,k)\Delta_Q(k,b)+\Delta_P(k,b)\Delta_Q(a,k)
$$

successful pairs. In the first term the first coordinate begins to be killed between $a$ and $k$, and the second between $k$ and $b$. The second term counts the opposite ordering. Deletion preserves the result on **every pair** exactly when both products vanish. For a common preliminary power, apply the formula to image sizes $r,s$ and multiply by the fiber size $gh$.

For sizes 12 and 18, inserting 2 into $\{1,6\}$ raises the count from 118 to 126. For sizes 8 and 5, inserting 2 into $\{1,4\}$ leaves every outcome the same. [Bounded controls](../tests/test_shared_multiplier_menu.py)

## Two entries attain the best possible coverage when the image sizes are coprime

If $\gcd(r,s)=1$, the nested menu $\{1,r\}$ succeeds on every pair except the simultaneous image identity. Raising to $r$ kills the entire first image and preserves the order of every element of the second. If the second coordinate was already the identity, the first-power test distinguishes it whenever the first coordinate is nonidentity. Exactly $PQ-gh$ original pairs succeed, and every possible menu misses the other $gh$.

For distinct primes $p<q$, the unit groups have sizes $P=p-1,Q=q-1$. With $E=pq-1$ their first-power kernels both have size $g=\gcd(p-1,q-1)$ and the residual sizes $P/g,Q/g$ are coprime. CRT identifies a separation in the groups with a proper gcd on the original unit. Choosing $r=(p-1)/g$ generally requires information about the unknown factors. The theorem supplies an exact upper bound and the conditions for attaining it.

In the selected family $p=3G+1,q=5G+1$, the supplied relation gives $r=3,s=5$. On one shared base the two tests have combined success probability $14/15$, versus the earlier best single-test probability $4/5$. Giving the tests *fresh independent bases* instead would yield $1-(1-2/5)(1-4/5)=22/25$. At $G=6$ these are the groups in the opening example, from $19\cdot31=589$. The shared-base result uses one common initial power and up to two identity comparisons in the abstract model, or up to two gcd readouts in its CRT interpretation. [Prior single-multiplier theorem](../PrimeFactors/OptimalShiftedPowerMultiplier.lean) · [Two-entry count](../PrimeFactors/SharedMultiplierMenu.lean)

A complete gcd census of the 19,440 units modulo $19{,}729=109\cdot181$ ($G=36$) gives 15,552 successes with the cube and 18,144 with the shared pair of tests. [Independent census](../tests/test_shared_multiplier_menu.py)
