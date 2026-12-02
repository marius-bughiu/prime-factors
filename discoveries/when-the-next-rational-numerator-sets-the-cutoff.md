# When the next rational numerator sets the cutoff

At width **157**, the candidate pairs **(85, 105)** and **(109, 79)** have the same product residue 133. At scale 6 their unsigned rational labels are **13/2, 1/3** and **13/3, 1/2**. The earlier quadratic criterion required a width of at least 2028. The new criterion works at 157, where both rows first disagree at site **15**. [Lean proof and arithmetic control](../PrimeFactors/OddPrefixRationalGap.lean) · [Earlier rational criterion](when-rational-factor-endings-separate-in-the-first-third.md)

The selected products $9{,}261{,}563=2{,}617\cdot3{,}539$ and $6{,}791{,}011=2{,}591\cdot2{,}621$ have the same remainder 133 modulo 314. Lean checks that their inclusive signed-prefix parities first differ at 15. Direct scans there would visit 884,862 and 648,822 terms respectively. The ordinary midpoint benchmark takes 35 and one tests on these inputs. [Measured controls](../PrimeFactors/OddPrefixRationalGap.lean)

The input consists of two proposed pairs of nonzero residues with the same product modulo an odd prime d. At the chosen integral unit scale s, fold each residue sx to its smaller unsigned magnitude and reduce that magnitude divided by s. Let M be the largest of the four reduced numerators. Let L be the larger of 3 and the largest numerator strictly below M, using 3 when every numerator equals M. Multiple fractions may share M. Whenever **L < M**, the two inequalities

    2sM < d                    2sML ≤ d(M−L)

ensure that agreement at all sites through ⌈d/3⌉ implies equality up to swapping and simultaneous negation. In particular, if every lower numerator is at most M/2 and M ≥ 6, the single linear bound **2sM < d** suffices. The quadratic condition 2sM² ≤ d implies the two displayed inequalities for every M ≥ 4. [Gap theorem](../PrimeFactors/OddPrefixRationalGap.lean)

For four distinct rational labels, choose a residue phase as in the earlier two-site test. Let j be the last site on that phase with jM < d. Then j+2s is the next site on the phase and crosses the M threshold. To see why no smaller numerator crosses, observe that

    M(j+2s)L = (jM)L + 2sML < dL + d(M−L) = dM.

Thus (j+2s)L < d. Since L ≥ 3, both sites are within the floor third. The phase makes exactly one of the maximum-numerator columns switch, even when several share that numerator. Comparing the candidate bits at the two sites selects one distinguishing reading. With repeated entire fractions the identification theorem uses the earlier flat-row result. [Two-site geometry](../PrimeFactors/OddPrefixRationalGap.lean) · [Flat-row identification](../PrimeFactors/ThirdGridFlatProfiles.lean)

In the example, M = 13 and L = 3. The first inequality holds by one. The phase t = 3 picks out denominator two because 13t−1 = 38. The two sites are 3 and 15. Both pairs predict one at 3. At 15 they predict zero and one respectively. For actual prime factors, converting a measured inclusive Jacobi-prefix parity to this reading uses the public product remainder. The estimate concerns selecting between supplied rows. The unknown factor candidates and the observed Jacobi parity still have to be obtained. [Prefix conversion](../PrimeFactors/EarlyOddGridPopulation.lean)
