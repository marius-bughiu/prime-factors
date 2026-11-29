# How many prime sums survive six quadratic readings?

Knowing $N\bmod512$ already narrows the possible sum $p+q$ to **fourteen** residues when $N=pq\equiv1\pmod8$. The six plus-grid readings identify a class that leaves **two** of those residues. Knowing either factor modulo four selects **one**. These counts hold for every one of the 64 possible public product residues. The factor-of-seven reduction counts candidates in this modular problem. The work of acquiring the readings is a separate cost. [Exact modular census](../PrimeFactors/SixReadingSumPopulation.lean) · [Six readings on actual products](../PrimeFactors/SixReadingsPrimeSum.lean)

For example, when $N\equiv33\pmod{512}$, the possible sums are

$$
14,\ 34,\ 114,\ 142,\ 158,\ 222,\ 242,\ 270,\ 290,\ 354,\ 370,\ 398,\ 478,\ 498.
$$

For $33=3\cdot11$, the measured class retains 14 and 498. They are opposites modulo 512. Since both factors are 3 modulo four, their sum is 6 modulo eight, selecting 14. All eight measurement classes retain one opposite pair each, and there are seven such pairs in total. In this example two different classes retain the same pair, 158 and 354. [Label-to-sum proof](../PrimeFactors/PrimeGridSignatureClasses.lean)

## Where the fourteen come from

Every admissible factor is odd, and $pq\equiv1\pmod8$ implies $p\equiv q\pmod8$. Let $r$ be the representative of $p$ modulo 64. Then $64\mid p-r$ and $8\mid q-r$. Multiplying the differences shows that $r(p+q)\equiv N+r^2\pmod{512}$. Since $r$ is odd, it has an inverse, so one representative gives exactly one sum residue. Conversely, choosing $p=r$ and $q\equiv Nr^{-1}\pmod{512}$ realizes that entry in the modular problem. Lean counts distinct sums across the 32 choices of $r$, both before and after applying the measurement label. The sign test uses $(p+q)\bmod8=2(p\bmod4)$. [Coverage, explicit witnesses and sign test](../PrimeFactors/SixReadingSumPopulation.lean)

The witness pairs here are odd integers satisfying the product congruence. The theorem makes no claim about how many prime pairs at a chosen bit width realize those entries. The readings-to-label implication for distinct primes is established separately. [Actual prime-product theorem](../PrimeFactors/SixReadingsPrimeSum.lean)

## Some labels give more than nine sum bits

Once $N$ and the measured label are known, four of the eight labels give two opposite candidates modulo 512, three give two modulo 1024, and one gives two modulo 2048. The counts are the same for each eligible public product remainder modulo 64. These use the known product up to the modulus in question. [Precision per label](../PrimeFactors/SixReadingSumPopulation.lean)

For unequal endings modulo 64, the label identifies the two endings up to exchange and simultaneous negation. If $2^v$ is the exact power of two dividing their difference, one factor agrees with a representative $r$ modulo 64, while the other agrees with it modulo $2^v$. Their sum is consequently $\pm(r+Nr^{-1})\bmod 2^{6+v}$. The possibilities are $v=3,4,5$. In the equal-ending class the lower-precision label merges the four square roots of $N$ modulo 64. They agree up to sign modulo 32, giving modulus $32^2=1024$. A separate 35-bit reading distinguishes the two pairs of endings in that class and lifts the sum to modulus 4096. [Higher-precision diagonal measurement](which-extra-reading-separates-equal-prime-endings.md)

Each precision level is sharp for this modular model. Keeping the same label and public product, four actual residue pairs give four distinct sum classes when the modulus is doubled. The check covers every public product modulo 4096, which contains twice all three moduli. It suffices to check the witness differences at the eight base remainders modulo 64 and prove that adding a multiple of 64 to the public product preserves those differences at the comparison modulus. [Next-bit witnesses](../PrimeFactors/SixReadingSumPopulation.lean)
