# How a failed Fermat trial limits the width cap

Suppose a 2,048-bit number $N=pq$ has distinct 1,024-bit prime factors $p<q$. Test the first Fermat midpoint $A_0=\lceil\sqrt N\rceil$ by checking whether $A_0^2-N$ is a square. If it is, subtract and add its square root to $A_0$ to recover both primes. If the test fails, **at least $2^{505}$ candidate integers survive any one of the five Pascal readings** in the known factor interval. Even the exact residue of $q$ at all five primes leaves at least $2^{488}$ candidates. Additional tests can reject candidates. [Lean proof](../PrimeFactors/PascalWidthFermatFloor.lean)

Write $s=\lfloor\sqrt N\rfloor$, $A=(p+q)/2$ and $b=(q-p)/2$. If the first $j$ consecutive midpoints fail, then $A\ge s+j+1$. Since $N<(s+1)^2$ and $b^2=A^2-N$, we have

$$
b^2>j(2s+j+2),\qquad q-s\ge j+2+\left\lfloor\sqrt{j(2s+j+2)}\right\rfloor.
$$

For one failed trial this puts $q$ at least $2^{512}$ integers above $s$. The interval ends at the smaller of $2^{1024}-1$ and $\lfloor\sqrt{2N-1}\rfloor$. Both endpoints are at least $q$, so the width cap preserves that span. The candidates are odd integers coprime to $M=17\cdot19\cdot23\cdot29\cdot31$. Every block of length $2M$ contains one such integer per unit residue modulo $M$. For a reading at prime $\ell$, all $5{,}322{,}240/(\ell-1)$ classes with the true residue modulo $\ell$ pass. For all five readings, at least the class of $q\bmod M$ passes. More generally, after $4^h$ consecutive misses, the two population floors rise to $2^{505+h}$ and $2^{488+h}$. [Counting lemma](../PrimeFactors/PascalIntervalMinimum.lean)

The local reading is the residue of $C$, where $C$ is the least nonnegative remainder of the binomial coefficient $\binom{N-1}{2s}$ modulo $N$. The population bounds apply even when these readings are supplied. [Reading identity](../PrimeFactors/PascalReadingCurve.lean)

For $43{,}139=179\cdot241$, the first two midpoints, 208 and 209, fail. The third gives $210^2-43{,}139=31^2$. The bound after two misses gives $q-s\ge32$, and the actual difference is 34. Here the 8-bit cap changes the selected reading prime from 31 to 29 and reduces its observed bucket from three integers to 241 alone. Across all 204 prime pairs in the small census, the width cap increases the number of singleton buckets from 88 to 141. Run `python3 -m experiments.pascal_width_cap` to reproduce the census and the separate full-width comparison. [Experiment](../experiments/pascal_width_cap.py)
