# Which Lucas parameters always pass?

For an odd input $N>1$, choose integers $P,Q$, set $D=P^2-4Q$, and form the sequence $U_0=0$, $U_1=1$, $U_{j+2}=P U_{j+1}-Q U_j$. The ordinary scalar Lucas test asks whether $N$ divides $U_{N-(D/N)}$, with $(D/N)$ the Jacobi symbol. Four parameter families make the tested term **exactly zero as an integer** for every odd $N$ with $(D/N)\ne0$. All other families give a nonzero integer at that index. The test can still pass when the nonzero integer happens to be divisible by $N$. [Exact classification at the public index](../PrimeFactors/VariableLucasUniversalPass.lean)

| Parameter condition | Index with an integer zero | Why that index divides the public test index |
|---|---:|---|
| $P=0$ | 2 | For odd $N$, both $N-1$ and $N+1$ are even. |
| $P^2=Q$ | 3 | The discriminant is $-3P^2$. The sign of $(-3/N)$ is determined by $N\bmod 3$. |
| $P^2=2Q$ | 4 | The discriminant is $-P^2$. The sign of $(-1/N)$ is determined by $N\bmod 4$. |
| $P^2=3Q$ | 6 | Write $P=3c$, $Q=3c^2$. The discriminant is $-3c^2$, and the test index is divisible by both 2 and 3. |

The condition $(D/N)\ne0$ lets the square factors drop out of the Jacobi symbol. Any integer zero of this recurrence repeats at every multiple of its index. The proof covers composite moduli with repeated prime factors as well as semiprimes. [Character and recurrence proofs](../PrimeFactors/VariableLucasUniversalPass.lean)

## Why the list ends there

With $Q$ and $D$ nonzero, a vanishing $U_j$ for $j>0$ forces $w^j=1$ for the quotient $w$ of the two characteristic roots. The number $w+w^{-1}=P^2/Q-2$ is rational and an algebraic integer, hence an integer. Its absolute value is at most two because $|w|=1$. The endpoints correspond to $P=0$ or $D=0$. In the repeated-root case $2^{j-1}U_j=jP^{j-1}$, so the positive-index terms are nonzero if $P\ne0$. For $Q=0$ and $P\ne0$ the terms are $P^{j-1}$. These identities leave the three interior values in the table. [Algebraic integer proof and boundary cases](../PrimeFactors/VariableLucasDegeneracy.lean)

The squarefree part of the discriminant alone can overexclude parameters. At $N=25$, both $(P,Q)=(1,1)$ and $(1,7)$ select index 24. Their discriminants are $-3$ and $-27$. The first sequence gives zero. The second gives $U_{24}=5{,}268{,}188{,}640\equiv15\pmod{25}$ and fails. Shallue and Webster discuss excluding whole quadratic fields in their search for challenge pseudoprimes. Their paper also gives the usual scalar test, the rank of apparition, and the logarithmic arithmetic-operation cost of modular evaluation. The Lean results here check the narrower condition on the specified pair of parameters. [Checked example](../PrimeFactors/VariableLucasUniversalPass.lean) · [Shallue and Webster, §2](https://msp.org/obs/2019/2-1/obs-v2-n1-p25-s.pdf#page=4)

## What a nonzero pass tells us

Suppose $N=pq$ with distinct odd primes and neither prime divides $QD$. Let $g=\gcd(p-(D/p),q-(D/q))$. The ordinary scalar test passes **if and only if** $N\mid U_g$. At each prime the zero indices are multiples of the order of the quotient of the two characteristic roots. Each local order divides the corresponding signed prime index. Multiplicativity of the Jacobi symbol makes the order divide the partner's signed index as well when the product passes. The modular test is computable from $N,P,Q$; computing $g$ by this formula uses the individual primes. [Variable-parameter rank proof](../PrimeFactors/VariableLucasRank.lean)

For $N=39=3\cdot13$, the choices $P=-3,Q=-2$ give $D=17$, test index 40, and $g=4$ with $U_4=-39$. For $N=15=3\cdot5$, the choices $P=-3,Q=7$ give $D=-19$, test index 16, and $U_4=15$. Both are nonzero passes. Changing parameters to $(cP,c^2Q)$ with $\gcd(c,N)=1$ preserves the Jacobi index and every scalar divisibility result because the positive-index term is multiplied by $c^{j-1}$. Such rescalings furnish identical pass information. [Signed controls](../PrimeFactors/VariableLucasRank.lean) · [Scaling identity](../PrimeFactors/VariableLucasDegeneracy.lean)
