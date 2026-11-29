# Reading a factor-sum bit from a class group

The products **65** and **161** give the same ordinary class number, eight, in the field obtained by adjoining $i$ and the square root of the product to the rationals. Their class groups have different structures. For 65 the group is $C_2\times C_4$. For 161 it is $C_8$. This difference tells us that $-1$ has a square root modulo 65 and none modulo 161. The prime sums are respectively 2 and 14 modulo 16. [Quartic field for 65](https://www.lmfdb.org/NumberField/data/4.0.67600.2) · [Quartic field for 161](https://www.lmfdb.org/NumberField/data/4.0.414736.1)

## What to measure

Let $N=pq$ be the product of distinct odd primes. Its remainder chooses a square question. Ask whether $-1$ is a square modulo $N$ when $N\equiv1\pmod4$, whether $-2$ is a square when $N\equiv3\pmod8$, and whether $2$ is a square when $N\equiv7\pmod8$. Each answer selects the true sum $p+q$ modulo 16. The Jacobi symbol equals $+1$ in every case, so it gives the same value for either answer. [Square decisions and sum remainders](what-one-square-decision-tells-us-about-the-prime-sum.md)

Form the number field $K=\mathbb Q(i,\sqrt N)$. Its ordinary ideal class group records ideals up to multiplication by principal ideals. The **2-rank** counts the even-order factors in a decomposition of this finite group into cyclic groups. Equivalently, it is $\log_2[\mathrm{Cl}(K):\mathrm{Cl}(K)^2]$. The answer to the selected square question is **yes exactly when the 2-rank is at least two**. Lean proves the equivalence starting from Fouvry and Koymans’ published genus formula. The formula enters as an explicit hypothesis about the actual ordinary class group. [Conditional Lean theorem](../PrimeFactors/SelectedSquareClassRank.lean) · [Fouvry and Koymans, Proposition 2.5](https://www.numdam.org/item/10.5802/jtnb.1220.pdf#page=6)

Here is how the threshold arises. Write $\omega_1$ and $\omega_3$ for the counts of distinct prime divisors of $N$ equal to 1 and 3 modulo four. Let $e$ be 1 if any prime divisor equals 5 modulo eight and 0 otherwise. For odd squarefree $N\ge3$ the published rank is $2\omega_1+\omega_3-1-e$. Substituting two primes and checking their odd residues modulo eight gives the threshold in every product class. Computing the right-hand side from the unknown primes would require the very residue information sought. An independent computation of the class group provides a different way to obtain it. [Factor counts, finite cases and hypotheses](../PrimeFactors/SelectedSquareClassRank.lean)

When $N\equiv1\pmod8$, the two primes agree modulo eight. Rank three means both are 1, and rank two means both are 5. Either of those two ranks therefore answers **both** the $-1$ and $+2$ questions. With their common residue $a$ known, the sum is fixed modulo 64 if $N\equiv a^2\pmod{16}$, and modulo 128 otherwise. Rank one leaves two possibilities, both primes 3 or both 7 modulo eight. For example, 33 and 161 agree modulo 128 and both have rank one, yet only 161 has a square root of $+2$. Multiplying both by any common odd squarefree multiplier coprime to them gives equal ranks again. More generally, for any pair of distinct primes both 3 modulo four, the twisted rank depends on the multiplier alone. This obstruction applies to the 2-rank reading. [Higher-precision sum readout](../PrimeFactors/DyadicSquareDecisionReadout.lean) · [Product-independent twist formula](../PrimeFactors/BiquadraticRankTwists.lean)

This ambiguity occurs among balanced 2,048-bit inputs. Fix any residue coprime to 9,240 that equals 1 modulo eight. More than $2^{1998}$ distinct products in it give a negative answer for $-1$ and a positive answer for $+2$. More than $2^{1998}$ others give two negative answers. Each prime has 1,024 bits and the larger is between $14/13$ and $5/4$ times the smaller. For any two products from these populations, every odd squarefree multiplier coprime to both gives them identical twisted ranks. The count uses the published Bennett–Martin–O’Bryant–Rechnitzer prime estimate as an explicit additional input. [Population theorem and disjointness](../PrimeFactors/BiquadraticTwistPopulation.lean) · [Prime-progression estimate](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf#page=5)

## Independent field data

We gave PARI/GP 2.19.1 only the defining polynomial of $\sqrt N+i$ for each of nine chosen products. Its full class-group certification returned one for all nine. Each cyclic factor of even order contributes one to the rank. The root column comes from independently testing every residue through $\lfloor N/2\rfloor$, which covers both signs of every possible root. The four linked LMFDB records agree with PARI and carry the flag `used_grh: false`. We identified the fields using their quadratic subfields as several quartic fields can share a discriminant. [PARI certification semantics](https://pari.math.u-bordeaux.fr/dochtml/html/General_number_fields.html#bnfcertify)

| $N$ | Cyclic factor orders | 2-rank | Selected integer | Least root | $S\bmod16$ | LMFDB field, where checked |
| ---: | --- | ---: | ---: | ---: | ---: | --- |
| 33 | 2 | 1 | $-1$ | None | 14 | [4.0.17424.1](https://www.lmfdb.org/NumberField/data/4.0.17424.1) |
| 65 | 2, 4 | 2 | $-1$ | 8 | 2 | [4.0.67600.2](https://www.lmfdb.org/NumberField/data/4.0.67600.2) |
| 161 | 8 | 1 | $-1$ | None | 14 | [4.0.414736.1](https://www.lmfdb.org/NumberField/data/4.0.414736.1) |
| 697 | 2, 2, 6 | 3 | $-1$ | 132 | 10 | [4.0.7772944.4](https://www.lmfdb.org/NumberField/data/4.0.7772944.4) |
| 85 | 2, 2 | 2 | $-1$ | 13 | 6 | |
| 35 | 2 | 1 | $-2$ | None | 12 | |
| 51 | 2, 2 | 2 | $-2$ | 7 | 4 | |
| 55 | 4 | 1 | $+2$ | None | 0 | |
| 119 | 2, 10 | 2 | $+2$ | 11 | 8 | |

The defining polynomial used in each replay is $x^4-2(N-1)x^2+(N+1)^2$. In the four linked database records the reduced defining polynomial is $x^4+bx^2+c$, with $(b,c)$ respectively $(17,64)$, $(33,256)$, $(81,1600)$ and $(349,30276)$. These small calculations include PARI's work to initialize the number field, compute the group and certify the answer. PARI may factor integers internally. The data establish the class-group readings at these inputs.

```gp
checkrank(n) = {
  my(f = x^4 - 2*(n-1)*x^2 + (n+1)^2, b = bnfinit(f,1));
  my(d = if(n%4==1, -1, if(n%8==3, -2, 2)));
  my(roots = select(t -> (t^2-d)%n==0, [0..(n-1)\2]));
  print([n, b.disc, b.cyc, bnfcertify(b), d, roots]);
}
inputs = [33,65,161,697,85,35,51,55,119];
for(j=1, #inputs, checkrank(inputs[j]));
```

For products equal to 1 modulo four, a second test uses the parity of the **ordinary real quadratic class number** of $\mathbb Q(\sqrt N)$. It is even exactly when the selected answer is positive. Lean derives this from the real quadratic genus formula and proves the group-theoretic parity step using Cauchy’s theorem. For 33 and 65 the ordinary class numbers are 1 and 2 respectively. Their narrow class numbers are both 2. [Real quadratic theorem](../PrimeFactors/SelectedSquareClassRank.lean) · [Real field for 33](https://www.lmfdb.org/NumberField/2.2.33.1) · [Real field for 65](https://www.lmfdb.org/NumberField/2.2.65.1)

## What computing the rank costs

The input field can be constructed from the promised squarefree product. Choose $d=N$ or $-N$ so that $d\equiv1\pmod4$ and put $w=(1+\sqrt d)/2$. The four elements $1,i,w,iw$ give a basis of the full ring of integers, and the field discriminant is $16N^2$. Both facts follow by applying Williams’ biquadratic integral-basis and discriminant formulas to the radicands $-1$ and $-d$. Their determination uses the sign choice and $N$ alone. Lattice basis reduction has polynomial cost in the input length in this fixed dimension. [Williams, Theorems 2(v) and 3(ii)](https://doi.org/10.4153/CMB-1970-094-8)

Starting with the reduced basis, de Boer, Pellet-Mary and Wesolowski give an expected subexponential algorithm for the class group under the extended Riemann hypothesis for **Hecke $L$-functions over number fields**. At fixed degree the bound is $\exp(O(\sqrt{\log N\,\log\log N}))$. This is asymptotically smaller than scanning a number of norm coordinates proportional to $\sqrt N$. The pinned Riemann-hypothesis repository exports statements for the Riemann zeta function and Dirichlet $L$-functions over the rationals. The class-group algorithm also uses Hecke characters over $K$ in its random-walk estimate, so that additional hypothesis remains explicit here. [Class-group theorem and definition of ERH](https://arxiv.org/html/2512.01588v2#S1) · [Hecke-character assumption in the random walk](https://arxiv.org/html/2512.01588v2#S21) · [Pinned zero statements](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab/src/Statements.lean)

For comparison, Lenstra and Pomerance give an **unconditional** expected $\exp((1+o(1))\sqrt{\log N\,\log\log N})$ bound for finding the complete prime factorization. Harvey and Hittmeir give an unconditional deterministic $N^{1/5+o(1)}$ bit-operation bound. Neither asymptotic comparison supplies a practical running time for a balanced 2,048-bit input. The class group reveals specified low sum bits, and a competitive way to obtain those bits on such an input remains open. [Lenstra and Pomerance](https://math.dartmouth.edu/~carlp/PDF/paper85.pdf) · [Harvey and Hittmeir](https://arxiv.org/abs/2105.11105)
