# Reading the second square from two class groups

For **33** and **161**, the field $\mathbb Q(i,\sqrt N)$ gives the same answer. Its ordinary ideal class group has 2-rank one in both cases. Adjoining $\sqrt{-2}$ to $\mathbb Q(\sqrt N)$ gives ranks **two** and **one**, respectively. The ranks agree for 161, where $18^2\equiv2\pmod{161}$. They differ for 33, where 2 has no square root. The two products agree modulo 128, but their prime sums are 14 and 30 modulo 32. [First class-group reading](reading-a-factor-sum-bit-from-a-class-group.md) · [Second-square proof](../PrimeFactors/BiquadraticSecondSquare.lean)

This comparison works whenever $N$ is the product of two distinct odd primes and $N\equiv1\pmod8$. The two primes then have a common remainder $a$ modulo eight. Let $E=\mathbb Q(\sqrt N)$. Each rank below counts the even-order cyclic factors of the ordinary ideal class group.

| Common prime remainder $a$ | Rank of $E(i)$ | Rank of $E(\sqrt{-2})$ | Rank of $E(\sqrt2)$ | Class number of $E$ | Is $+2$ a square modulo $N$? |
| ---: | ---: | ---: | ---: | --- | --- |
| 1 | 3 | 3 | 2 or 3 | Even | Yes |
| 3 | 1 | 2 | 0 | Odd | No |
| 5 | 2 | 1 | 1 | Even | No |
| 7 | 1 | 1 | 1 | Odd | Yes |

**The two imaginary-field ranks agree exactly when $+2$ is a square.** If the first rank is two or three, it already selects the common remainder shown in the table. At rank one, a second reading settles the ambiguity. Knowing $a$ gives $p+q\equiv a^{-1}(a^2+N)$ modulo 64 when $N\equiv a^2\pmod{16}$ and modulo 128 otherwise. [Rank comparisons and both readouts](../PrimeFactors/BiquadraticSecondSquare.lean) · [Sum precision](../PrimeFactors/DyadicSquareDecisionReadout.lean)

## A reading using only real fields

Compute the rank of $E(\sqrt2)$. Zero identifies $a=3$. Two or three identifies $a=1$. **Only at rank one** is another reading needed. Then an even ordinary class number of $E$ identifies $a=5$, and an odd one identifies $a=7$. If the first square question is already known to be negative, parity of the real quartic class number alone gives the second answer. [Real-field readout](../PrimeFactors/BiquadraticSecondSquare.lean) · [Real quadratic genus formula, Lemma 2.3](https://www.numdam.org/item/10.5802/jtnb.1220.pdf#page=5)

Parity alone across all four fields leaves $a=1$ and $a=5$ tied. Every entry has even class number in both rows. For a matched example, **31,921** ($137\cdot233$) and **25,777** ($149\cdot173$) have eight-bit primes, 15-bit products and the same remainder 1,201 modulo 2,048. Both give four even class numbers. Their prime sums are 18 and 2 modulo 32. Lean proves the four-way parity tie from the genus inputs. [Four-parity theorem](../PrimeFactors/BiquadraticSecondSquare.lean)

There is also a class-field explanation. For $p,q\equiv1\pmod4$, $L=\mathbb Q(\sqrt p,\sqrt q)$ is a totally real quadratic extension of $E$. Its discriminant $(pq)^2$ is the square of the discriminant of $E$, so the relative discriminant is one. Every real place of $E$ stays real. For any number field $K$ containing $E$ but not $L$, base change gives an everywhere-unramified quadratic extension $KL/K$. The ordinary class number of $K$ is therefore even. This paper argument applies to each field in the table. [Biquadratic discriminants, Theorem 3](https://doi.org/10.4153/CMB-1970-094-8) · [Hilbert class field theorem](https://kskedlaya.org/cft/sec_hilbert.html)

## Where the ranks come from

In either base field $F=\mathbb Q(\sqrt{\pm2})$, let $t$ count the places ramified on adjoining $\sqrt N$. Each prime dividing $N$ contributes one if it stays prime in $F$, and two if it splits. There is no contribution from infinity or from 2. For the latter, Lean proves by Hensel lifting that $N\equiv1\pmod8$ has a square root in the 2-adic integers. Since $F$ has class number one, conjugation acts by inversion on ideal classes of the extension. The ambiguous class number formula thus gives rank $t-1-e$, where $2^e$ is the index of the base units that are norms of field elements. [Lemmermeyer, Theorem 1](https://arxiv.org/pdf/1309.1071#page=1) · [Hensel proof](../PrimeFactors/BiquadraticSecondSquare.lean)

Over $\mathbb Q(\sqrt{-2})$ the units are $\{1,-1\}$. At an odd ramified place a unit is a norm exactly when its residue is a square. Unramified places impose no obstruction on units. At an inert prime the residue field has $p^2$ elements, so $-1$ is a square there. Among split primes, $-1$ fails the test precisely at $p\equiv3\pmod8$. The Hasse norm theorem combines the local tests. Thus $e=1$ in the row $a=3$ and zero elsewhere. Lean takes this specialized arithmetic law as an input and checks the four values using quadratic reciprocity. [Hasse norm theorem, VIII.3.1](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=243) · [Tame Hilbert symbol, §4.1](https://www.mathi.uni-heidelberg.de/~otmar/papervenjakob/explizitreciprocityLaw.pdf#page=8)

Over $\mathbb Q(\sqrt2)$ the additional fundamental unit is $1+\sqrt2$. Azizi and Mouhib’s Theorem 1 gives $e=1$ at $a=3$ and $e=2$ at $a=7$. At $a=5$ their Theorem 2 gives $e=0$. At $a=1$ it allows $e=0$ or $1$, according to a quartic residue test. Lean takes the required portions of those theorems and the ramification count as explicit premises. Lean verifies the case distinctions, the parity conclusions and the resulting sum readouts. [Azizi and Mouhib, Theorems 1–2 and Lemma 1](https://doi.org/10.1090/S0002-9947-01-02753-2) · [Exact proof scope](../PrimeFactors/BiquadraticSecondSquare.lean)

## Certified small checks and cost

PARI/GP 2.19.1 returned one from its full `bnfcertify` check on all the fields below. The cells give cyclic factor orders, with $1$ denoting the trivial group. The two rank values allowed in the final column at $a=1$ both occur.

| $N$ | $a$ | $E$ | $E(i)$ | $E(\sqrt{-2})$ | $E(\sqrt2)$ |
| ---: | ---: | --- | --- | --- | --- |
| 33 | 3 | 1 | 2 | 2, 2 | 1 |
| 65 | 5 | 2 | 4, 2 | 4 | 4 |
| 161 | 7 | 1 | 8 | 4 | 2 |
| 697 | 1 | 6 | 6, 2, 2 | 12, 6, 2 | 6, 2 |
| 4,633 | 1 | 2 | 8, 2, 2 | 36, 2, 2 | 2, 2, 2 |
| 31,921 | 1 | 2 | 22, 2, 2 | 46, 2, 2 | 2, 2 |
| 25,777 | 5 | 2 | 16, 4 | 324 | 6 |

These calculations used only $N$ in each defining polynomial. The code also checks the two fields with base radicands $\pm2$ on every pair among the first five primes in each of the four odd residue classes modulo eight. This gives 40 products and 80 certified field computations. The prime lists choose the examples. PARI may factor integers internally. [PARI class-group certification](https://pari.math.u-bordeaux.fr/dochtml/html/General_number_fields.html#bnfcertify)

```gp
cert(f) = {
  my(b = bnfinit(f,1));
  if (bnfcertify(b) != 1, error("uncertified class group"));
  b.cyc;
}
quartic(n,d) = cert(x^4 - 2*(n+d)*x^2 + (n-d)^2);
inputs = [33,65,161,697,4633,31921,25777];
for(j=1,#inputs, n=inputs[j]; print([n,cert(x^2-n),quartic(n,-1),quartic(n,-2),quartic(n,2)]));
sets = [[3,11,19,43,59],[7,23,31,47,71],[5,13,29,37,53],[17,41,73,89,97]];
for(s=1,#sets, P=sets[s]; for(i=1,4, for(j=i+1,5, n=P[i]*P[j]; print([n,quartic(n,-2),quartic(n,2)]))));
```

At $N\equiv1\pmod8$, both new quartics have discriminant $64N^2$ and a public integral basis given by $1,u,w,uw$ with $u=\sqrt{\pm2}$ and $w=(1+\sqrt N)/2$. The expensive step is computing the class-group information for the specified field. The fixed-degree algorithm of de Boer, Pellet-Mary and Wesolowski has expected time $\exp(O(\sqrt{\log N\,\log\log N}))$ under their Hecke ERH. Lenstra and Pomerance already give an unconditional expected bound of the same subexponential type for complete factoring. The table establishes which low sum bits these field readings determine. A practical saving for balanced 2,048-bit products remains unmeasured. [Williams, Theorems 2(iii) and 3(ii)](https://doi.org/10.4153/CMB-1970-094-8) · [Class-group computation and ERH](https://arxiv.org/html/2512.01588v2#S1) · [General factoring benchmark](https://math.dartmouth.edu/~carlp/PDF/paper85.pdf)
