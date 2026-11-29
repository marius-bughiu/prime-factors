# How much can identical Euler factors hide about a class number?

The imaginary quadratic fields of discriminants $-9167$ and $-11663$ have ordinary class numbers **54 and 58**. Their Euler factors agree at every prime through 23. Both discriminant magnitudes have fourteen bits and each is the product of two seven-bit primes. Thus even at a shared width these local observations can leave the class number ambiguous modulo eight. The first prime to distinguish the fields is 29. [Checked prime symbols, decompositions and reduced-form counts](../PrimeFactors/EulerReadingsClassNumber.lean)

| Discriminant | Factorization of its magnitude | Splitting primes through 23 | Inert primes through 23 | Ordinary class number |
| --- | --- | --- | --- | --- |
| $-9167$ | $89\cdot103$ | 2, 3, 17 | 5, 7, 11, 13, 19, 23 | 54 |
| $-11663$ | $107\cdot109$ | 2, 3, 17 | 5, 7, 11, 13, 19, 23 | 58 |

At an unramified prime $\ell$, the Euler factor of the quadratic Dirichlet $L$-function is $(1-\chi(\ell)\ell^{-s})^{-1}$. The character is $+1$ for a splitting prime and $-1$ for an inert one. At 2 both discriminants satisfy $D\equiv1\pmod8$. For both fields Lean counts all primitive reduced positive forms up to $a\le\lfloor\sqrt{|D|/3}\rfloor$. Gauss's correspondence identifies these counts with the ordinary class numbers. [Reduced forms and ideal classes, Sutherland §10.2](https://math.mit.edu/~drew/sutherland-phd.pdf) · [Finite count used here](../PrimeFactors/DyadicGenus.lean)

Multiplying a shared estimate by $\sqrt{|D|}$ accounts for the usual size term in Dirichlet’s formula. Even after that adjustment, the normalized class numbers are about $0.56400$ and $0.53706$, differing by a factor greater than $21/20$. One common multiplier therefore makes a relative error greater than $1/41$ (about 2.44%) on at least one field. The comparison uses exact squared inequalities. [Relative-error proof](../PrimeFactors/EulerReadingsClassNumber.lean)

## A fixed prime list admits arbitrarily large answers

Fix a prime bound $B$ and any desired class-number lower bound $H$. There exist two distinct primes $p<q$, both exceeding any specified threshold, for which **every prime through $B$ splits** in $\mathbb Q(\sqrt{-pq})$ and the ordinary class number exceeds $H$. In particular an estimator that only receives this fixed list of Euler factors has unbounded additive error on its all-split observation as the discriminant grows. This theorem allows the discriminant size to vary. An estimator given its magnitude or additional global information has further inputs. [Prime-progression construction, count and class-number interface](../PrimeFactors/EulerReadingsClassNumber.lean)

Choose $k=H+1$ and $M=8(\max(B,k))!$. Dirichlet's theorem supplies $p\equiv1\pmod M$ and then $q\equiv-1\pmod M$. Take $p$ large enough that $N=pq\ge4k^2$. The discriminant $-N$ is fundamental and equals one modulo 8 and every odd prime through $B$. For each $1\le a\le k$, put $c=(N+1)/(4a)$. This is an integer and $c>a$. The forms $[a,1,c]$ and $[a,-1,c]$ are primitive, have discriminant $-N$ and are reduced. Both signs are canonical for $a>1$, while $a=1$ contributes one class. The finite count is therefore at least $2k-1$. [Mathlib’s Dirichlet theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/PrimesInAP.html#Nat.forall_exists_prime_gt_and_eq_mod) · [Checked row bound](../PrimeFactors/EulerReadingsClassNumber.lean)

Lean proves the prime existence and the unbounded reduced-form count using its standard axioms. The theorem about the field ideal class number takes Gauss's reduced-form correspondence as an explicit input. No zero-location estimate enters. The existence proof gives neither a prescribed bit width nor a density for the constructed prime pairs. [Class-number hypotheses](../PrimeFactors/EulerReadingsClassNumber.lean)
