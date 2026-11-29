# How many initial readings determine every even order?

Suppose two sequences have rational values with odd denominators. Write $F(t)$ for one branch and $H(t)=F(t)+G(t)$ for their sum. The index $t$ counts even orders, so $t=0,1,2$ correspond to orders $0,2,4$. At 32-bit precision, eleven consecutive readings of $F$ starting at zero and eight of $H$ determine both branches at every index, provided their forward differences have the divisibility below. An odd denominator is interpreted modulo a power of two by multiplying by its modular inverse. [Lean proof](../PrimeFactors/EvenMomentNewtonReadings.lean)

Let $c_r(F)$ be the $r$-th forward difference at zero. The hypotheses require $2^{3r+1}$ to divide $c_r(F)$ and $2^{4r+2}$ to divide $c_r(H)$, including $r=0$. Newton's formula expresses each reading as a finite sum,

$$
F(t)=\sum_{r=0}^{t}\binom{t}{r}c_r(F).
$$

The terms with $r\ge 11$ vanish modulo $2^{32}$ for $F$. The terms with $r\ge 8$ vanish for $H$. Repeated subtraction of adjacent samples gives the remaining coefficients using only the initial readings at the same precision. Subtracting the reconstructed $F(t)$ from $H(t)$ gives $G(t)$. This accounts for the work after those initial readings have been obtained. [Truncation, sample congruence and decoding](../PrimeFactors/EvenMomentNewtonReadings.lean)

| Sequence | Initial indices | Bits per scaled coefficient | Total bits |
| --- | --- | --- | ---: |
| One branch $F$ | 0 through 10 | 31, 28, 25, 22, 19, 16, 13, 10, 7, 4, 1 | 176 |
| Branch sum $H$ | 0 through 7 | 30, 26, 22, 18, 14, 10, 6, 2 | 128 |

The tuple takes at most 304 bits. Each entry stores the residue left after dividing the coefficient by its guaranteed power of two. The prefix lengths are sharp for the stated hypotheses alone. The sequences $2^{31}\binom{t}{10}$ and $2^{30}\binom{t}{7}$ first differ from zero at indices 10 and 7 respectively. Each has a single nonzero Newton coefficient and satisfies its branch's divisibility at every order. Additional relations within a particular family may reduce the required data. [Word counts and prefix-length witnesses](../PrimeFactors/EvenMomentNewtonReadings.lean)

As a small rational check, take $F(t)=2\cdot 9^t/3$ and $H(t)=4\cdot17^t/5$. Their Newton coefficients are exactly $2^{3r+1}/3$ and $2^{4r+2}/5$. Direct modular exponentiation and the truncated Newton sums give the following residues modulo $2^{32}$.

| Index | $F(t)$ | $H(t)$ | $G(t)$ |
| ---: | ---: | ---: | ---: |
| 37 | 3,069,953,990 | 3,858,195,316 | 788,241,326 |
| 100 | 480,627,478 | 2,292,953,140 | 1,812,325,662 |

## Seven pairs from two degree-seven recurrences

A second result uses extra information about the two sequences. Suppose the sum of the branches obeys a monic recurrence with roots $1,17,33,49,65,81,97$, and the difference obeys the one with roots $9,25,41,57,73,89,105$. When both recurrences hold modulo $2^{33}$, the initial seven values of each original branch at **32-bit precision** determine both branches at every later index. [Paired recurrence proof](../PrimeFactors/PairedMomentRecurrence.lean)

For each power below degree seven, let $p$ and $q$ be its coefficients in the two polynomials. Reducing the two polynomials modulo two gives the same polynomial, since all fourteen roots are odd. Thus $(p+q)/2$ and $(p-q)/2$ are integers. The update for the first branch uses these two coefficients on the respective earlier readings, adds across the seven positions and negates the result. Interchanging the two branches gives the second update. Only the supplied recurrence precision loses one bit when dividing by two. [Integral update and uniqueness](../PrimeFactors/PairedMomentRecurrence.lean)

The extra bit in this implication is necessary under the recurrence hypotheses alone. Put an identical pulse of size $2^{31}$ in both branches at any index after the initial readings. Their difference stays zero. Their sum changes by $2^{32}$, which every integer recurrence at 32-bit precision misses. Each original branch changes at that index modulo $2^{32}$. [Equal-pulse example](../PrimeFactors/PairedMomentRecurrence.lean)

## Encoding the seven pairs in 235 bits

The seven pairs admit a smaller encoding when the lower-degree grid polynomials also give divisibility. For degree $r$ from 0 through 6, take the first $r$ roots of the corresponding grid. Suppose the resulting polynomial applied to the initial samples of each signed sequence is divisible by $2^{e_r+2}$. Here $e_r=4r+v_2(r!)$ counts the guaranteed bits after dividing by four. Its seven values are 0, 4, 9, 13, 19, 23 and 28. [Encoding hypotheses and word count](../PrimeFactors/PairedGridEncoding.lean)

Write $A=(F+G)/4$ and $B=(F-G)/4$. Store the seven grid coefficients of $A$ to 30-bit precision in 114 bits, then reconstruct seven samples $A_0$ at that precision. Store the grid coefficients of $B+(A-A_0)$ to 31-bit precision in 121 bits. Adding the rounding error leaves every required divisibility intact because all seven $e_r$ are at most 28. If the second reconstruction is $B_0$, the original 32-bit samples are $2(A_0+B_0)$ and $2(A_0-B_0)$. In the second expression the first reconstruction's error is multiplied by four, so its 30 known bits suffice. Two pairs of sequences with the same 235-bit word and the stated recurrences agree at every index. [Triangular decoder and uniqueness](../PrimeFactors/PairedGridEncoding.lean)

For a rational example on those grids, take $A(t)=97^t/3+17^t/7$ and $B(t)=105^t/5-25^t/3$. Encoding the least nonnegative scaled residues and decoding the two sequences gives $(1{,}764{,}100{,}296,690{,}267{,}200)$ at index 14 modulo $2^{32}$. Direct evaluation agrees at all indices from 0 through 14. Omitting the rounding correction already changes the first branch at initial indices 0, 2 and 4.
