# Which factors can appear in higher Pascal digits?

At $2911=41\cdot71$, the third base-2,911 digit of the difference between signed columns 6 and 3 of Pascal row 2,910 is 82. Its gcd with 2,911 gives 41. The individual third digits and the second digit of their difference each have gcd 1. On $2747=41\cdot67$ the same comparison gives third digit 932 and gcd 1. The two products were selected to exhibit different outcomes with the same smaller prime. [Integer controls](../tests/test_pascal_higher_digits.py)

For a positive integer $N$, put $S_k=(-1)^k\binom{N-1}{k}$. Choose $0\le u\le v$ and set $A=S_v-S_u$, $D=v!$. Define the integer polynomial

$$F(X)=\prod_{j=1}^v(X+j)-\frac{v!}{u!}\prod_{j=1}^u(X+j).$$

Then $DA=F(-N)$ exactly. Write $B_i=[X^i]F(X)$ and $f_i=(-1)^i B_i$. Each coefficient comes from products of denominators at the chosen columns. Equivalently, $B_i/D$ is the difference of the two order-$i$ elementary symmetric sums in the reciprocals $1/j$. Subtracting $\sum_{j<i}f_jN^j$ from $DA$ and dividing by $N^i$ always gives $f_i$ modulo $N$. The corrected reading at *any* precision thus tests a public coefficient supplied entirely by the two column indices. [Interval identity, coefficient formula and corrected reading](../PrimeFactors/PascalHigherDigits.lean)

## Why the canonical third digit can split

Suppose $N=pq$ with primes $v<p\le q$. Then $D$ is a unit modulo $N$ and $N$ divides $A$. Let $a=\lfloor A/N\rfloor\bmod N$ and $c=\lfloor A/N^2\rfloor\bmod N$. Euclidean remainders define these digits even when $A$ is negative. Modulo $N^3$ the expansion gives

$$h=\frac{Da+B_1}{N},\qquad Dc\equiv B_2-h\pmod N.$$

If $0<B_1<N$, the carry $h$ is the unique integer in $[1,D]$ satisfying $Nh\equiv B_1\pmod D$. In particular the product remainder modulo $D$ suffices to select the integer whose gcd the third digit tests. For columns 3 and 6, $D=720$, $B_1=444$ and $B_2=904$. Both inputs below are coprime to all three of those integers. [Carry and uniqueness proofs](../PrimeFactors/PascalHigherDigits.lean) · [Second-digit formula](what-a-second-pascal-digit-reveals.md)

| $N$ | $N\bmod720$ | Second digit $a$ | Carry $h$ | Third digit $c$ | Tested integer $904-h$ | Gcd |
|---:|---:|---:|---:|---:|---:|---:|
| 2,911 | 31 | 339 | 84 | 82 | 820 | 41 |
| 2,747 | 587 | 503 | 132 | 932 | 772 | 1 |

With fixed columns, one may precompute the three integer labels, take one modular inverse modulo 720, and test the selected integer directly. No Pascal coefficient is needed for either control. If the denominator has a proper gcd with the input, that gcd itself gives a factor. [Independent expansion and residue checks](../tests/test_pascal_higher_digits.py)

## A bound that covers every digit position

Let $d_i=\lfloor A/N^i\rfloor\bmod N$. Multiplication by $D$ gives carries satisfying $c_0=0$ and $D d_i=f_i-c_i+Nc_{i+1}$. Whenever every $|f_i|<N$, induction gives $0\le c_i\le D$ for all positions. The prefix coefficients are bounded by $(v+1)!$, so $|f_i-c_i|\le (v+1)!+v!$. If this is less than $p\le q$, divisibility of $d_i$ by either prime forces $f_i-c_i=0$. Since $D$ is a unit, that forces $d_i=0$. [All-position bound](../PrimeFactors/PascalHigherDigits.lean)

For two 1,024-bit primes, every nonzero digit of every signed-column difference through column **169** has gcd 1. This covers arbitrarily high supplied precision, either ordering of the primes with the smaller one called $p$, and every ordered pair of columns $0\le u\le v\le169$. The bound $170!+169!$ has 1,020 bits. At column 170 the analogous bound has 1,027 bits, so this estimate alone stops deciding the outcome. It gives no running-time improvement for factoring general large products. [Kernel-checked cutoff](../PrimeFactors/PascalHigherDigits.lean) · [Endpoint and finite replay](../tests/test_pascal_higher_digits.py)
