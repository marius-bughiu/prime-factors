# When two representations give both factors

The number $530{,}683$ can be written as $x^2+xy+y^2$ in two ways with $x\ge y>0$. The pairs are $(538,291)$ and $(491,346)$. Two gcds recover **883 and 601**. The formula needs both representations. They can be found by checking possible second coordinates in this small example. For a 2,048-bit input, Lean proves that an increasing scan from one must go beyond $2^{511}$ to reach the second representation. [Lean formula and scan bound](../PrimeFactors/EisensteinNormSplit.lean) · [Independent integer checks](../tests/test_eisenstein_norm_split.py)

## How the factors appear

Suppose $N=x^2+xy+y^2=u^2+uv+v^2$, with $x\ge y>0$ and $u\ge v>0$, and the two pairs are distinct. Form the integers
$$
D=uy-xv,\qquad H=uy+xv+yv.
$$
Expanding the two forms gives $DH=N(y^2-v^2)$. The ordering and positivity give $0<|D|<N$ and $0<H<N$. For example, the norm of the pair $(xu-yv,H)$ is $N^2$, which bounds $H$. Thus $N$ divides $DH$ while neither factor in this product is itself a multiple of $N$. Both gcds are proper. If $N$ is the product of two distinct primes, they are the two primes in some order. For the example above the integers are $D=-43{,}267$ and $H=429{,}715$. [Norm composition and determinant bounds](../PrimeFactors/EisensteinNormSplit.lean)

Distinct rows in the prescribed ordering matter. For $2{,}257$ the rows $(47,1)$ and $(43,8)$ yield gcds 37 and 61. Simply swapping $(47,1)$ to $(1,47)$ yields 1 and 2,257. For $147$ the genuinely distinct rows $(7,7)$ and $(11,2)$ both give gcd 21, illustrating the role of the distinct-prime hypothesis in the complementary result. Factoring through representations by quadratic forms is classical. Our Lean statements specialize norm composition to this form and make the conditions on the input rows explicit. [Lehmer and Lehmer, 1974](https://doi.org/10.1090/S0025-5718-1974-0342458-5) · [Earlier project comparison of norm searches](scanning-signed-norm-arcs.md)

## Connection to the cubic roots

If $y$ is invertible modulo $N$, the congruence $x^2+xy+y^2=0\pmod N$ shows that $x/y$ is a root of $t^2+t+1$. The row $(47,1)$ gives 47 modulo 2,257. The row $(43,8)$ gives its second slope modulo the product. Swapping the coordinates of the second row gives 840, the residue of the second supplied base 30,181 in the class-one prime-sum example. The two gcds compare local root choices without modular division. The pinned RH proof supplies a weighted sum over prime powers in a progression. Reading two such representations from that sum is a separate acquisition problem. [One-base obstruction and two-base criterion](when-a-prime-power-in-the-rh-sum-fails-to-separate.md) · [Upstream finite sum](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/New/Endgame/PrimeError.lean#L18-L33)

## How far a direct scan must reach

Order the rows so $y<v$. Put $X=2x+y$ and $U=2u+v$. Then $3(v^2-y^2)=X^2-U^2$, and each positive trace has square at least $3N$. Distinct traces are at least one integer apart. It follows that $4N<3(v^2-y^2)^2\le3v^4$. On the example, checking each $y$ from one finds the rows at trials 291 and 346. Plain Fermat factorization independently certifies both primes in 14 midpoint trials. The full-width bound measures a scan that tests successive integer coordinates. It does not bound algorithms that obtain representations by other means. [Sequential scan theorem](../PrimeFactors/EisensteinNormSplit.lean)
