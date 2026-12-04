# Can the product's character change the RH prime sum?

Suppose only the product $N=pq$ of two distinct odd primes is given. In the shorter RH proof, the finite sum over $n\equiv1\pmod N$ can be enumerated directly. Multiplying its summands by the public Jacobi symbol $(n/N)$ leaves **every term unchanged**, at every cutoff. The same holds for any Dirichlet character modulo $N$. The proof's centered remainder does contain factor information, through the coefficient $1/\varphi(N)$. Lean gives an exact threshold for the accuracy needed to distinguish two possible coefficients when the additive constant is unknown. [Local proofs](../PrimeFactors/PrimeRemainderCharacterSlope.lean) · [Bounded arithmetic controls](../tests/test_prime_remainder_character_slope.py)

## What can be calculated from the product?

Fix a public auxiliary prime $d\equiv7\pmod8$ coprime to $N$. The released sum at integer $t$ is

$$
F(t)=\sum_{\substack{1\le n\le t\\n\equiv1\pmod N}}
\Lambda(n)\bigl(1-(n/d)\bigr)(1/n-1/t).
$$

For any class $a$ and any character $\chi$ modulo $N$, one has $\chi(n)=\chi(a)$ on that entire class. The twist of the sum is therefore the original sum multiplied by $\chi(a)$. For class one the multiplier is one. This statement includes endpoints where the original sum is nonzero. Varying the class can change the underlying sum, which has to be acquired for each class. The earlier masked-sum calculation used a different progression modulus and omitted nonunits by a separate gcd test. [Released compact definitions](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/New/Endgame/PrimeError.lean#L18-L33) · [Earlier masked calculation](what-two-masked-prime-sums-reveal.md)

The released centered remainder has the form $R(t)=F(t)-\log(t)/\varphi(N)-C$, where $C$ is independent of $t$. On a log-spaced grid the second difference $R(k^2t)-2R(kt)+R(t)$ equals the directly enumerable second difference of $F$. More generally a weighted comparison with $\sum c_i=0$ satisfies

$$
\sum c_i R(t_i)=\sum c_i F(t_i)-\frac{\sum c_i\log t_i}{\varphi(N)}.
$$

If the log-weighted sum is nonzero, an independently supplied exact comparison and the finite sums determine $\varphi(N)$ by division. The sum of the hidden primes then equals $N+1-\varphi(N)$. The upstream definition involves the totient and a mean of logarithmic derivatives. The verified zero-location theorems do not supply numerical values of the remainders for a given $N$. [Readable edition, definitions of the weight, mean and remainder](https://github.com/lsernau/grh-lean/blob/72fead10/grh/src/New/Reduction/Zeros/PrimeError.lean#L35-L59) · [Independent verification record](https://math.mit.edu/~drew/shortgrh/)

## How much precision could more endpoints buy?

Suppose $F$ is available exactly and each independent reading of $R$ has an absolute error bounded by $e$. Take any endpoints with $L\le\log t\le H$. For two positive candidate totients $u<v$, all the readings, even a whole continuum of them, can agree with both affine models for some choices of the unknown constants exactly when

$$
e\ \ge\ \frac{(H-L)(v-u)}{4uv}.
$$

Place the two affine graphs so that they cross at the midpoint of the log interval. Their maximum separation on the whole interval is then $(H-L)(v-u)/(2uv)$. Reporting their midpoint costs each graph half that separation. Conversely, their differences at the two extreme endpoints are separated by $(H-L)(v-u)/(uv)$ independently of the intercept. Those two endpoints alone attain the threshold. This result uses a worst-case absolute error allowance per reading. Other structural information about the error or the totient can help. [Sharp overlap theorem](../PrimeFactors/PrimeRemainderCharacterSlope.lean)

## What if we count actual primes in the progression?

The prime count in the band $X<r\le2X$, $r\equiv1\pmod N$, is an integer obtainable from $N$ alone. The progression has about $X/N$ candidate integers for a direct count. The predicted mean for candidate totient $u$ is $I/u$, where $I=\int_X^{2X}dt/\log t\le X$ for $X\ge4$. Ernvall-Hytönen and Palojärvi's GRH Corollary 2 gives an explicit error bar for each endpoint when $X\ge N\ge3$. Even the radius at the lower endpoint exceeds $\sqrt X$, so the bound obtained by subtracting counts has a larger radius. If $\sqrt X\,(v-u)\le2uv$, the two main terms already have overlapping real intervals of radius $\sqrt X$. Consequently that comparison cannot guarantee separation by disjoint error bars uniformly below

$$
X>\left(\frac{2uv}{v-u}\right)^2.
$$

This necessary horizon applies to this error-bar comparison. A particular integer count, additional congruences, correlated errors, or a stronger estimate could distinguish candidates earlier. As an illustration, for $u,v\ge N/2$ eight apart the bound is at least $N^4/256$. At a 2,048-bit $N$ this is at least $2^{8180}$. These are candidate totients for a precision comparison. A given product has just one actual totient. [Explicit estimate, Corollary 2](https://arxiv.org/pdf/2003.01925#page=2) · [Project's explicit radius and endpoint conventions](../PrimeFactors/WideResiduePrimeSupply.lean) · [Proof for the dyadic band](../PrimeFactors/PrimeRemainderCharacterSlope.lean)

## Bounded control

For the synthetic product $28{,}907=137\cdot211$, take $d=7$. The first contributing integer in class one is the prime $1+50N=1{,}445{,}351$. Its endpoint weight vanishes at that integer and becomes positive one step later. The coefficient of its logarithm is unchanged by the Jacobi twist. At $20N,40N,80N$ the second difference is nonzero, and agrees with the uncentered calculation. Supplying the two outer centered values recovers the true totient $28{,}560$.

For candidate labels $28{,}552$ and $28{,}560$, the sharp remainder tolerance across this fourfold span is about $3.4001\times10^{-9}$. The prime-count comparison first clears its necessary horizon above $41{,}559{,}421{,}483{,}238{,}400$. Ordinary trial division meets 137 after just nine odd trials from the public balanced lower endpoint 121. [Independent finite checks](../tests/test_prime_remainder_character_slope.py)
