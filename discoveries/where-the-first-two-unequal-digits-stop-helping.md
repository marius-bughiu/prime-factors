# Where the first two unequal factor digits stop helping

Take 314,921 = 41 × 7,681 and 92,201 = 137 × 673. Both are 41 modulo 512. The XOR of the two prime residues is 40 modulo 512 in both cases. Numbering digits from zero, the first two positions where the factors differ are 3 and 5. The signed prime sums agree modulo 256, exactly the eight bits guaranteed by those positions. At the next bit they differ. The two sums are 42 and 298 modulo 512, both already 2 modulo 8. The parities through each cutoff from one half down to one 256th agree. [Precision theorem](precision-from-the-first-two-unequal-prime-digits.md) · [Direct character checks](../tests/test_dyadic_difference_sharpness.py)

This example belongs to a general construction. Pick **any** two positions $3\le a<b$. Let $A=2^a$, $B=2^b$ and $P=AB$. Above any chosen lower bound there are two pairs of primes with the following properties, for any fixed finite precision large enough to include those positions.

* Their product residues agree, as do the XORs of their factors, through the chosen precision. Each XOR has just bits $a,b$ in that range. Consequently all reciprocal dyadic prefix parities in that range agree.
* One prime sum is $2+A+B$ modulo $2P$. The other sum is $2+A+B+P$ modulo $2P$. The choice of sign is the same for both. The first $a+b$ bits agree and the next bit differs.

The theorem allows arbitrarily many additional measured digits and low product bits. The witnesses can change when the requested precision changes. Knowing the two indices can guarantee more than seven bits on a particular input. Among all inputs with these indices, the guaranteed precision is exactly $a+b$. [Prime construction and matching readings](../PrimeFactors/DyadicDifferenceSharpness.lean)

## How the extra bit changes

Start with the residue pairs $(1,1+A+B)$ and $(1+A+Ht,1+B+Ht)$, where $H=P/2$. The common shift $Ht$ changes neither of the two distinguished XOR digits. Subtracting the first product from the second gives

$$P\left(1+(1+A/2+B/2)t+(P/4)t^2\right).$$

The coefficient of $t$ is odd and the quadratic coefficient is even. Starting with odd $t$, a choice between $t$ and $t+2^k$ at each step makes the products agree to one more bit. The difference of the sums stays $Pt$, which is $P$ modulo $2P$. Primes in each chosen odd residue class realize the construction. This concerns the information carried by the supplied parities and a product remainder. It gives no practical method for evaluating the parities of a large product. [Lifting lemma](../PrimeFactors/DyadicPrefixSumCeiling.lean) · [General sharpness proof](../PrimeFactors/DyadicDifferenceSharpness.lean)
