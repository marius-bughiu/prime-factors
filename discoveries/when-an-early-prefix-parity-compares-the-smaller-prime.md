# When an early prefix parity compares the smaller prime

Let N = pq with two distinct odd primes p < q. Suppose someone can supply the parity of the signed Jacobi sum through any requested integer t. **For two 1,024-bit primes, at most 1,021 such answers determine p exactly.** Every requested endpoint is at or below the integer square root of N. The reverse calculation is easy once the factors are known. This identifies the missing mathematical input. A direct scan to produce those answers already encounters p itself. [Comparison, decoder, and operation counts](../PrimeFactors/FirstPrimeJacobiComparison.lean)

## Why the answer is a comparison

At positions coprime to N a Jacobi symbol is either +1 or −1. Both contribute one to the parity. A multiple of a factor contributes zero. If t < q and t < 2p, the only possible zero among the first t positions is p. The parity therefore differs from t modulo two exactly when p ≤ t. Given p and q, inclusion–exclusion computes the parity at *any* endpoint with three quotients, namely floor(t/p), floor(t/q) and floor(t/N). [Unrestricted counting identity](../PrimeFactors/FiniteRationalPrefixAmbiguity.lean)

In the opposite direction, put s = floor(√N). It always satisfies p ≤ s < q. If the primes have width k+3 bits, then 4B ≤ p < q < 8B for B = 2ᵏ. From s² ≤ pq < 8Bp and (s−4B)² ≥ 0 one obtains s < p + 2B. Thus p is among the last B odd integers at or below s. A binary search among those odd integers needs at most k comparisons. Each one is inside the interval where the prefix parity answers the comparison correctly. At k = 1,021 this is the motivating prime width. The earlier threshold result for balanced inputs used an exact count with a variable denominator and located the larger prime. [Odd-integer search and width bound](../PrimeFactors/FirstPrimeJacobiComparison.lean) · [Earlier denominator comparison](../PrimeFactors/FractionalFreeReadings.lean)

The bits also suffice without any prior balance or prime-width assumption. Double the endpoint starting from one, clipping it at s. The first proposed endpoint that reaches p is smaller than 2p. Its parity changes, so the search has found an interval containing p before any second multiple occurs. Binary search on its odd positions completes recovery. The proof gives at most twice the bit length of p in supplied readings and works even when all answers outside the stated endpoint range are arbitrary. [Unbalanced search proof](../PrimeFactors/FirstPrimeJacobiComparison.lean)

## What it costs on actual products

| Product | Information available before searching | Supplied parities | Last position needed by a shared scan | Smaller prime |
| --- | --- | ---: | ---: | ---: |
| 600,550,121 | Both primes have 15 bits | 12 | 20,409 | 20,011 |
| 101,909 | Distinct odd primes | 13 | 128 | 101 |

Lean checks both outputs and the number of parity calls. A separate replay computes each signed symbol through the largest requested position and verifies every comparison bit. The ordinary midpoint searches took 505 and 236 tests, respectively. Their operation type differs from a parity call or an individual Jacobi evaluation. [Direct signed replay](../tests/test_first_prime_jacobi_comparison.py) · [Benchmark fixtures](../benchmarks/cases.json)

There is another public way to test an endpoint in this range. Compute the gcd of N with t factorial. Before p the gcd is one. When the parity changes the gcd equals p. Large interval products can be organized in blocks, an established approach to classical factoring. This accounts for a way to acquire the bit while also obtaining the factor on a positive answer. A cheap independent source for the bit on arbitrary large inputs remains open. [Factorial test](../PrimeFactors/FirstPrimeJacobiComparison.lean) · [Block products and evaluation costs](batch-intervals.md)
