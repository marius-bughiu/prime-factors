# Counting adjacent square-sign sites

Fix a prime `p ≡ 3 mod 4`. Choose either the squares modulo `p`, or zero together with the nonsquares. Count a vertex `t` whenever both `t−1` and `t` belong to the chosen set. A vertex has an outgoing edge when `t+1` also belongs. All indices wrap around modulo `p`.

The two signs give exactly the same counts. Write `χ(2)` for the Legendre symbol of two modulo `p`. [Lean proof](../PrimeFactors/SignedRowRunCounts.lean)

| Quantity per sign | Exact count | At `p=7` | At `p=11` |
| --- | --- | ---: | ---: |
| Vertices | `(p+1)/4` | 2 | 3 |
| Edges | `(p−1+2χ(2))/8` | 1 | 1 |
| Vertices with no outgoing edge | `(p+3−2χ(2))/8` | 1 | 2 |

Reflection changes every nonzero square into a nonsquare because `−1` is a nonsquare. It fixes zero. Adding the two signs' indicators cancels all odd powers of the character in the expansion. Every correlation of two distinct sites sums to −1. For a triple, the endpoint centered at zero has opposite nonzero neighbors. The other two endpoints each contribute a correction determined by `χ(2)`. [Reflection and endpoint identities](../PrimeFactors/SignedRowRunCounts.lean) · [Finite two-site correlation](../PrimeFactors/PhaseCharacters.lean)

Earlier work counted consecutive triples among the nonzero residues. Monzingo's Theorem 1 gives `(p−3)/8` per sign when `p ≡ 3 mod 8` and `(p−7)/8` when `p ≡ 7 mod 8`. Including zero adds one triple per sign in the latter case. This convention explains why there is an edge at `p=7`. [Monzingo, *On the Distribution of Consecutive Triples of Quadratic Residues and Quadratic Nonresidues and Related Topics* (1985)](https://www.fq.math.ca/Scanned/23-2/monzingo.pdf)

## What changes at four sites

A direct census checked both signs over all 87 qualifying primes below 1,000. For four consecutive sites and `p>3`, it additionally checked the expansion

```text
16 × four-site count =
    p − 6 + Σₜ χ(t(t+1)(t+2)(t+3)) + 2(1+χ(2))(1+χ(3)).
```

All six pair terms again sum to −1, but a product of four characters now survives. At primes 7 and 31, the symbols at 2 and 3 coincide while the quartic sums are −1 and −9, respectively. Their four-site counts are 0 and 1. The four-site checks are bounded numerical evidence. Lean proves the vertex, edge and end counts for all qualifying primes. [Independent residue census](../tests/test_signed_row_run_counts.py)
