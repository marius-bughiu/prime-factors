"""Exact ranks of zero-split residuals on two fixed synthetic semiprimes.

The full-width rank is counted from the product and interval without
performing the exponentially many candidate square tests. Previously
certified primes identify the true endpoint for the retrospective rank.
Run python3 -m experiments.binary_split_rank_block.
"""
import argparse
from collections import Counter
from itertools import combinations
from math import isqrt
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from experiments.binary_split_square import BorrowTable, interval, split_cost
from experiments.sparse_complement_receipt import trace_witness
from scripts.factor import primes_through, render_certificate, verify_file

ROOT = Path(__file__).resolve().parents[1]
BENCHMARKS = ROOT / 'benchmarks'
PROOF = ROOT / 'build/site/proofs/binary-split-rank-crossed-2048.lean'


def submasks_below(mask, bound):
    """Count submasks less than bound, including zero when bound is positive."""
    count = 0
    boundary_allowed = True
    for bit in reversed(range(bound.bit_length())):
        allowed = (mask >> bit) & 1
        digit = (bound >> bit) & 1
        # Both possible low bits extend a smaller prefix if both are allowed.
        # The exact boundary contributes its zero extension when digit is one.
        count = (1 + allowed) * count + boundary_allowed * digit
        boundary_allowed = boundary_allowed and digit <= allowed
    return count


def through(amount, end, modulus):
    """Count accepted nonnegative R through end on R ≡ −2 (mod modulus)."""
    residue = modulus - 2
    if end < residue or residue & ~amount:
        return 0
    return submasks_below(amount // modulus, (end - residue) // modulus + 1)


def greatest_submask(mask, cap):
    """Greatest submask at most cap, found at its highest forbidden bit."""
    forbidden = cap & ~mask
    if not forbidden:
        return cap
    pivot = 1 << (forbidden.bit_length() - 1)
    return cap - cap % (2 * pivot) + mask % pivot


def upper_residual(n, width, modulus):
    """Greatest zero-cost residual under the width cap for the N ≡ 7 mod 8 controls."""
    cap = 2**width - 1
    high = cap + n // cap - 2
    residue = modulus - 2
    assert n % 8 == 7
    return modulus * greatest_submask((n - 1) // modulus, (high - residue) // modulus) + residue


def cross_readout(n):
    """The one-square trial for the fixed 2048-bit synthetic control."""
    assert n.bit_length() == 2048
    midpoint = (upper_residual(n, 1024, 8) + 2) // 2
    delta = midpoint**2 - n
    gap = isqrt(delta)
    if gap**2 != delta:
        raise ValueError('The selected public residual misses this product')
    return sorted([midpoint - gap, midpoint + gap])


def paired_primes():
    p = 2**1024 - 2**718 + 1
    q = 2**1024 - 2**924 - 2**719 - 2**657 - 1
    for prime, file, case in (
            (p, 'signed-trinomial-products', 'signed-trinomial-second-2048'),
            (q, 'sparse-complement-positions', 'sparse-complement-low-2048')):
        rows = json.loads((BENCHMARKS / (file + '.json')).read_text())
        recorded = next(row for row in rows if row['id'] == case)
        factors = list(map(int, recorded['factors']))
        assert prime in factors and factors[0] * factors[1] == int(recorded['n'])
    return p, q


def control_rank():
    for mask in range(128):
        for bound in range(132):
            subsets = [r for r in range(bound + 1) if r & ~mask == 0]
            assert submasks_below(mask, bound) == len(subsets) - int(subsets[-1] == bound)
            assert greatest_submask(mask, bound) == subsets[-1]


def panel(p, q):
    n = p * q
    amount = n - 1
    low, high = interval(n)
    true = p + q - 2
    first_width = (n.bit_length() + 1) // 2
    assert min(p, q).bit_length() == max(p, q).bit_length() == first_width
    # Tighter public upper bound when the widths of both factors are given.
    # x + n/x increases above sqrt(n), and q <= 2^first_width - 1.
    upper_factor = 2**first_width - 1
    width_high = min(high, upper_factor + n // upper_factor - 2)
    assert low <= true <= width_high <= high and split_cost(amount, true) == 0
    block_width = min((n + 1) & -(n + 1), (true + 2) & -(true + 2),
                      1 << ((true - low + 4).bit_length() - 1))
    assert true % block_width == block_width - 2
    start = true - block_width + 4
    assert low <= start
    print(f'{n.bit_length()}-bit product, terminal block width 2^{block_width.bit_length() - 1}')
    for modulus in (4, 8):
        def count(left, right):
            return through(amount, right, modulus) - through(amount, left - 1, modulus)
        total = count(low, high)
        rank = count(low, true)
        final_block = count(start, true)
        reverse = count(true, width_high)
        matched_fermat = (true - (low + (modulus - 2 - low) % modulus)) // modulus + 1
        assert final_block == block_width // modulus
        residue = modulus - 2
        upper_trial = modulus * greatest_submask(amount // modulus,
                                                (width_high - residue) // modulus) + residue
        midpoint = (upper_trial + 2) // 2
        half_gap = isqrt(midpoint * midpoint - n)
        assert low <= upper_trial <= width_high and midpoint**2 - half_gap**2 == n
        assert {midpoint - half_gap, midpoint + half_gap} == {p, q}
        reverse_fermat = (width_high - true) // modulus + 1
        assert reverse == 1
        if modulus == 4:
            assert BorrowTable(amount, low, high, 0).total == total
            assert BorrowTable(amount, low, true, 0).total == rank
        if first_width < 32:
            direct = [r for r in range(low, high + 1) if r % modulus == modulus - 2
                      and split_cost(amount, r) == 0]
            assert total == len(direct) and rank == direct.index(true) + 1
            hits = [r for r in direct if isqrt(((r+2)//2)**2-n)**2 == ((r+2)//2)**2-n]
            assert hits == [true]
        print(f'  mod {modulus}: matched Fermat rank {matched_fermat}, split rank {rank}, '
              f'total {total}, terminal block {final_block}, '
              f'reverse split rank with known widths {reverse}, '
              f'matched reverse Fermat rank {reverse_fermat}')


def census():
    """Compare the first trials on the whole eligible ten-bit N ≡ 7 mod 8 population."""
    counts = Counter()
    primes = [p for p in primes_through(1023) if p >= 512]
    for p, q in combinations(primes, 2):
        n = p * q
        if n.bit_length() != 20 or n % 8 != 7:
            continue
        low, high = interval(n)
        high = min(high, 1023 + n // 1023 - 2)
        first = low + (-2 - low) % 8
        last = high - (high + 2) % 8
        # Apply the same two public bounds to the split and Fermat trials.
        trial = 8 * greatest_submask((n - 1) // 8, (high - 6) // 8) + 6
        true = p + q - 2
        counts['pairs'] += 1
        counts['zero_possible'] += split_cost(n - 1, true) == 0
        counts['split_trials'] += trial >= low
        counts['split_hits'] += trial == true
        counts['lower_hits'] += first == true
        counts['upper_hits'] += last == true
        counts['split_only'] += trial == true and true not in (first, last)
    assert counts == {'pairs': 435, 'zero_possible': 21, 'split_trials': 58, 'split_hits': 4,
                      'lower_hits': 215, 'upper_hits': 112, 'split_only': 1}
    print('10-bit complete panel:', dict(counts))


def check_certificate(n, factors, *, output=PROOF):
    """Join independently generated predecessor- and successor-order prime proofs."""
    if len(factors) != 2 or factors[0] * factors[1] != n:
        raise ValueError('Expected two factors of the synthetic product')
    precursor, successor = sorted(factors, key=lambda x: (x - 1) & -(x - 1), reverse=True)
    spec = trace_witness(successor)
    if spec is None or spec[0] != 1:
        raise ValueError('Expected an ordinary successor-order witness')
    _, k, seed = spec
    # Retain the standard generated declarations proving precursor prime.
    # The ensuing exact-factorization theorem must include both factors.
    generated = render_certificate(precursor, [precursor])
    declarations, marker, _ = generated.partition('theorem factorization :')
    if not marker:
        raise ValueError('Missing standard certificate theorem')
    proof = ('import PrimeFactors.TracePrimeCertificate\n' + declarations +
             f'private theorem prime_{successor} : Nat.Prime {successor} :=\n'
             f'  TracePrimeCertificate.prime_of_check (k := {k}) (x := {seed}) (by decide +kernel)\n\n'
             f'theorem factorization : ExactFactorization {n} {factors} := by\n'
             f'  apply ExactFactorization.cons (n := {factors[1]}) prime_{factors[0]}\n'
             f'  apply ExactFactorization.cons (n := 1) prime_{factors[1]}\n'
             '  exact exactFactorization_nil\n\n#print axioms factorization\nend PrimeFactors.Generated\n')
    with TemporaryDirectory() as work:
        temporary = Path(work) / output.name
        temporary.write_text(proof)
        verify_file(temporary)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(proof)
    print('Kernel-checked', output.name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='emit the kernel-checked crossed certificate')
    args = parser.parse_args()
    control_rank()
    panel(5119, 7681)
    reference = paired_primes()
    n = reference[0] * reference[1]
    factors = cross_readout(n)
    assert factors == sorted(reference)
    panel(*factors)
    census()
    if args.check:
        check_certificate(n, factors)


if __name__ == '__main__':
    main()
