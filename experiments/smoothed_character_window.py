"""Bound simultaneous divisor signs on the actual smaller-factor interval.

The public roots are sufficient for verification. --refresh replays the
continued fractions without factor advice and checks the archived witnesses.
"""
import argparse
import json
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

from experiments.many_character_window import cases, ceil_div, STEPS, SCALE
from experiments.mixed_ratio_heights import jacobi
from experiments.reciprocal_anchor import collect_anchors
from scripts.factor import verify_file


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'benchmarks/smoothed-character-witnesses.json'
OUTPUT = ROOT / 'build/site/proofs'
THEOREM = 'PrimeFactors.Generated.SmoothedWindow.checked'
COUNT = 256


def select(n, steps=STEPS, count=COUNT):
    rows = collect_anchors(n, steps=steps, count=count, negative_only=True)
    if len(rows) != count or any('setup_factor' in row for row in rows):
        raise ValueError('the requested number of periods was not available')
    return [[row['step'], str(row['period']), str(row['minus_root'])] for row in rows]


def rates(n, bits, rows):
    """Integer upper bounds for the same 60-wheel population on two covers."""
    lo, hi = ceil_div(n, (1 << bits)-1), isqrt(n)
    positions = sum((hi-r)//60-(lo-1-r)//60 for r in range(60) if gcd(r, 60) == 1)
    if len(rows) != COUNT or positions < 1:
        raise ValueError('unexpected witness count or empty interval')
    moduli, roots, radii = [], [], []
    for step, period, root in rows:
        d, a = int(period), int(root)
        assert 1 <= step <= STEPS and d % 4 == 3 and gcd(60*n, d) == 1
        assert (a*a+d) % n == 0 and all(gcd(d, x) == 1 for x in moduli)
        moduli.append(d)
        roots.append(a)
        radii.append(1+isqrt(d-1))

    def best(k, stride):
        length = (hi-lo)//stride + 1
        lanes = 2 if stride == 6 else 16
        s, t = sum(radii[:k]), sum(x*x for x in radii[:k])
        def price(c):
            b = ceil_div(length, c*c-1)
            a = length+b
            numerator = lanes*((k+1)*a+c*(2*s+s*s-t))
            return numerator, c, a, b
        cost, c, a, b = min(price(i) for i in range(2, 65))
        ppm = ceil_div(SCALE*cost, positions*(k+1)**2)
        return ppm, c, a, b, length

    return dict(n=n, bits=bits, lo=lo, hi=hi, positions=positions,
                moduli=moduli, roots=roots, radii=radii, price=best(COUNT, 6),
                first16=best(16, 60)[0], all60=best(COUNT, 60)[0])


def vector(name, values, typ):
    return (f'private abbrev {name} : Fin {COUNT} → {typ} := ![\n  ' +
            ',\n  '.join(map(str, values)) + ']')


def render(data):
    ppm, c, a, b, length = data['price']
    radii = data['radii']
    lines = [
        'import PrimeFactors.SmoothedCharacterWindow',
        'namespace PrimeFactors.Generated.SmoothedWindow',
        'open Finset TwoCharacterWindow CharacterWindowRate SmoothedCharacterWindow',
        'set_option maxRecDepth 65536',
        'set_option maxHeartbeats 6000000',
        'set_option exponentiation.threshold 4096',
        f'private abbrev n : ℕ := {data["n"]}',
        f'private abbrev M : ℕ := 2^{data["bits"]}-1',
        f'private abbrev lo : ℕ := {data["lo"]}',
        f'private abbrev hi : ℕ := {data["hi"]}',
        vector('D', data['moduli'], 'ℕ'),
        vector('U', data['roots'], 'ℤ'),
        vector('R', radii, 'ℕ'),
        'private theorem low : lower n M = lo := by decide +kernel',
        'private theorem high : n.sqrt = hi :=',
        '  le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt\'.mpr (by decide +kernel)))',
        '    (Nat.le_sqrt\'.mpr (by decide +kernel))',
        'private theorem three : ∀ i, D i % 4 = 3 := by decide +kernel',
        'private theorem units : ∀ i, n.Coprime (D i) := by decide +kernel',
        'private theorem norm : ∀ i, (n : ℤ) ∣ (U i)^2 + D i := by decide +kernel',
        'private theorem roots (i) : IsSquare (-(D i : ZMod n)) :=',
        '  ReciprocalDivisorClasses.square_of_witness (norm i)',
        'private theorem cop : Pairwise (fun i j => (D i).Coprime (D j)) := by',
        '  have pw : (List.ofFn D).Pairwise Nat.Coprime := by decide +kernel',
        '  intro i j ne',
        '  rcases lt_or_gt_of_ne ne with l|l',
        '  · exact List.pairwise_ofFn.mp pw l',
        '  · exact (List.pairwise_ofFn.mp pw l).symm',
        f'private theorem rs : (∑ i, (R i : ℤ)) = {sum(radii)} := by decide +kernel',
        f'private theorem rt : (∑ i, (R i : ℤ)^2) = {sum(x*x for x in radii)} := by decide +kernel',
        f'private theorem total_count : positions lo hi = {data["positions"]} := by decide +kernel',
        'theorem checked :',
        f'    positions (lower n M) n.sqrt = {data["positions"]} ∧',
        '    (∀ p q : ℕ, n = p*q → 0 < p → p ≤ q → q ≤ M →',
        '      p ∈ candidates D (lower n M) n.sqrt) ∧',
        f'    {SCALE}*(candidates D (lower n M) n.sqrt).card ≤',
        f'      {ppm}*positions (lower n M) n.sqrt := by',
        '  refine ⟨by rw [low,high,total_count],?_,?_⟩',
        '  · intro p q eq pos ord cap',
        '    exact keep D eq pos ord cap (by decide +kernel) three units roots',
        '  · rw [low,high]',
        f'    apply two_lanes D R lo hi {length} {a} {b} {c} {SCALE} {ppm} three cop',
        '      (by decide +kernel) (by decide +kernel) (by decide +kernel)',
        '      (by decide +kernel) (by decide +kernel) (by decide +kernel)',
        '    rw [rs,rt,total_count]',
        '    decide +kernel',
        '#print axioms checked',
        'end PrimeFactors.Generated.SmoothedWindow',
    ]
    return '\n'.join(lines)+'\n'


def small():
    n = 163_364_025_289
    rows = select(n, steps=2048, count=24)
    remaining = [x for x in range(ceil_div(n, (1 << 19)-1), isqrt(n)+1) if gcd(x, 60) == 1]
    work = 0
    sizes = [len(remaining)]
    for _, d, _ in rows:
        work += len(remaining)
        remaining = [x for x in remaining if jacobi(x, int(d)) == 1]
        sizes.append(len(remaining))
    nonsquares = [x for x in remaining if isqrt(x)**2 != x]
    assert (sizes[0], sizes[-1], work) == (24692, 17, 48981)
    assert len(nonsquares) == 1
    p, = nonsquares
    q, remainder = divmod(n, p)
    assert remainder == 0 and (p, q) == (330017, 495017)
    print(n, sizes, 'Jacobi tests', work, 'square checks', len(remaining), 'split', p, q)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', action='store_true', help='check both finite-window proofs in Lean')
    parser.add_argument('--refresh', action='store_true', help='independently reproduce the public roots')
    args = parser.parse_args()
    small()
    records = json.loads(DATA.read_text())
    inputs = cases()
    assert len(records) == len(inputs) == 2
    for case in inputs:
        n = int(case['n'])
        rows = records[case['id']]
        if args.refresh and select(n) != rows:
            raise ValueError(f'public witness replay failed for {case["id"]}')
        data = rates(n, case['factor_bits'], rows)
        if args.verify:
            OUTPUT.mkdir(exist_ok=True, parents=True)
            name = case['id'].replace('reciprocal-anchor-', 'smoothed-character-') + '.lean'
            with TemporaryDirectory(dir=OUTPUT) as tmp:
                receipt = Path(tmp) / name
                receipt.write_text(render(data))
                verify_file(receipt, THEOREM)
                receipt.replace(OUTPUT / name)
        print(case['id'], '16 and 256 tests on the 60 wheel, ppm', data['first16'], data['all60'],
              '256 via two lanes, ppm', data['price'][0], 'C', data['price'][1], 'unresolved', n,
              flush=True)


if __name__ == '__main__':
    main()
