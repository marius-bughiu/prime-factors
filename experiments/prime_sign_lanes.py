"""Prime survivors in mixed prefix and suffix classes under a Chebotarev budget."""
import argparse
import json
from collections import Counter
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

from experiments.smoothed_character_window import (
    DATA, OUTPUT, cases, ceil_div, jacobi, rates, select, vector,
)
from scripts.factor import primes_through, verify_file


THEOREM = 'PrimeFactors.Generated.PrimeLanes.checked'


def render(data, j):
    return f"""import PrimeFactors.PrimeSignLanes

namespace PrimeFactors.Generated.PrimeLanes
open Finset PrimeSignLanes TwoCharacterWindow

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
private abbrev n : ℕ := {data['n']}
private abbrev M : ℕ := 2^1024-1
private abbrev lo : ℕ := {data['lo']}
private abbrev hi : ℕ := {data['hi']}
{vector('D', data['moduli'], 'ℕ')}
private theorem low : lower n M = lo := by decide +kernel
private theorem high : n.sqrt = hi :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (Nat.le_sqrt'.mpr (by decide +kernel))

theorem checked :
    (∀ i, D i % 4 = 3 ∧ D i < 2^1010) ∧
    (List.ofFn D).Pairwise Nat.Coprime ∧
    (lower n M ≤ {j}*2^1020 ∧ ({j}+1)*2^1020 ≤ n.sqrt+1) ∧
    ∀ t : ℕ, t ≤ 227 → LocalEstimates D (lower n M) n.sqrt t →
      (∀ target : ℕ, 2^227 ≤ (occupied D (lower n M) n.sqrt target t).card) ∧
      ∀ l h u target : ℕ, lower n M ≤ l → h ≤ n.sqrt → h-l+1 = 2^(793+t) →
        u < 2^t → 2^526 ≤ ((lane D l h t (2*u+1)).erase target).card := by
  rw [low,high]
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have lowerBound : 2^1023 ≤ lo := by decide +kernel
  have upperBound : hi < 2^1024 := by decide +kernel
  intro t bits estimates
  constructor
  · intro target
    exact count_cells (j:={j}) target lowerBound upperBound
      (by decide +kernel) (by decide +kernel) bits estimates
  intro l h u target left right width suffix
  obtain ⟨ψ,analytic⟩ := estimates l h u left right width suffix
  exact wrong_primes (lowerBound.trans left) (right.trans_lt upperBound) width.ge analytic target

#print axioms checked
end PrimeFactors.Generated.PrimeLanes
"""


def small():
    n = 630_001_600_001
    lo, hi = ceil_div(n, (1 << 20)-1), isqrt(n)
    ds = [int(d) for _, d, _ in select(n, steps=2048, count=5)]
    values = [p for p in primes_through(hi) if lo <= p]
    initial, work = len(values), 0
    for d in ds:
        work += len(values)
        values = [p for p in values if jacobi(p, d) == 1]
    factors = [p for p in values if n % p == 0]
    assert (initial, work, len(values)) == (14330, 27658, 403)
    assert len(factors) == 1
    target, = factors
    assert (target, n//target) == (700001, 900001)
    values.remove(target)
    print(n, 'initial primes', initial, 'Jacobi tests', work, 'divisions', len(values)+1,
          'factors', target, n//target, 'moduli', ds)
    summaries = []
    for t in range(5):
        width = 1 << (12+t)
        counts = Counter((p//width, p % (2 << t)) for p in values)
        cells = [counts[(i, 2*u+1)] for i in range(ceil_div(lo, width), (hi+1)//width)
                 for u in range(1 << t)]
        summaries.append((len(cells), min(cells), max(cells)))
    assert summaries == [(46,4,15), (44,2,16), (44,2,16), (40,1,17), (32,3,15)]
    print('complete cells, minimum and maximum false primes by split', summaries)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', action='store_true', help='check and publish both conditional bounds')
    args = parser.parse_args()
    small()
    records = json.loads(DATA.read_text())
    for case in cases():
        data = rates(int(case['n']), case['factor_bits'], records[case['id']])
        lo, hi = data['lo'], data['hi']
        j = ceil_div(lo, 1 << 1020)
        assert j*(1 << 1020) >= lo and (j+1)*(1 << 1020) <= hi+1
        assert max(data['moduli']) < 1 << 1010
        for t in range(228):
            width = 1 << (793+t)
            prefixes = (hi+1)//width - ceil_div(lo, width)
            assert prefixes * (1 << t) >= 1 << 227
        print(case['id'], 'full leading nibble', hex(j),
              'conditional lower exponents 227 cells and 526 primes per cell',
              'unresolved', data['n'], flush=True)
        if args.verify:
            OUTPUT.mkdir(exist_ok=True, parents=True)
            name = case['id'].replace('reciprocal-anchor-', 'prime-sign-lanes-') + '.lean'
            with TemporaryDirectory(dir=OUTPUT) as tmp:
                receipt = Path(tmp) / name
                receipt.write_text(render(data, j))
                verify_file(receipt, THEOREM)
                receipt.replace(OUTPUT / name)


if __name__ == '__main__':
    main()
