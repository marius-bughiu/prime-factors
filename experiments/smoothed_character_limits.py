"""Count forced composite survivors and check the limits on block pruning."""
import argparse
import json
from math import gcd, isqrt, prod
from pathlib import Path
from tempfile import TemporaryDirectory

from experiments.smoothed_character_window import (
    DATA, OUTPUT, cases, ceil_div, jacobi, rates, select, vector,
)
from scripts.factor import primes_through, verify_file


THEOREM = 'PrimeFactors.Generated.SmoothedLimits.checked'


def multipliers(data):
    """Cover (2^501, 2^502] in sixteen bins without listing any of its primes."""
    w = 1 << 497
    modulus = 60 * prod(data['moduli'])
    low, high = isqrt(data['lo'] - 1) + 1, isqrt(data['hi'])
    table = []
    for j in range(16, 32):
        choices = range(ceil_div(low, j*w), high//((j+1)*w) + 1)
        y = next((v for v in choices if gcd(v, modulus) == 1), None)
        if y is None or not 0 < y < (1 << 501):
            raise ValueError(f'no multiplier for bin {j-16}')
        table.append(y)
    return table


def floors(radii):
    first, second = sorted(radii)[:2]
    all_tests = 2*(2*sum(radii) + sum(radii)**2 - sum(r*r for r in radii))
    return (first, 4*first*second//9, all_tests//(1+len(radii))**2)


def render(data, ys):
    radii = data['radii']
    r1, r2 = sorted(radii)[:2]
    pivot = radii.index(r1)
    one, pair, full = [x.bit_length()-1 for x in floors(radii)]
    return f"""import PrimeFactors.SmoothedCompositeSurvivors
import PrimeFactors.SmoothedRowFloor

namespace PrimeFactors.Generated.SmoothedLimits
open Finset TwoCharacterWindow SmoothedCharacterWindow SmoothedSquareSurvivors
  SmoothedCompositeSurvivors

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
private abbrev n : ℕ := {data['n']}
private abbrev M : ℕ := 2^{data['bits']}-1
private abbrev lo : ℕ := {data['lo']}
private abbrev hi : ℕ := {data['hi']}
{vector('D', data['moduli'], 'ℕ')}
{vector('R', radii, 'ℕ')}
private abbrev Y : Fin 16 → ℕ := ![{', '.join(map(str, ys))}]
private theorem low : lower n M = lo := by decide +kernel
private theorem high : n.sqrt = hi :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (Nat.le_sqrt'.mpr (by decide +kernel))
private theorem three : ∀ i, D i % 4 = 3 := by decide +kernel
private theorem size : ∀ i, D i ≤ 2^1024 := by decide +kernel
private theorem units : ∀ j, (Y j).Coprime 60 ∧ ∀ i, (Y j).Coprime (D i) := by decide +kernel
private theorem fits : ∀ j, 0 < Y j ∧ Y j < 2^501 ∧ lo ≤ (Y j*((16+j.val)*2^497))^2 ∧
    (Y j*((17+j.val)*2^497))^2 ≤ hi := by decide +kernel
private theorem rs : (∑ i, (R i : ℤ)) = {sum(radii)} := by decide +kernel
private theorem rt : (∑ i, (R i : ℤ)^2) = {sum(x*x for x in radii)} := by decide +kernel
private theorem small : ∀ i, {r1} ≤ R i := by decide +kernel
private theorem other : ∀ i, i ≠ ({pivot} : Fin 256) → {r2} ≤ R i := by decide +kernel

theorem checked :
    2^492 < (falseSquares D (lower n M) n.sqrt).card ∧
    2^726 ≤ (decoys D (lower n M) n.sqrt).card ∧
    (∀ i, (R i - 1)^2 < D i ∧ D i ≤ R i ^ 2) ∧
    ∀ len A B C : ℕ, 0 < len → len+B ≤ A → A ≤ C^2*B →
      (∀ i, (2^{one}:ℤ)*(1+(1:ℤ))^2 ≤ budget (fun _ : Fin 1 => R i) A C) ∧
      (∀ (k : ℕ) (pick : Fin k ↪ Fin 256), 2 ≤ k →
        (2^{pair}:ℤ)*(1+(k:ℤ))^2 ≤ budget (fun i => R (pick i)) A C) ∧
      (2^{full}:ℤ)*(1+(256:ℤ))^2 ≤ budget R A C := by
  rw [low,high]
  refine ⟨SmoothedSquareSurvivors.many D Y lo hi three size units fits,
    population D Y lo hi three size units fits,by decide +kernel,?_⟩
  intro len A B C pos pad fit
  refine ⟨?_,?_,?_⟩
  · intro i
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      singleton_floor (L:=2^{one}) (fun _ : Fin 1 => R i) pos pad fit
        (le_trans (by decide +kernel) (small i))
  · intro k pick many
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      subset_floor (L:=2^{pair}) R {pivot} small other pick many pos pad fit (by decide +kernel)
  · have h := budget_floor (L:=2^{full}) R pos pad fit (by
      rw [rs,rt]
      decide +kernel)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

#print axioms checked
end PrimeFactors.Generated.SmoothedLimits
"""


def small():
    n = 166_077_666_119
    lo, hi = ceil_div(n, (1 << 19)-1), isqrt(n)
    ds = [int(d) for _, d, _ in select(n, steps=2048, count=6)]
    hits = [x for x in range(lo, hi+1) if gcd(x, 60) == 1]
    initial, work = len(hits), 0
    for d in ds:
        work += len(hits)
        hits = [x for x in hits if jacobi(x, d) == 1]
    primes = set(primes_through(hi))
    square = sum(isqrt(x)**2 == x for x in hits)
    prime = sum(x in primes for x in hits)
    assert (initial, work, len(hits), square, prime) == (24202, 47122, 315, 17, 93)
    a, b = 17*37, 563
    assert a*b in hits and all(jacobi(a, d) == jacobi(b, d) for d in ds)
    assert a*b not in primes and isqrt(a*b)**2 != a*b
    assert [x for x in hits if n % x == 0] == [341017]
    print(n, 'Jacobi tests', work, 'passed', len(hits), 'squares', square,
          'nonsquare composites', len(hits)-square-prime, 'primes', prime,
          'matching pair', a, b, 'product', a*b)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', action='store_true', help='check and publish both Lean proofs')
    args = parser.parse_args()
    small()
    records = json.loads(DATA.read_text())
    for case in cases():
        data = rates(int(case['n']), case['factor_bits'], records[case['id']])
        ys = multipliers(data)
        print(case['id'], 'multipliers', ys, 'block floor exponents',
              [x.bit_length()-1 for x in floors(data['radii'])], 'unresolved', data['n'], flush=True)
        if args.verify:
            OUTPUT.mkdir(exist_ok=True, parents=True)
            name = case['id'].replace('reciprocal-anchor-', 'smoothed-limits-') + '.lean'
            with TemporaryDirectory(dir=OUTPUT) as tmp:
                receipt = Path(tmp) / name
                receipt.write_text(render(data, ys))
                verify_file(receipt, THEOREM)
                receipt.replace(OUTPUT / name)


if __name__ == '__main__':
    main()
