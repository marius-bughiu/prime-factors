"""Two constructed 124-bit products sharing a full pair of public Pascal indices.

Run with python3 -m experiments.pascal_raw_collision. Add --verify for
Lean checks of both factorizations, exact Kummer valuations and reduced bits.
"""

import argparse
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

from scripts.factor import render_certificate, verify_file


CENTER = 2**62 - 2**22 - 2
GAPS = (40*2**22-1, 26*2**22+1)


def signature(n, p, q):
    root = isqrt(n)
    new = 2*root
    old = 2*((root-1)//2)+1

    def valuation(k):
        ones = lambda x: bin(x).count("1")
        return ones(k)+ones(n-1-k)-ones(n-1)

    reduced = ((q-1)*(q-2)-2*p)//2
    return (n % 2**24, root, valuation(new), valuation(old),
            reduced % 2, (q-1) % 4)


def checked_source(p, q, data):
    n = p*q
    residue, root, new_valuation, old_valuation, parity, old_mod = data
    new = 2*root
    old = 2*((root-1)//2)+1
    base = render_certificate(n, [p, q], certificate_trial_limit=1_000_000)
    end = "end PrimeFactors.Generated"
    assert base.rstrip().endswith(end)
    body = f"""
open FactorSumPascalCoefficient PascalRawSignature

private theorem val_check {{n k t v : ℕ}} (h : k+t=n) (height : Nat.log 2 n<128)
    (cost : BinarySplitSquare.borrows n k 128=v) : padicValNat 2 (n.choose k)=v :=
  (BinarySplitSquare.cost_eq_valuation h).symm.trans ((BinarySplitSquare.cost_eq_borrows h height).trans cost)

set_option maxRecDepth 1024 in
theorem control :
    ExactFactorization {n} [{p},{q}] ∧ {n}%2^24={residue} ∧ Nat.sqrt {n}={root} ∧
    padicValNat 2 (({n}-1).choose (2*Nat.sqrt {n}))={new_valuation} ∧
    padicValNat 2 (({n}-1).choose (oldIndex {n}))={old_valuation} ∧
    raw {n}%2={parity} ∧ (coefficient {n} (oldIndex {n})%{n})%4={old_mod} := by
  have sq : Nat.sqrt {n}={root} := Nat.eq_sqrt.mpr ⟨by decide +kernel,by decide +kernel⟩ |>.symm
  have small : oldIndex {n}={old} := by rw [oldIndex,sq]
  obtain ⟨a,b⟩ := reduced_bits prime_{p} prime_{q} (by decide) (by decide) (by decide)
  rw [show {p}*{q}={n} by decide +kernel] at a b
  rw [show ({q}+1)%4={2*parity} by decide +kernel] at a
  rw [show {q}-1={q-1} by decide +kernel] at b
  refine ⟨factorization,by decide +kernel,sq,?_,?_,by omega,by rw [b]⟩
  · rw [sq]
    apply val_check (n:={n}-1) (k:=2*{root}) (t:={n-1-new}) (by decide +kernel)
    · exact Nat.log_lt_of_lt_pow (by decide) (by decide +kernel)
    · unfold BinarySplitSquare.borrows; decide +kernel
  · rw [small]
    apply val_check (n:={n}-1) (k:={old}) (t:={n-1-old}) (by decide +kernel)
    · exact Nat.log_lt_of_lt_pow (by decide) (by decide +kernel)
    · unfold BinarySplitSquare.borrows; decide +kernel

#print axioms control
"""
    return "import PrimeFactors.PascalRawSignature\n" + base[:base.rfind(end)] + body + "\n" + end + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        observed = []
        for i, g in enumerate(GAPS):
            p, q = CENTER-g, CENTER+g
            n = p*q
            data = signature(n, p, q)
            observed.append(data)
            assert n.bit_length() == 124 and p < q < 2*p
            assert data[:4] == (3, CENTER-1, 60, 61)
            assert data[4:] == ((1, 0), (0, 2))[i]
            if args.verify:
                path = Path(tmp)/f"PascalRawCollision{i}.lean"
                path.write_text(checked_source(p, q, data))
                verify_file(path, "PrimeFactors.Generated.control")
            print(f"N={n} p={p} q={q} product_mod_2^24={data[0]} "
                  f"sqrt={data[1]} valuations={data[2:4]} reduced_bits={data[4:]}")
        assert observed[0][:4] == observed[1][:4]
    if args.verify:
        print("Lean verified both exact factor lists, common measurements and opposite reduced bits.")


if __name__ == "__main__":
    main()
