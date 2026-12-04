"""Discover the factors, then generate and kernel-check each synthetic product's certificate."""

import json
from math import gcd, prod
from pathlib import Path

from experiments.cyclic_complement_positions import measure as measure_cyclic
from experiments.line_powers import trace_power
from experiments.sparse_complement_positions import measure
from scripts.factor import render_certificate, verify_file


ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "benchmarks/sparse-complement-positions.json"
PROOF_DIR = ROOT / "build/site/proofs"
MERSENNE_31 = (1 << 31) - 1


def trace_witness(n):
    """Find a witness on the successor side using two preselected order multipliers."""
    if n < 3 or n % 2 == 0:
        return None
    two_part = (n + 1) & -(n + 1)
    k = two_part.bit_length() - 2
    for multiplier in (1, MERSENNE_31):
        order = multiplier * two_part
        if (n + 1) % order or n >= (order - 1) ** 2:
            continue
        for start in range(3, 35):
            seed = trace_power(start, (n + 1) // order, n)
            half = trace_power(seed, two_part // 2, n)
            if trace_power(half, multiplier, n) != n - 2:
                continue
            if multiplier == 1 or gcd(n, half * half - 4) == 1:
                return multiplier, k, seed
    return None


def ladder_rows(n, seed, degree):
    """Include the intermediate residues so Lean checks each binary step once."""
    u, v = 2 % n, seed % n
    rows = []
    for bit in bin(degree)[2:]:
        middle = (u * v - seed) % n
        if bit == "1":
            u, v = middle, (v * v - 2) % n
        else:
            u, v = (u * u - 2) % n, middle
        flag = "true" if bit == "1" else "false"
        rows.append(f"({flag}, ({u}, {v}))")
    return ",\n    ".join(rows)


def certificate(n, factors):
    if prod(factors) != n:
        raise ValueError("Factor product differs from the input")
    witnesses = {p: trace_witness(p) for p in set(factors)}
    if None in witnesses.values():
        return render_certificate(n, factors)
    lines = ["import PrimeFactors.Certificate", "import PrimeFactors.MixedTracePrimeCertificate", "",
             "set_option exponentiation.threshold 8192", "set_option maxRecDepth 8192", "",
             "namespace PrimeFactors.Generated", ""]
    if any(w[0] == MERSENNE_31 for w in witnesses.values()):
        lines.extend([f"private theorem auxiliary : Nat.Prime {MERSENNE_31} :=",
                      "  TracePrimeCertificate.prime_of_check (k := 30) (x := 4) (by decide +kernel)", ""])
    for p in sorted(witnesses):
        multiplier, k, seed = witnesses[p]
        lines.append(f"private theorem prime_{p} : Nat.Prime {p} :=")
        if multiplier == 1:
            lines.append(f"  TracePrimeCertificate.prime_of_check (k := {k}) (x := {seed}) (by decide +kernel)")
        else:
            half = trace_power(seed, 1 << k, p)
            rows = ladder_rows(p, half, multiplier)
            lines.extend([f"  MixedTracePrimeCertificate.prime_of_ladder (k := {k}) (x := {seed})",
                          f"    (t := {half}) (rows := [{rows}]) auxiliary (by decide +kernel) (by decide +kernel)"])
        lines.append("")
    ordered = sorted(factors)
    lines.append(f"theorem factorization : ExactFactorization {n} {ordered} := by")
    remaining = n
    for p in ordered:
        remaining //= p
        lines.append(f"  apply ExactFactorization.cons (n := {remaining}) prime_{p}")
    lines.extend(["  exact exactFactorization_nil", "", "#print axioms factorization", "",
                  "end PrimeFactors.Generated", ""])
    return "\n".join(lines)


def check_case(case):
    n = int(case["n"])
    result = measure(n)
    factor, cofactor = result.pop("factor"), result.pop("cofactor")
    if factor is None or cofactor is None:
        raise ValueError(f"{case['id']}: no split within the fixed weight menu")
    factors = sorted([factor, cofactor])
    if list(map(str, factors)) != case["factors"] or result != case["expected"]:
        raise ValueError(f"{case['id']}: unexpected factors or work counts")
    cyclic = measure_cyclic(n)
    if {cyclic.pop("factor"), cyclic.pop("cofactor")} != set(factors) or cyclic != case["expected_cyclic"]:
        raise ValueError(f"{case['id']}: cyclic split or work counts differ from the fixture")
    proof = PROOF_DIR / (case["id"] + ".lean")
    proof.parent.mkdir(parents=True, exist_ok=True)
    proof.write_text(certificate(n, factors))
    verify_file(proof)
    print(f"{case['id']}: {result['trials']} low-bit divisions, {cyclic['divisions']} cyclic divisions, kernel-checked {proof.name}")


def main():
    cases = json.loads(FIXTURE.read_text())
    ids = {case["id"] for case in cases}
    expected_ids = {"sparse-complement-low-198", "sparse-complement-low-2048",
                    "sparse-complement-mixed-2048", "sparse-complement-hidden-2048", "sparse-complement-cyclic-carry-2048"}
    if ids != expected_ids or len(cases) != len(ids):
        raise ValueError("Expected five separate sparse-complement controls")
    for case in cases:
        check_case(case)


if __name__ == "__main__":
    main()
