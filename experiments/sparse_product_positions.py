"""Replay the binary carry bound on two coprime synthetic sparse products."""

import json
from itertools import combinations
from math import comb, gcd
from pathlib import Path

from experiments.residual_sparse_product import search_product as search_residual
from scripts.factor import render_certificate, verify_file


ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "benchmarks/sparse-product-positions.json"
PROOF_DIR = ROOT / "build/site/proofs"


def search(n: int, width: int, weight: int, partner_max_weight: int) -> dict:
    """Test fixed-width odd words of exact weight in lexicographic position order."""
    if n <= 1 or n % 2 == 0 or not 2 <= weight <= width or partner_max_weight < 1:
        raise ValueError("Expected an odd product and positive, consistent bit budgets")

    product_weight = bin(n).count("1")
    slack = weight * partner_max_weight - product_weight
    interior = set()
    remaining = n
    while remaining and slack >= 0:
        lowest_bit = remaining & -remaining
        top = lowest_bit.bit_length() - 1
        interior.update(range(max(1, top - slack), min(width - 1, top + 1)))
        remaining -= lowest_bit

    capacity = comb(len(interior), weight - 2) if slack >= 0 else 0
    measurement = dict(product_weight=product_weight, carry_budget=max(0, slack),
                       interior_positions=len(interior), capacity=capacity, trials=0,
                       factor=None, cofactor=None)
    if capacity:
        fixed = (1 << (width - 1)) + 1
        for positions in combinations(sorted(interior), weight - 2):
            candidate = fixed + sum(1 << position for position in positions)
            measurement["trials"] += 1
            cofactor, remainder = divmod(n, candidate)
            if remainder == 0 and cofactor > 1 and bin(cofactor).count("1") <= partner_max_weight:
                measurement.update(factor=candidate, cofactor=cofactor)
                break
    return measurement


def search_product(n: int) -> dict:
    """Try weights two through four at the inferred balanced width with at most eight carries."""
    if n <= 1 or n % 2 == 0:
        raise ValueError("Expected an odd product greater than one")
    width = (n.bit_length() + 1) // 2
    max_terms = bin(n).count("1") + 8
    trials_by_weight = []
    factor = cofactor = None
    for weight in range(2, min(4, width) + 1):
        row = search(n, width, weight, max_terms // weight)
        trials_by_weight.append(row["trials"])
        factor, cofactor = row["factor"], row["cofactor"]
        if factor is not None:
            break
    return dict(factor=factor, cofactor=cofactor, trials_by_weight=trials_by_weight,
                trials=sum(trials_by_weight))


def check_case(case):
    n = int(case["n"])
    result = search(n, case["width"], case["weight"], case["partner_max_weight"])
    factor, cofactor = result.pop("factor"), result.pop("cofactor")
    if factor is None or cofactor is None:
        raise ValueError(f"{case['id']}: no split after {result['trials']} candidates")
    factors = sorted([factor, cofactor])
    if list(map(str, factors)) != case["factors"] or result != case["expected"]:
        raise ValueError(f"{case['id']}: split or measurements differ from the fixture: {result}")
    fixed = search_product(n)
    fixed_factors = fixed.pop("factor"), fixed.pop("cofactor")
    if None in fixed_factors or sorted(fixed_factors) != factors or fixed != case["expected_product_only"]:
        raise ValueError(f"{case['id']}: fixed-rule split or measurements differ: {fixed}")
    residual = search_residual(n)
    residual_factors = residual.pop("factor"), residual.pop("cofactor")
    if None in residual_factors or sorted(residual_factors) != factors or residual != case["expected_residual"]:
        raise ValueError(f"{case['id']}: residual search or measurements differ: {residual}")
    source = render_certificate(n, factors)
    proof = PROOF_DIR / f"{case['id']}.lean"
    proof.parent.mkdir(parents=True, exist_ok=True)
    proof.write_text(source)
    verify_file(proof)
    print(f"{case['id']}: width={case['width']}, {result}, product-only {fixed}, residual {residual}, checked {proof.name}")


def main():
    cases = json.loads(FIXTURE.read_text())
    if sorted(case["id"] for case in cases) != ["sparse-product-positions-2048", "sparse-product-separated-2048"]:
        raise ValueError("Both sparse-product fixtures are required")
    if gcd(int(cases[0]["n"]), int(cases[1]["n"])) != 1:
        raise ValueError("The two sparse products must be coprime")
    for case in cases:
        check_case(case)


if __name__ == "__main__":
    main()
