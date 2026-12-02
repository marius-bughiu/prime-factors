"""Count optimal single-parity predictions under two public-remainder models."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction


def scores(width, public_modulus, public):
    """Yield (numerator, best correct count, row count) through one sixteenth."""
    precision = max(256, width)
    if width < 32 or width & (width - 1) or public_modulus not in (256, precision):
        raise ValueError("use a power-of-two width >=32 and the byte or full remainder")
    if not 0 <= public < public_modulus or public % 8 != 1:
        raise ValueError("the public class must be in range and one modulo eight")
    rows = []
    for residue in range(public, precision, public_modulus):
        for first in range(1, precision, 2):
            second = residue * pow(first, -1, precision) % precision
            total = first + second
            signed_byte = (total if total % 8 == 2 else -total) % 256
            rows.append((first, second, first * second, signed_byte))
    counts = Counter(byte for _, _, _, byte in rows)
    assert len(counts) == 4 and len(set(counts.values())) == 1
    for numerator in range(1, width // 16 + 1):
        true = dict.fromkeys(counts, 0)
        for first, second, product, byte in rows:
            parity = (numerator * product // width + numerator * first // width
                      + numerator * second // width) % 2
            true[byte] += parity
        correct = len(rows) // 4 + max(true.values()) - min(true.values())
        yield numerator, correct, len(rows)


def earliest_halves(width, public_modulus):
    """Return each public class's earliest numerator and the number of cases."""
    earliest = {}
    class_sizes = {}
    for public in range(1, public_modulus, 8):
        for numerator, correct, total in scores(width, public_modulus, public):
            if 2 * correct == total:
                earliest[public] = numerator
                class_sizes[public] = total
                break
        assert public in earliest
    return earliest, class_sizes


def summary(width, public_modulus):
    earliest, sizes = earliest_halves(width, public_modulus)
    by_site = defaultdict(list)
    for public, numerator in earliest.items():
        by_site[numerator].append(public)
    groups = ", ".join(f"{Fraction(j, width)}={len(panels)}"
                       for j, panels in sorted(by_site.items()))
    return (f"W={width} public_mod={public_modulus} ordered_rows_per_panel={sizes[1]} "
            f"panels_by_earliest_half: {groups}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("widths", nargs="*", type=int, default=[32, 64, 128, 256, 512, 1024])
    parser.add_argument("--public", type=int, help="print exact scores at each numerator for this class")
    args = parser.parse_args()
    for width in args.widths:
        for public_modulus in sorted({256, max(width, 256)}):
            if args.public is None:
                print(summary(width, public_modulus))
            elif args.public < public_modulus:
                for j, correct, total in scores(width, public_modulus, args.public):
                    print(f"W={width} public={args.public}%{public_modulus} j={j} correct={correct}/{total}")


if __name__ == "__main__":
    main()
