"""Find the first differing parity of two supplied rows on an inclusive interval.

The optional solver is islpy. The integer system is proved in
PrimeFactors/OddPrefixDifferencePolytope.lean. All coefficients are public.
"""

import argparse


def constraints(width, a, b, c, e, low, high):
    """Return pairs (coefficient vector, upper bound) for A*x <= b."""
    if width <= 0 or width % 2 == 0:
        raise ValueError("the grid width must be positive and odd")
    # Variables are site, floor_a, floor_b, floor_c and the parity quotient.
    result = [((-1, 0, 0, 0, 0), -low), ((1, 0, 0, 0, 0), high)]
    strips = [
        ((a, -width, 0, 0, 0), 0),
        ((b, 0, -width, 0, 0), 0),
        ((c, 0, 0, -width, 0), 0),
        ((e + width*(a+b-c-e), -width, -width, width, -2*width), -width),
    ]
    for row, constant in strips:
        result.append((tuple(-x for x in row), constant))
        result.append((row, width-1-constant))
    return result


def first_difference(width, a, b, c, e, low, high):
    """Return the earliest separating site, or None for an empty polytope."""
    import islpy as isl

    names = ("j", "qa", "qb", "qc", "h")
    lines = []
    for row, bound in constraints(width, a, b, c, e, low, high):
        terms = [f"{value}*{var}" for var, value in zip(names, row) if value]
        lines.append(" + ".join(terms) + f" <= {bound}")
    point_set = isl.Set("{ [" + ",".join(names) + "] : " + " and ".join(lines) + " }")
    point = point_set.lexmin().sample_point()
    if point.is_void():
        return None
    return point.get_coordinate_val(isl.dim_type.set, 0).to_python()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("endings", type=int, nargs=4, metavar="ENDING")
    parser.add_argument("--low", type=int, default=1)
    parser.add_argument("--high", type=int, help="inclusive upper site, default is the rounded-up third")
    args = parser.parse_args()
    high = (args.width+2)//3 if args.high is None else args.high
    try:
        witness = first_difference(args.width, *args.endings, args.low, high)
    except ModuleNotFoundError as exc:
        if exc.name != "islpy":
            raise
        parser.exit(2, "This optional replay requires islpy.\n")
    print("equal throughout the interval" if witness is None else witness)


if __name__ == "__main__":
    main()
