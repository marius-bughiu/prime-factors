"""One orientation per row, chosen at its largest usable prime equal to 3 mod 4."""
from math import prod


def shell_counts(primes):
    """Ordinary and still-seeking-pivot profiles, built from the suffix."""
    adaptive = ordinary = [1]
    for p in sorted(primes):
        misses = (p-(-1)**(p//2))//4
        def step(keep, drop, yes, no):
            return [keep*x+drop*y for x,y in zip(yes+[0],[0]+no)]
        if p%4 == 3:
            adaptive = step((p+1)//2, (p-1)//2, ordinary, adaptive)
        else:
            adaptive = step(p-misses, misses, adaptive, adaptive)
        ordinary = step(p-misses, misses, ordinary, ordinary)
    assert sum(adaptive) == prod(primes)
    return adaptive


def scored_residues(images):
    """Emit every CRT residue with its score, updating constant state per edge."""
    M = prod(images)
    levels = []
    for p in sorted(images, reverse=True):
        squares, keep = images[p]
        e = (M//p)*pow(M//p,-1,p)
        levels.append((p%4==3, [(x*e%M, x in squares, int(x not in keep))
                                for x in range(p)]))

    def visit(i, residue, score, seeking):
        if i == len(levels):
            yield residue, score
            return
        eligible, digits = levels[i]
        for add, square, miss in digits:
            active = seeking and eligible
            cost = int(not square) if active else miss
            yield from visit(i+1, (residue+add)%M, score+cost, seeking and not (active and square))

    yield from visit(0,0,0,True)


def pivot_labels(images, widths):
    """Nested table of powers after the adaptive row orientation."""
    M = prod(images)
    for residue, score in scored_residues(images):
        for k in range(widths[score]):
            yield residue+M*k


def orient(a, C, end, images):
    """Pick a sign and endpoint using public row data only."""
    for r in sorted(images, reverse=True):
        if r%4 == 3 and a%r:
            # Inversion preserves the square class of a unit.
            if 48*C%r in images[r][0]:
                return 1,0,r
            return -1,end,r
    return 1,0,None
