"""Roll 64-position factor-sum masks across the stride-72 Fermat streams."""
from math import gcd, isqrt, prod

from experiments.fermat_geometry import discarded, seeds
from experiments.many_character_window import cases


PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
          67, 71, 73, 79, 83, 89, 97)
ALL = (1 << 64) - 1
BLOCK = 72 * 64


def table(n, p):
    """Index by the sum at the start of the word, reduced modulo p."""
    square = {d*d % p for d in range(p)}
    shift = (4*n) % p
    allowed = [(s*s-shift) % p in square for s in range(p)]
    first = sum(int(allowed[144*i % p]) << i for i in range(64))
    words = [first]
    # Generate in phase order 0,144,... and store by actual sum residue.
    words.extend([0]*(p-1))
    w = first
    for j in range(1, p):
        w = (w >> 1) | (int(allowed[144*(j+63) % p]) << 63)
        words[144*j % p] = w
    return words


def run(n, blocks):
    assert gcd(n, 6*prod(PRIMES)) == 1
    s = isqrt(n)
    assert s*s < n
    starts = seeds(n, s)
    tables = [table(n, p) for p in PRIMES]
    phases = [[2*(s+a) % p for p in PRIMES] for a in starts]
    lookups = live = roots = 0
    survivors = []
    for b in range(blocks):
        here = []
        for a, initial in zip(starts, phases):
            w = ALL
            for p, words, base in zip(PRIMES, tables, initial):
                lookups += 1
                w &= words[(base + 2*BLOCK*b) % p]
                if not w:
                    break
            if w:
                live += 1
            while w:
                i = (w & -w).bit_length() - 1
                here.append(BLOCK*b + a + 72*i)
                w &= w-1
        for offset in sorted(here):
            survivors.append(offset)
            h = s+offset
            delta = h*h-n
            d = isqrt(delta)
            roots += 1
            if d*d == delta:
                assert (h-d)*(h+d) == n
                return dict(blocks=b+1, lanes=len(starts), lookups=lookups, live=live,
                            roots=roots, survivors=survivors, split=(h-d,h+d))
    return dict(blocks=blocks, lanes=len(starts), lookups=lookups, live=live,
                roots=roots, survivors=survivors, split=None)


def reference(n, result, check_blocks):
    """Independent check of all word phases and the first few actual blocks."""
    squares = [{x*x % p for x in range(p)} for p in PRIMES]
    for p, sq in zip(PRIMES, squares):
        assert table(n, p) == [
            sum(1 << i for i in range(64) if ((z+144*i)**2-4*n) % p in sq)
            for z in range(p)]
    stop = (result['survivors'][-1] if result['split'] else result['blocks']*BLOCK)
    full_stop = stop
    stop = min(stop, check_blocks*BLOCK)
    s = isqrt(n)
    screen = {d*d % 144 for d in range(144)}
    direct = [j for j in range(1, stop+1)
              if ((s+j)**2-n) % 144 in screen and
              all(((s+j)**2-n) % p in sq for p, sq in zip(PRIMES, squares))]
    assert direct == [x for x in result['survivors'] if x <= stop]

    # Recompute the entire measured prefix independently, with one large
    # integer per stream. Use h^2-N directly and whole-period doubling,
    # never the word tables, the sum coordinate or early exits.
    for a in seeds(n, s):
        length = max(0, (full_stop-a)//72 + 1)
        mask = (1 << length)-1
        for p, sq in zip(PRIMES, squares):
            pattern = sum(1 << i for i in range(p) if ((s+a+72*i)**2-n) % p in sq)
            k = p
            while k < length:
                pattern |= pattern << k
                k *= 2
            mask &= pattern
        assert mask == sum(1 << ((j-a)//72) for j in result['survivors'] if (j-a) % 72 == 0)


def main():
    assert sum(PRIMES) == 1055
    print('Mask bytes', sum(PRIMES)*8, 'seed bits', 64*len(PRIMES),
          'rolling updates', sum(PRIMES)-len(PRIMES))
    n = 161_235_729_029
    small = run(n, 3)
    print(n, small)
    reference(n, small, 3)
    assert small['split'] == (318001, 507029) and small['survivors'] == [10974]
    assert (small['lookups'], small['roots'], small['lanes']) == (160, 1, 6)
    expected = {
        'reciprocal-anchor-fresh-2048': (1843470, [42370083], 1021),
        'reciprocal-anchor-crossed-2048': (1994719, [182673219, 216209563, 297385203], 1022),
    }
    inputs = cases()
    assert {row['id'] for row in inputs} == set(expected)
    for case in inputs:
        n = int(case['n'])
        result = run(n, 1 << 16)
        assert not result['split']
        reference(n, result, 2)
        width = BLOCK * result['blocks']
        removed = discarded(n, isqrt(n), width)
        remaining = (1 << 1024) - 1 - isqrt(n) - removed
        checks, offsets, bits = expected[case['id']]
        assert result['lanes'] == 4 and result['lookups'] == checks
        assert result['survivors'] == offsets and result['live'] == result['roots'] == len(offsets)
        assert removed.bit_length() == 527 and remaining.bit_length() == bits
        print(case['id'], result, 'positions', width, 'old roots',
              result['lanes']*64*result['blocks'], 'excluded bits', removed.bit_length(),
              'remaining bits', remaining.bit_length(), 'unresolved', n)


if __name__ == '__main__':
    main()
