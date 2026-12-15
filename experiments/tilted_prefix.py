"""Recreate the conservatively rounded schedule checked by TiltedPrefix.lean."""

from itertools import groupby
from math import log2
from pathlib import Path
import re

from experiments.tilted_trace_sieve_counts import forecast
from experiments.tilted_trace_schedule import best_schedule, budget, factor_control, shells, up


def certificate():
    data = forecast(first=19, smooth=12, slices=16, tight=True)
    M = data['period']
    T = up(2*data['H']+M-2, M)
    A = shells(data['selected'])
    tails = [data['phi']] + list(data['tails'].values())[1:]
    assert sum(A) == M and T == 2410320 and len(A) == len(tails) == 57
    choice = best_schedule(T, A, tails)
    blocks, charge = group_bounds(T, A, tails, choice['chunks'])
    return blocks, choice, charge


def group_bounds(T, A, tails, counts):
    """Round shell and tail bounds up for a fixed 57-level schedule."""
    assert len(A) == len(tails) == len(counts) == 57
    # Collapse consecutive equal chunk counts. Only the first tail matters
    # because later increments in this group are zero. Round both counts up.
    scale = 2**360
    blocks, previous, charge = [], 0, 0
    for chunks, group in groupby(range(len(A)), counts.__getitem__):
        indices = list(group)
        cells = up(sum(A[i] for i in indices), scale)
        records = up(tails[indices[0]], scale)
        blocks.append((indices[-1], cells, records, chunks))
        charge += cells*up(T, chunks) + records*(chunks-previous)
        previous = chunks
    return blocks, scale*charge


def verify():
    blocks, choice, total = certificate()
    old = budget()['old_records']
    assert choice['records'] <= total < 2**404 and 7*total < old
    source = (Path(__file__).resolve().parents[1] / 'PrimeFactors' / 'TiltedPrefix.lean').read_text()
    table = source.split('-- BEGIN GROUPS')[1].split('-- END GROUPS')[0]
    rows = re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', table)
    assert blocks == [tuple(map(int, row)) for row in rows]
    assert f'previous : ℕ := {old}' in source
    assert f'charge 0 groups * 2^360 = {total}' in source
    print(len(blocks), 'groups, previous / rounded budget', old/total)
    for part in ('babies', 'giants', 'records'):
        print(part, choice[part], 'log2', log2(choice[part]))
    print('rounded', total, 'log2', log2(total))
    # A separate small search exercises the same public-row recovery. No
    # smoothing or character information is supplied to the factor search.
    tiny = factor_control(3237567400261)
    assert tiny['factors'] == [1750009, 1850029]
    assert (tiny['records'], tiny['babies'], tiny['giants']) == (20, 88, 24)
    assert any(block == 1 for _, _, _, _, block, _, _ in tiny['matches'])
    print('small replay', tiny)


if __name__ == '__main__':
    verify()
