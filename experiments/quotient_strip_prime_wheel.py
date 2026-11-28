"""Count exact local prime images on the fixed small complete-cover cohort."""

import json
from collections import Counter

from experiments.quotient_strip_cover_cost import DEPTHS, FIXTURE as COVER_FIXTURE, scan


FIXTURE = COVER_FIXTURE.with_name('quotient-strip-prime-wheel.json')
PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
METHODS = ('none',) + PRIMES + ('density', 'fewest')


class Image:
    def __init__(self, residues):
        self.residues = residues
        self.prefix = None

    def count(self, p, first, last, work):
        if first == last:
            work['singleton_score_remainders'] += 1
            return int(first % p in self.residues)
        if self.prefix is None:
            self.prefix = [0]
            for z in range(p):
                self.prefix.append(self.prefix[-1] + (z in self.residues))
            work['prefix_entries'] += p
        # Count two half-open prefixes of the infinite periodic residue word.
        q0, r0 = divmod(first, p)
        q1, r1 = divmod(last+1, p)
        work['endpoint_divmods'] += 2
        return (q1-q0)*len(self.residues) + self.prefix[r1] - self.prefix[r0]


def image_size(n, a, b, p, squares):
    if a == b == 0:
        return 1
    if n == 0:
        return p
    if a == 0 or b == 0:
        return p-1
    # x and b*N/(a*x) have the same image. Square a*b*N gives two fixed points.
    return (p-1)//2 + int((a*b*n) % p in squares)


def curve(n, p):
    points = [(x, (n*pow(x,-1,p)) % p) for x in range(1,p)]
    if n % p == 0:
        points.extend((0,y) for y in range(p))
    return points


class Tables:
    """Cold cache for one product, public row policy, depth and wheel strategy."""
    def __init__(self, n):
        self.n = n
        self.curves = {}
        self.images = {}
        self.squares = {}
        self.density_winner = {}
        self.work = Counter()

    def image(self, p, a, b):
        self.work['table_requests'] += 1
        key = p, a%p, b%p
        if key not in self.images:
            if p not in self.curves:
                self.curves[p] = curve(self.n, p)
                self.work['modular_inverses'] += p-1
            points = self.curves[p]
            residues = frozenset((key[1]*x + key[2]*y) % p for x,y in points)
            self.work.update(row_images=1, local_pair_projections=len(points))
            self.images[key] = Image(residues)
        return self.images[key]

    def least_density(self, a, b):
        self.work['density_winner_requests'] += 1
        if (a,b) not in self.density_winner:
            best, size = 0, 0
            for p in PRIMES:
                if p not in self.squares:
                    self.squares[p] = {t*t % p for t in range((p+1)//2)}
                    self.work['square_residue_entries'] += (p+1)//2
                score = image_size(self.n % p, a % p, b % p, p, self.squares[p])
                self.work['density_size_evaluations'] += 1
                if best:
                    self.work['score_comparisons'] += 1
                if not best or score*best < size*p:
                    best, size = p, score
            self.density_winner[a,b] = best
        return self.density_winner[a,b]


def select(row, method, tables):
    if method != 'fewest':
        p = tables.least_density(row.a,row.b) if method == 'density' else method
        return p, tables.image(p, row.a, row.b), None
    best_prime, best_score = 0, 0
    for p in PRIMES:
        image = tables.image(p, row.a, row.b)
        score = image.count(p, row.first, row.last, tables.work)
        if best_prime:
            tables.work['score_comparisons'] += 1
        if not best_prime or score < best_score:
            best_prime, best_image, best_score = p, image, score
        if score == 0:
            break
    return best_prime, best_image, best_score


def measure(n, rows, method):
    tables = Tables(n)
    kept = set()
    counts, selected = [], []
    for row in rows:
        if row is None or not row.count():
            counts.append(0)
            selected.append(0)
            continue
        prime, image, known = (0, None, None) if method == 'none' else select(row, method, tables)
        selected.append(prime)
        before = row.count()
        if known == 0:
            counts.append(0)
            continue
        if known == before:
            image = None
        if image is not None:
            tables.work['label_residue_tests'] += before
        accepted = 0
        for z in range(row.first, row.last+1):
            if image is None or z%prime in image.residues:
                kept.add((row.a,row.b,z))
                accepted += 1
        counts.append(accepted)
    discs = {z*z-4*a*b*n for a,b,z in kept}
    totals = Counter(retained_occurrences=sum(counts), distinct_triples=len(kept),
                     distinct_discriminants=len(discs), peak_labels=max(counts),
                     reduced_nonempty_bins=sum(r is not None and c < r.count() for r,c in zip(rows,counts)),
                     emptied_nonempty_bins=sum(r is not None and r.count() > 0 and c == 0 for r,c in zip(rows,counts)))
    totals.update(tables.work)
    return totals, counts, selected


def local_oracle():
    """Check every field input including zero against direct factor-pair enumeration."""
    checked = Counter()
    for p in PRIMES:
        squares = {t*t % p for t in range(p)}
        for n in range(p):
            enumerated = {(x,y) for x in range(p) for y in range(p) if x*y % p == n}
            if set(curve(n,p)) != enumerated:
                raise ArithmeticError('Parametrization omitted a local pair')
            for a in range(p):
                for b in range(p):
                    actual = {(a*x+b*y)%p for x,y in enumerated}
                    if not (a or b):
                        expected = {0}
                    elif not (a and b):
                        expected = set(range(int(n != 0),p))
                    else:
                        expected = {z for z in range(p) if (z*z-4*a*b*n)%p in squares}
                    if actual != expected or len(actual) != image_size(n,a,b,p,squares):
                        raise ArithmeticError('Factor-pair image disagrees with the field discriminant')
                    if p <= 7:
                        image = Image(frozenset(actual))
                        for start in range(-p,0):
                            direct = 0
                            for z in range(start,start+2*p+1):
                                direct += (z%p in actual)
                                if image.count(p,start,z,Counter()) != direct:
                                    raise ArithmeticError('Inclusive interval count disagreed with enumeration')
                                checked['small_interval_counts'] += 1
                    checked['images'] += 1
                    checked['residue_decisions'] += p
                    if a*b*n % p == 0:
                        checked['degenerate_images'] += 1
    return checked


def compare(n, depth, policy, rows, counts, choices, report):
    density = counts['density']
    best = counts['fewest']
    example = None
    for i, row in enumerate(rows):
        if row is None or not row.count():
            continue
        oracle = min(PRIMES, key=lambda p: (counts[p][i], p))
        if choices['fewest'][i] != oracle or best[i] != counts[oracle][i]:
            raise ArithmeticError('Independent fixed-prime scans contradicted the selected minimum')
        gap = density[i] - best[i]
        report['nonempty_bins'] += 1
        report['density_ties_for_minimum'] += (gap == 0)
        report['density_extra_labels'] += gap
        report['largest_density_loss'] = max(report['largest_density_loss'], gap)
        if gap and example is None:
            den, opt = choices['density'][i], choices['fewest'][i]
            options = []
            for p in (den,opt):
                residues = sorted({(row.a*x+row.b*y)%p for x,y in curve(n,p)})
                options.append(dict(prime=p, residues=residues, retained=counts[p][i]))
            example = dict(n=str(n), depth=depth, policy=policy, bin=i,
                                            weights=[row.a,row.b], interval=[row.first,row.last],
                           density_then_count=options)
    return example


def verify_true(n, factors, rows, choices):
    p,q = map(int,factors)
    if p*q != n or not 0 < p < q < 2*p:
        raise ArithmeticError('Unexpected reference factorization')
    i,rem = divmod(len(rows)*(q-p),p)
    if not rem or rows[i] is None:
        raise ArithmeticError('Missing unique interior bin for the reference factor pair')
    row = rows[i]
    z = row.a*p+row.b*q
    if not row.first <= z <= row.last:
        raise ArithmeticError('True label was excluded from the public interval')
    for method, selected in choices.items():
        prime = selected[i]
        if method == 'none':
            continue
        residues = {(row.a*x+row.b*y)%prime for x,y in curve(n,prime)}
        if z%prime not in residues:
            raise ArithmeticError('True factor-pair label was rejected')


def study():
    prior = json.loads(COVER_FIXTURE.read_text())
    expected = prior['expected_factors']
    results = {}
    witness = None
    for depth in DEPTHS:
        totals = {policy: {method: Counter() for method in METHODS} for policy in ('unit_sum','record_menu')}
        checks = {policy: Counter() for policy in totals}
        chosen = {policy: {method: Counter() for method in ('density','fewest')} for policy in totals}
        for n in sorted(map(int,expected)):
            schedules,_ = scan(n,depth)
            for policy,rows in schedules.items():
                counts,choices = {},{}
                for method in METHODS:
                    metrics,counts[method],choices[method] = measure(n,rows,method)
                    totals[policy][method].update(metrics)
                    if method in chosen[policy]:
                        chosen[policy][method].update(p for p in choices[method] if p)
                report = checks[policy]
                example = compare(n,depth,policy,rows,counts,choices,report)
                if example:
                    if witness is None or (example['interval'][1]-example['interval'][0] <
                                           witness['interval'][1]-witness['interval'][0]):
                        witness = example
                # The prime choices and complete retained-label sets are already fixed.
                verify_true(n,expected[str(n)],rows,choices)
        results[str(depth)] = {}
        for policy, policies in totals.items():
            ref = prior['depths'][str(depth)]['totals'][policy]
            raw = policies['none']
            if (raw['retained_occurrences'],raw['distinct_triples']) != (ref['summed_labels'],ref['distinct_weighted_labels']):
                raise ArithmeticError('Unscreened schedule changed')
            metrics = {k: [policies[m][k] for m in METHODS] for k in raw}
            for k in ('table_requests','modular_inverses','row_images','local_pair_projections','prefix_entries',
                      'label_residue_tests','score_comparisons','endpoint_divmods','singleton_score_remainders',
                      'square_residue_entries','density_size_evaluations','density_winner_requests'):
                metrics[k] = [policies[m][k] for m in METHODS]
            results[str(depth)][policy] = dict(bin_visits=ref['visits'], true_labels_per_method=len(expected),
                metrics=metrics, density_check=dict(checks[policy]),
                chosen_primes={m:[h[p] for p in PRIMES] for m,h in chosen[policy].items()})
    return dict(cohort='All 40 product keys, both row policies and six complete depths from quotient-strip-cover-cost.json.',
                method_order=[str(m) for m in METHODS], primes=list(PRIMES),
                screen='In each nonempty integer interval keep z if z=a*x+b*y and x*y=N modulo the one chosen prime. Fixed methods use their named prime. Density minimizes the exact residue fraction. Fewest minimizes the actual interval count, stopping at zero. Ties use the smaller prime.',
                costs='Each product, row policy, depth and method starts with a cold table cache. Counts are summed across products, including the per-product peak labels. Row selection and charged bin visits are common to all methods. Table requests reduce both weights modulo a prime. One curve uses p-1 inverses. Each row image projects all local pairs. Density caches the winning prime by (a,b) and uses the closed field-image cardinality with a quadratic-residue table. Fewest scores a singleton by one remainder. For wider intervals it builds p prefix entries on first use and computes two endpoint divmods per score. The result census reuses an already known empty or full interval and otherwise tests every label against the selected image. It evaluates one discriminant per distinct retained triple. Factor references and validation use separate arithmetic. Zero discriminant square tests.',
                local_field_oracle=local_oracle(), expected_factors=expected,
                density_counterexample=witness, depths=results)


if __name__ == '__main__':
    if study() != json.loads(FIXTURE.read_text()):
        raise SystemExit('Complete-cover prime-wheel counts differ from the expected fixture')
    print('Verified ten complete prime images and fixed and per-bin choices over all 40 products.')
