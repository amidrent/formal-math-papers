"""Build the offline showcase from pinned specifications and analytical recurrences."""
import argparse
import hashlib
import json
import re
from fractions import Fraction
from itertools import combinations
from math import e, isclose, sqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ASSETS = ROOT / 'assets'
PACKAGES = ('2026-pep-extragradient-dichotomy', '2026-robust-aro-hierarchies',
            '2026-star-convex-gd-lyapunov', '2026-graph-conjectures-lean4',
            '2026-two-stage-robust-selection')


def link(path):
    assert path.is_file() and path.resolve().is_relative_to(ROOT), path
    url = path.relative_to(ROOT).as_posix()
    assert re.fullmatch(r'[\w-]+(?:[./][\w-]+)*', url, re.ASCII), url
    return url.removesuffix('index.html') if path.name == 'index.html' else url


def sources():
    challenges = sorted(ROOT.glob('2026-*/lean/[A-Z]*/**/Challenge.lean'))
    assert len(challenges) == 12
    works = []
    for i, name in enumerate(PACKAGES):
        package = ROOT / name
        lean = package / 'lean'
        pins = {p: digest for digest, p in (line.split() for line in
                (lean / 'specs.sha256').read_text().splitlines()) if p.endswith('/Challenge.lean')}
        files = [f for f in challenges if lean in f.parents]
        assert len(files) == len(pins) == (2, 5, 1, 3, 1)[i]
        specs = []
        for file in files:
            raw = file.read_bytes()
            digest = hashlib.sha256(raw).hexdigest()
            assert digest == pins[file.relative_to(lean).as_posix()], file
            lines = raw.decode().splitlines(keepends=True)
            starts = [k for k, line in enumerate(lines) if re.fullmatch(r'def \w+ : Prop :=\s*', line)]
            if file.parent.name == 'OPR14':
                assert [lines[k].split()[1] for k in starts] == list('HPAR')
                start = starts[0]
                snippet = ''.join(lines[start:lines.index('end OPR14.Challenge\n')]).rstrip() + '\n'
            else:
                start, = starts
                end = next(k for k in range(start, len(lines)) if lines[k].startswith('end Challenge'))
                while not lines[end-1].strip():
                    end -= 1
                snippet = ''.join(lines[start:min(start+16, end)])
                assert len(snippet.splitlines()) == {'WOWII137': 4, 'WOWII356': 8, 'WOWII402': 10}.get(file.parent.name, 16)
            specs.append(dict(name=file.parent.name, url=link(file), sha256=digest,
                              prefix=digest[:12], line=start+1, snippet=snippet))
        statements = [link(p) for p in sorted(lean.glob('Statement*.lean'))]
        assert len(statements) == (1, 1, 1, 3, 1)[i]
        art, = (ASSETS / 'art').glob(f'art_0{i+1}_*.jpg')
        works.append(dict(pdf=link(package / 'paper/paper.pdf'), explorer=link(package / 'explorer/index.html'),
                          statements=statements, specs=specs, theorems=(2, 5, 5, 3, 4)[i], art=link(art)))
    assert sum(w['theorems'] for w in works) == 19
    assert works[4]['art'] == 'assets/art/art_05_robust_selection.jpg'
    return works


def pep():
    p = [1, Fraction(3, 4), Fraction(9, 16)]
    # At k=2 the polynomial is 9x² - 25x + 9, with the smaller root below 1.
    assert (p[2].numerator, p[2].denominator + p[2].numerator) == (9, 25)
    assert 25**2 - 4*9**2 == 301
    for k in range(2, 40):
        a = p[k]
        b = 2*a / (1+a + sqrt((1+a)**2 - 4*a*a))  # rationalized smaller root
        assert 0 < b < a and isclose(a*(1-b+b*b), b, rel_tol=1e-14)
        p.append(b)
    assert isclose(p[3], (25-sqrt(301))/18, rel_tol=1e-14)
    # Compare in Q(√2), without rounding the separation.
    assert 2*(27*12)**2 > (256*Fraction(358, 100) - 27*17)**2
    assert 'theorem separation358' in (ROOT / PACKAGES[0] / 'lean/Statement.lean').read_text()
    return dict(P=list(map(float, p[1:])), P3='(25 − √301)/18',
                glg=[4/(n+4) for n in range(1, 41)], label='GLG (2022) published upper bound',
                separation='27(17 + 12√2)/256',
                crossover='At N = 8 the numerical all-pairs PEP for constant step 1/√2 falls below P(N) through non-consecutive constraints. The published bound is not that PEP value.')


def aro():
    series = {}
    for n in (4, 5, 6, 8, 10, 12, 16):
        SA = [Fraction(3*n-k, 2*n) for k in range(n-1)] + [Fraction(1)]
        assert SA[0] == Fraction(3, 2)
        assert SA[n - 2] == Fraction(n + 1, n)
        assert SA[n - 1] == Fraction(1, 1)
        assert all(SA[k] > 1 for k in range(n - 1))
        series[n] = dict(SA=list(map(float, SA)), exact=list(map(str, SA)), Las_2=10/9, Las_3=1)
    return series


def recA(kappa, n):
    # MasterVariational.lean: factor z-κ = (4-κ)(1-s) out of WVar.
    a, weight = 0., 1.
    for k in range(1, n+1):
        s = k/n
        w = (1-s) * (4/(4-(4-kappa)*s))**(4/(4-kappa))
        a += w + sqrt(kappa * (weight-w) * a)
        weight = w
    return a


def star():
    discrete, closed = [], []
    a = 1.
    for n in range(1, 1001):
        base = dict(Textbook=2*n, Convex=4*n+2)
        closed.append(dict(**base, A1_closed=2*4**(1/3)*(n-10) if n >= 11 else None,
                           A2_closed=2*(8/3)**(3/5)*(n-8) if n >= 9 else None, A3_exact=2*a,
                           A4_closed=3.5*16**(1/15)*(n-40) if n >= 41 else None))
        if n <= 200:
            discrete.append(dict(**base, A1=2*recA(1, n), A2=2*recA(1.5, n), A3=2*a,
                                 A4=2*n if n <= 6 else 12+3.5*recA(.25, n-6)))
        h = (1-a+sqrt((a-1)**2+8*a))/2
        a += h
        assert isclose(h, 2*a/(a+1), rel_tol=1e-12)
    assert discrete[0]['A1'] == discrete[0]['A2'] == 0
    assert [round(discrete[n-1]['A3'], 2) for n in (1,2,3,5,7,10,15,20,40,60)] == [
         2., 4.83, 8.03, 14.96, 22.25, 33.48, 52.62, 72.01, 150.56, 229.73]
    assert [round(discrete[n-1]['A4'], 2) for n in (6,7,10)] == [12., 12., 25.96]
    assert round(discrete[82]['A4'], 3) == 333.845 < 334
    assert round(discrete[83]['A4'], 3) == 338.056 > 338
    for key, first, cross, ref in [('A1_closed',11,28,'Textbook'), ('A2_closed',9,18,'Textbook'),
                                    ('A4_closed',41,810,'Convex')]:
        assert all((r[key] is None) == (n < first) for n, r in enumerate(closed, 1))
        before, after = closed[cross-2:cross]
        assert before[key] < before[ref] and after[key] > after[ref]
    return dict(discrete=discrete, closed=closed,
                zero='At N = 1, A1 and A2 have zero discrete accumulation, not a finite error bound.')


def snapshot():
    # sdp_benchmark.py, printed precision. Table 2 omits both N=8 solves.
    ns = [1, 2, 3, 5, 8, 10, 15, 20]
    runs = []
    for name, horizons, values, inaccurate in [
        ('Unit', ns, [4.5616,7.3612,10.5772,17.7381,28.5350,35.7365,53.7443,71.7547], {20}),
        ('Shifted-THG', ns, [4.5616,8.1498,12.7299,23.3038,40.1476,51.7300,81.3532,111.5304], {8,15,20}),
        ('Silver', [1,3,7,15], [.221176,.113744,.235479,5.394020], {15})]:
        assert len(horizons) == len(values)
        for n, value in zip(horizons, values):
            runs.append(dict(method=name, N=n, value=value, metric='P' if name == 'Silver' else '1/P',
                             status='optimal_inaccurate' if n in inaccurate else 'optimal'))
    assert len(runs) == 20 and sum(r['status'] == 'optimal_inaccurate' for r in runs) == 5
    return dict(source=link(ROOT / PACKAGES[2] / 'sdp_benchmark.py'), tol=1e-10, runs=runs,
                label='Finite-point SDP relaxation (outside Lean 4)')


def graphs():
    family = {}
    for m in range(2, 21):
        clique = list(range(2*m+1, 4*m+5))
        edges = [(0, v) for v in range(1, 2*m+1)] + [(2*i+1, 2*i+2) for i in range(m)]
        edges += list(combinations(clique, 2)) + [(0, v) for v in clique[:3]]
        adj = {}
        for u, v in edges:
            adj.setdefault(u, set()).add(v)
            adj.setdefault(v, set()).add(u)
        assert len(adj) == 4*m+5
        assert len(set(edges)) == len(edges) == 3*m + (2*m+4)*(2*m+3)//2 + 3
        # Each blade needs one vertex with the hub, both without it; the clique needs two.
        gamma2_lb = min(1+m, 2*m) + 2
        low = {v for v in adj if len(adj[v]) == 2}
        high = {v for v in adj if len(adj[v]) == max(map(len, adj.values()))}
        assert all(adj[v] & {0, clique[0]} for v in adj)  # total dominating pair
        rhs_ub = 2*(sum(not adj[v] & low for v in low) + sum(len(s & high) == 1 for s in adj.values()) + 2)
        gap_lb = gamma2_lb-rhs_ub
        assert gamma2_lb == m+3 and rhs_ub == 4 and gap_lb == m-1
        family[m] = dict(vertices=len(adj), edges=edges, gamma2_lb=gamma2_lb, rhs_ub=rhs_ub, gap_lb=gap_lb)
        if m == 2:
            gamma2 = next(k for k in range(len(adj)+1) for d in combinations(adj, k)
                          if all(len(adj[v].intersection(d)) >= 2 for v in adj.keys()-set(d)))
            assert gamma2 == 5
            family[m]['gamma2'] = gamma2
    readme = (ROOT / PACKAGES[3] / 'README.md').read_text()
    attribution = [line[2:].replace('**', '').replace('`', '') for line in readme.splitlines()
                   if line.startswith('> ') and ('Priority &' in line or line.startswith('> - **#'))]
    # Cite upstream by issue/PR and date, without personal names or account handles.
    citation = re.compile(r'\((Dec \d+(?:, 2026)?)[;,] [^()]+\)')
    attribution = [citation.sub(r'(\1)', line) for line in attribution]
    assert len(attribution) == 4 and all(x in ' '.join(attribution) for x in
        ('#10209','#10549','#10389','#10486','#10612','DeLaViña','Nov 24','Dec 4'))
    return dict(family=family, attribution=attribution, priority_claim=False)


def selection():
    path = ROOT / PACKAGES[4] / 'receipts/relaxation.json'
    ratios = json.loads(path.read_text())['sharp_by_n']
    assert len(ratios) == 32
    exact = [Fraction(ratios[str(n)]) for n in range(1, 33)]
    for n, value in enumerate(exact, 1):
        assert value * (1 - Fraction(n-1, n)**n) == 1
    assert exact[2] == Fraction(27, 19)
    return dict(ratios=list(map(float, exact)), limit=e/(e-1), source=link(path))


def check_page():
    html = (ROOT / 'index.html').read_text()
    policy, = re.findall(r'http-equiv="Content-Security-Policy" content="([^"]+)"', html)
    assert policy == ("default-src 'self'; script-src 'self'; style-src 'self'; img-src 'self' data:; "
                      "font-src 'self'; connect-src 'self'; object-src 'none'; base-uri 'none'")
    paths = re.findall(r'(?:src|href)="(assets/[^" ]+)"', html)
    assert paths == ['assets/monograph.css', 'assets/charts.js', 'assets/monograph.js']
    for path in paths:
        link(ROOT / path)
    for path in [ROOT / 'index.html', *ASSETS.glob('*.js'), ROOT / PACKAGES[4] / 'explorer/index.html']:
        assert 'innerHTML' not in path.read_text(), path


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required; disable Python optimization')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='Check the published data without writing')
    args = parser.parse_args()
    check_page()
    data = dict(works=sources(), pep=pep(), aro=aro(), star=star(), sdp=snapshot(), wowii=graphs(),
                selection=selection(),
                audits=[link(ROOT / name) for name in ('REFEREE_AUDIT_2026_12.md',
                         'REFEREE_AUDIT_WAVE2_2026_12.md', 'verify.sh')])
    output = ASSETS / 'data.json'
    encoded = json.dumps(data, ensure_ascii=False, allow_nan=False, separators=(',', ':')) + '\n'
    if args.check:
        assert output.read_text() == encoded, 'Stale assets/data.json; rerun scripts/build_showcase_data.py'
    else:
        output.write_text(encoded)
    print('PASS: EG 40 · SA 7 · GD 200/1000 · SDP 20 · G_m 19 · OPR14 32 · Challenge SHA-256 12/12 · '
          '7 Statements · 19 theorems · JSON · all links · CSP · no innerHTML')
