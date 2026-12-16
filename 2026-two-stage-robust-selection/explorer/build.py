"""Refresh the offline snippets and comparison plot; no client-side fetches."""
import argparse
import base64
import csv
import hashlib
import json
import math
import re
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LEAN = ROOT / 'lean'


def policy(page):
    # Pin the offline explorer's inline blocks without enabling arbitrary inline code.
    def pin(tag):
        block, = re.findall(fr'<{tag}>(.*?)</{tag}>', page, re.S)
        digest = hashlib.sha256(block.encode()).digest()
        return "'sha256-" + base64.b64encode(digest).decode() + "'"

    return ('<meta http-equiv="Content-Security-Policy" content="default-src \'none\'; '
            f"script-src {pin('script')}; style-src {pin('style')}; img-src data:; "
            'base-uri \'none\'; form-action \'none\'">')


def gap_chart(values):
    def x(n):
        return 61 + 99 * math.log2(n)

    def y(ratio):
        return 235 - 292 * (float(ratio) - 1)

    lines = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 600 285" role="img" aria-labelledby="title desc">',
             '<title id="title">Sharp binary to fractional cost ratio at each size</title>',
             '<desc id="desc">The ratio is one for one item, 27/19 for three, and tends to e/(e−1) from below. Item count uses a logarithmic scale.</desc>',
             '<rect width="600" height="285" fill="#faf6ee"/>',
             '<g font-family="Lato, sans-serif" font-size="16" fill="#5e5449">',
             '<text x="15" y="24" fill="#211c18" font-weight="700">Binary optimum / LP optimum</text>',
             '<text x="570" y="24" text-anchor="end">Sharp examples · (17)</text>']
    for tick in (1, 1.2, 1.4, 1.6):
        lines += [f'<path d="M61 {y(tick):.2f}H556" stroke="#d5cbb8"/>',
                  f'<text x="48" y="{y(tick)+5:.2f}" text-anchor="end">{tick:.1f}</text>']
    for n in (1, 2, 4, 8, 16, 32):
        lines.append(f'<text x="{x(n):.2f}" y="258" text-anchor="middle">{n}</text>')
    lines += ['<text x="310" y="280" text-anchor="middle">Items (log scale)</text>',
              f'<path d="M61 {y(math.e/(math.e-1)):.2f}H556" stroke="#315847" stroke-width="2" stroke-dasharray="5 6"/>',
              '<text x="68" y="92" fill="#315847">Limit ≈ 1.582</text>']
    for n in range(1, 33):
        gap = Fraction(values[str(n)])
        if gap != Fraction(n**n, n**n - (n - 1)**n):
            raise ValueError(n)
        ink = '#9d412b' if n == 3 else '#1e4b7a'
        unit = 'item' if n == 1 else 'items'
        lines.append(f'<circle cx="{x(n):.2f}" cy="{y(gap):.2f}" r="{5 if n == 3 else 3.3}" fill="{ink}"><title>{n} {unit}: {float(gap):.6f}</title></circle>')
    lines += ['<path d="M226 119l22 29h14" stroke="#9d412b" stroke-width="1.6" fill="none"/>',
              '<text x="269" y="154" fill="#9d412b">3 items: 27/19 &gt; 4/3</text>', '</g></svg>']
    return '\n'.join(lines) + '\n'


def snippets():
    challenge = (LEAN / 'OPR14/Challenge.lean').read_text()
    statement = (LEAN / 'Statement.lean').read_text()
    data = {}
    for key, alias in zip('HPAR', ['reduction', 'scan', 'approximation', 'sharp_comparison'], strict=True):
        spec = challenge[challenge.index('def ' + key + ' : Prop'):].split('\n\n')[0]
        proof = statement[statement.index('theorem ' + alias + ' : Challenge.' + key):].split('\n\n')[0]
        data[key] = [spec, proof]
    with (ROOT / 'receipts/bounds.csv').open() as f:
        rows = list(csv.DictReader(f))
    data['cases'] = {r['id']: [r[k] for k in ('epsilon', 'L', 'A_J', 'A_U', 'fast_J', 'fast_U')] for r in rows}
    if len(data['cases']) != 613:
        raise ValueError('Missing benchmark cases')
    return json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('<', r'\u003c')


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--check', action='store_true')
    args = cli.parse_args()
    page = HERE / 'index.html'
    raw = page.read_text()
    html, count = re.subn(r'(<meta charset="utf-8">\n)(?:<meta http-equiv="Content-Security-Policy"[^>]*>\n)?',
                          lambda m: m[1] + policy(raw) + '\n', raw)
    if count != 1 or html.count('http-equiv="Content-Security-Policy"') != 1:
        raise ValueError('Expected one CSP immediately after the charset')
    html, count = re.subn(r'(<script id="data" type="application/json">).*?</script>',
                          lambda m: m[1] + snippets() + '</script>', html, flags=re.S)
    if count != 1:
        raise ValueError('Missing data slot')
    ratios = json.loads((ROOT / 'receipts/relaxation.json').read_text())['sharp_by_n']
    chart = gap_chart(ratios)
    html, count = re.subn(r'(<div id="plot">).*?</div>', lambda m: m[1] + chart + '</div>', html, flags=re.S)
    if count != 1:
        raise ValueError('Missing chart slot')
    for path, text in ((page, html), (ROOT / 'charts/comparison.svg', chart)):
        if not args.check:
            path.write_text(text)
        if path.read_text() != text:
            raise ValueError(f'Stale {path.name}')
        print(path.name, 'OK')


if __name__ == '__main__':
    main()
