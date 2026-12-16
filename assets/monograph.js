'use strict';
const $ = selector => document.querySelector(selector);
const view = $('#view');
const titles = ['Extragradient and the no-hedging dichotomy', 'Hierarchy collapse in robust optimization',
  'Descent on a star-convex surface', 'The windmill and the clique',
  'Two-stage selection under a continuous relative budget'];
const short = ['PEP', 'ARO', 'Star-Convex', 'WOWII', 'OPR14'];
const domains = ['Performance estimation', 'Adaptive robust optimization', 'Nonconvex optimization', 'Graph theory', 'Robust optimization'];
const descriptions = [
  'An increasing step schedule gives a sharp residual bound P(N) that decays like 1/N. Its asymptotic constant is one quarter of the published comparison bound.',
  'On the budget-two problem, Sherali–Adams needs n − 1 rounds to reach the adaptive value of one. A quadratic decision rule gets there at Lasserre level three.',
  'A larger denominator gives a smaller certified error. After six warmup steps, a step size of 7/4 eventually beats the convex unit-step reference, even without convexity.',
  'Each extra triangle widens the guaranteed gap in conjecture #402 by one. Three hub connections join the windmill to a clique of size 2m + 4.',
  'Buy some items now, then fill each quota after prices rise. One budget covers all price increases. How much can a fractional first purchase understate the cost of buying whole items?'
];
const alternatives = ['A spiral orbit in an orthogonal field', 'Parallel slices through a tetrahedron in a conic hull',
  'A green stair descending into a valley of concentric contours', 'Triangular blades linked to a many-sided cluster',
  'Three copper tiles selected along a diagonal cut through a raised grid'];
const axis = ['Normalized squared residual', 'Relaxation value', 'Error denominator', 'Windmill–clique topology',
  'Binary optimum / fractional optimum'];
const stamp = 'ARCHIVAL NOTE · NO PRIORITY CLAIM';
const num = i => `0${i+1}`;
let data;

function el(tag, cls, ...children) {
  const result = document.createElement(tag);
  if (cls) result.className = cls;
  result.append(...children);
  return result;
}
function button(label, action, cls) {
  const b = el('button', cls, label);
  b.type = 'button';
  b.addEventListener('click', action);
  return b;
}
function safePath(url) {
  // Only local file names and directory indexes, never escaped paths or dot segments.
  if (typeof url !== 'string' || url.includes('..') || !/^[\w-]+(?:[./][\w-]+)*\/?$/.test(url)) {
    throw Error('Invalid source path');
  }
  return url;
}
function link(label, url) {
  const a = el('a', '', label);
  a.href = safePath(url);
  return a;
}
function picture(i) {
  const img = el('img', 'plate');
  img.alt = alternatives[i];
  img.addEventListener('error', () => {
    const note = el('p', 'fallback', `Plate ${num(i)} unavailable. ${img.alt}.`);
    note.role = 'status';
    img.replaceWith(note);
  });
  img.src = safePath(data.works[i].art);
  return img;
}
function details(label, ...children) {
  return el('details', '', el('summary', '', label), ...children);
}
function range(name, min, max, value, action) {
  const r = el('input');
  Object.assign(r, {type: 'range', min, max, value});
  r.setAttribute('aria-label', name);
  r.addEventListener('input', () => action(r.valueAsNumber));
  return r;
}

// The lead figure and the full chapter chart have independent controls.
const dimensions = [4, 5, 6, 8, 10, 12, 16];
function chart(i, lead = false) {
  const state = {n: 8, m: 6, items: 3, N: i === 0 ? 8 : 84, k: 3, mode: 'discrete'};
  const cursorKey = i === 1 ? 'k' : i === 4 ? 'items' : 'N';
  const fig = el('figure', 'chart');
  fig.dataset.work = lead ? 'lead' : short[i];
  const header = el('div', 'charthead', el('strong', '', axis[i]));
  const canvas = Charts.svg('svg', {class: 'plot', role: 'img', 'aria-label': axis[i]});
  const meter = el('div', 'meter');
  meter.setAttribute('aria-live', 'polite');
  meter.setAttribute('aria-atomic', 'true');
  const controls = el('div', 'sliders');
  const note = el('figcaption', 'chartnote');
  const inputs = {};
  let source, plot;
  function slider(key, min, max, label) {
    const out = el('span', 'digits');
    const input = range(label, min, max, key === 'n' ? dimensions.indexOf(state.n) : state[key], val => {
      state[key] = key === 'n' ? dimensions[val] : val;
      if (key === 'n') state.k = Math.min(state.k, state.n-1);
      if (key === 'n' || key === 'm') draw();
      else readout();
    });
    input.dataset.param = key;
    inputs[key] = {input, out};
    controls.append(el('label', 'fader', out, input));
  }
  if (i === 2) {
    const modes = el('div', 'modes');
    ['discrete', 'closed'].forEach(mode => {
      const b = button(mode === 'closed' ? 'Closed' : 'Discrete', () => {
        state.mode = mode;
        state.N = Math.min(state.N, data.star[mode].length);
        for (const key of modes.children) key.setAttribute('aria-pressed', String(key === b));
        draw();
      });
      b.setAttribute('aria-pressed', String(state.mode === mode));
      modes.append(b);
    });
    header.append(modes);
  }
  if (i === 4) slider('items', 1, data.selection.ratios.length, 'Items n');
  else if (i === 3) slider('m', 2, 20, 'Triangles m');
  else if (i === 1) {
    slider('n', 0, dimensions.length-1, 'Dimension n');
    slider('k', 0, state.n-1, 'Level k');
  } else slider('N', 1, i === 0 ? 40 : 200, 'Iterations N');

  function readout() {
    const n = state[cursorKey];
    const values = [];
    if (i === 1) inputs.k.input.max = state.n-1;
    if (i === 2) inputs.N.input.max = data.star[state.mode].length;
    for (const [key, {input, out}] of Object.entries(inputs)) {
      input.value = key === 'n' ? dimensions.indexOf(state.n) : state[key];
      out.textContent = `${key === 'items' ? 'n' : key} = ${state[key]}`;
      input.setAttribute('aria-valuetext', out.textContent);
    }
    function add(key, label, value, color) {
      const item = el('div', `reading ink${color}`, el('span', '', label), el('b', '', value));
      item.dataset.key = key;
      values.push(item);
    }
    if (i === 3) {
      const g = data.wowii.family[state.m];
      add('V', 'Vertices', g.vertices, 1);
      add('E', 'Edges', g.edges.length, 1);
      add('gamma', 'γ₂', `≥ ${g.gamma2_lb}`, 2);
      add('rhs', 'RHS', `≤ ${g.rhs_ub}`, 2);
      add('gap', 'Gap', `≥ ${g.gap_lb}`, 1);
      note.textContent = 'Three hub connections. Exhaustive computation gives γ₂(G₂) = 5.';
    } else {
      plot.mark(n);
      for (const {key, label, values: rows, color} of source.series) {
        const v = rows[n-source.first];
        if (v === null) continue;
        const value = i === 1 ? (key === 'Las' ? (n === 2 ? '10/9' : '1') : source.exact[n]) :
          v.toFixed(i === 0 || i === 4 ? 6 : 2);
        add(key, label, value, color);
      }
      if (i === 0) note.textContent = 'Rounded values · P(3) = ' + data.pep.P3 + ' · Published bound 4/(N + 4).';
      if (i === 1) note.textContent = 'Quadratic Lasserre: level 2 → 10/9 (n ≥ 4), level 3 → 1 (n ≥ 3).';
      if (i === 4) note.textContent = n === 3 ? 'Three items: V = 9 and L∗ = 19/3, so V/L∗ = 27/19.' :
        'Rounded · Sharp ratio 1 / [1 − (1 − 1/n)ⁿ] for L∗ > 0. Each integer size has a matching example.';
      if (i === 2 && lead) {
        const [ref, a4] = source.series.map(s => s.values[n-1]);
        note.textContent = a4 === null ? 'The closed A4 bound starts at N = 41.' :
          `A4 − (4N + 2) ≈ ${a4 > ref ? '+' : ''}${(a4-ref).toFixed(3)} · ${a4 > ref ? 'Above' : 'Below'} the convex reference.`;
      } else if (i === 2) note.textContent = state.mode === 'closed' ?
        'Rounded · A2 starts at 9, A1 at 11, A4 at 41. A3 follows the exact recurrence.' :
        (n === 1 ? data.star.zero : 'Rounded · Textbook 2N and convex 4N + 2 are reference denominators.');
    }
    meter.replaceChildren(...values);
    const summary = [...Object.values(inputs).map(v => v.out.textContent), ...values.map(v => `${v.firstChild.textContent} ${v.lastChild.textContent}`)];
    canvas.setAttribute('aria-label', [axis[i], ...summary].join(', '));
  }
  function draw() {
    if (!canvas.clientWidth) return;
    if (i === 3) Charts.graph(canvas, state.m, data.wowii.family[state.m]);
    else {
      source = Charts.model(data, i, state, lead);
      plot = Charts.plot(canvas, source, i);
    }
    readout();
  }
  function scrub(e) {
    if (!plot || (e.type === 'pointermove' && e.pointerType !== 'mouse')) return;
    const n = plot.nearest(e.clientX - canvas.getBoundingClientRect().left);
    if (state[cursorKey] !== n) { state[cursorKey] = n; readout(); }
  }
  canvas.addEventListener('pointermove', scrub);
  canvas.addEventListener('pointerdown', scrub);
  fig.append(header, canvas, controls, meter, note);
  const observer = new ResizeObserver(draw);
  observer.observe(canvas);
  return fig;
}

function commentary(i) {
  return [
    [data.pep.crossover, `At N = 3 the cocoercive unit-step to Silver gradient ratio is ${data.pep.separation} ∈ ℚ(√2). Challenge.lean locks > 3.5; separation358 in Statement.lean proves > 3.58 with a rank-one certificate over ℤ[√2].`],
    ['For 0 ≤ k ≤ n − 2, the value is (3n − k)/(2n). The penultimate value is (n + 1)/n, then it drops to 1 at k = n − 1.'],
    ['A1 and A2 first exceed 2N at 28 and 18 in closed form. A4 passes 4N + 2 at 84 in the discrete recurrence and at 810 in the closed bound.', data.star.zero],
    ['The archival note also proves #137 for connected nontrivial graphs and #356 for trees with more than two vertices.', ...data.wowii.attribution.map(t => t.replaceAll('$', '').replaceAll('\\gamma_2', 'γ₂').replaceAll('\\mathrm{RHS}', 'RHS').replaceAll('\\text{gap}', 'gap').replaceAll('G_2', 'G₂'))],
    ['For n items the largest ratio is 1 / [1 − (1 − 1/n)ⁿ]. Integer examples attain it at every size, and it approaches e/(e − 1).',
      'Lean checks the reduction, exact scan, approximation guarantees and sharp LP comparison. Strong NP-completeness, polynomial time for bounded quotas and the FPTAS running time are paper arguments.']
  ][i];
}
function benchmarks() {
  const box = el('section', 'snapshot', el('h3', '', data.sdp.label), el('p', '', 'Clarabel · tolerance 10⁻¹⁰ · * inaccurate. Only sampled horizons are shown.'));
  for (const metric of ['1/P', 'P']) {
    const rows = data.sdp.runs.filter(r => r.metric === metric);
    const methods = [...new Set(rows.map(r => r.method))];
    const table = el('table', '', el('caption', '', metric === 'P' ? 'Silver · gap P' : 'Inverse relaxation · 1/P'));
    table.append(el('thead', '', el('tr', '', ...['N', ...methods].map(s => el('th', '', s)))));
    const body = el('tbody');
    for (const n of new Set(rows.map(r => r.N))) {
      const tr = el('tr', '', el('th', '', n));
      for (const method of methods) {
        const run = rows.find(r => r.N === n && r.method === method);
        const cell = el('td', '', run.value.toFixed(metric === 'P' ? 6 : 4) + (run.status === 'optimal' ? '' : '*'));
        cell.dataset.status = run.status;
        tr.append(cell);
      }
      body.append(tr);
    }
    table.append(body);
    box.append(table);
  }
  box.append(link('sdp_benchmark.py', data.sdp.source));
  return box;
}
function audits() {
  return data.audits.map((url, i) => link(['Audit I', 'Audit II', 'verify.sh'][i], url));
}
function statements(w) { return w.statements.map(url => link(url.split('/').at(-1), url)); }
function snippet(s) { return el('pre', '', el('code', '', s.snippet)); }
function hash(s) { return el('code', 'digest', `SHA-256  ${s.sha256}`); }

function render() {
  const hero = el('section', 'cover', el('div', 'covercopy',
    el('span', 'folio', 'Research monograph   /   Vol. 01'),
    el('h1', '', 'The shape ', el('em', '', 'of a bound')),
    el('p', '', 'Four papers and an archival note on the limits of optimization and graph theory. Nineteen theorems, checked in Lean 4.')), picture(2));
  const lead = el('section', 'lead measure', el('div', '',
    el('span', 'folio', 'From paper 03   /   Star-convex descent'),
    el('h2', '', 'The 84th step'),
    el('p', '', 'At step 83 the new denominator still trails the convex reference. One step later it pulls ahead. The closed formula takes 810 steps to do the same.'),
    button('Read paper 03 ↓', () => $('#chapter-2').scrollIntoView(), 'jump')), chart(2, true));
  view.replaceChildren(hero, lead);
  // Keep the original asset indices and chapter anchors, with the appendix last.
  [0, 1, 2, 4, 3].forEach((i, position) => {
    const w = data.works[i];
    const aside = el('aside', '', el('span', 'folio', `Lean 4   /   ${w.theorems} theorems`),
      ...w.specs.map(s => el('div', 'pin', s.name, el('code', '', s.prefix))),
      el('p', '', i === 3 ? 'Independent formalizations. No priority claim.' : 'Hashes pin the specifications, not the illustrations or numerical experiments.'),
      el('div', 'links', ...statements(w)));
    if (i !== 2) aside.prepend(picture(i));
    const body = el('div', 'prose', el('span', 'folio', i === 3 ? `Appendix   /   ${stamp}` : `Paper ${num(position)}   /   ${domains[i]}`),
      el('h2', '', titles[i]), el('p', '', descriptions[i]), chart(i),
      ...commentary(i).map(t => el('p', '', t)), el('div', 'links', link('Read PDF ↗', w.pdf), link('Proof explorer ↗', w.explorer)));
    if (i === 2) body.append(details('Clarabel benchmarks · 20 runs', benchmarks()));
    if (i === 4) body.append(link('Exact ratios · JSON', data.selection.source));
    body.append(details(`Challenge.lean · ${w.specs.length} ${w.specs.length === 1 ? 'specification' : 'specifications'}`,
      ...w.specs.flatMap(s => [link(`${s.name} · line ${s.line}`, s.url), snippet(s), hash(s)])));
    const chapter = el('article', `measure chapter ${i === 3 ? 'appendix' : ''}`, body, aside);
    chapter.id = `chapter-${i}`;
    view.append(chapter);
  });
  view.append(el('footer', 'measure links', 'Reproduction', ...audits()));
}

async function load() {
  view.replaceChildren(el('p', 'status', 'Loading verified series…'));
  try {
    const response = await fetch('assets/data.json');
    if (!response.ok) throw Error('Dataset unavailable');
    const parsed = await response.json();
    if (parsed.works.length !== short.length) throw Error('Missing work');
    for (const w of parsed.works) [w.pdf, w.explorer, w.art, ...w.statements, ...w.specs.map(s => s.url)].forEach(safePath);
    [...parsed.audits, parsed.sdp.source, parsed.selection.source].forEach(safePath);
    data = parsed;
    render();
  } catch {
    const alert = el('p', 'status', 'Research data unavailable. Could not load assets/data.json. ',
      button('Retry', () => location.reload()));
    alert.role = 'alert';
    view.replaceChildren(alert);
  }
}
load();
