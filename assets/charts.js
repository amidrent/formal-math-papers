/* All plotted ordinates and topology come from scripts/build_showcase_data.py; indices are integer horizons. */
'use strict';
const Charts = (() => {
  function svg(tag, attributes, label) {
    const el = document.createElementNS('http://www.w3.org/2000/svg', tag);
    for (const [name, value] of Object.entries(attributes)) el.setAttribute(name, value);
    if (label !== undefined) el.textContent = label;
    return el;
  }

  function model(data, work, state, lead) {
    const line = (key, label, values, color, dash = '') => ({key, label, values, color, dash});
    if (work === 0) return {
      first: 1, top: .8, bottom: 0, ticks: [1, 10, 20, 30, 40],
      series: [line('P(N)', 'Increasing EG', data.pep.P, 1),
        line('4/(N+4)', data.pep.label, data.pep.glg, 2, '6 4')]
    };
    if (work === 1) {
      const {SA, exact, Las_2, Las_3} = data.aro[state.n];
      return {first: 0, top: 1.5, bottom: 1, ticks: SA.map((_, i) => i), exact,
        series: [line('SA', 'Sherali–Adams', SA, 1),
          line('Las', 'Lasserre', SA.map((_, k) => [null, null, Las_2, Las_3][k] ?? null), 2)]};
    }
    if (work === 4) {
      const {ratios, limit} = data.selection;
      return {first: 1, bottom: 1, top: 1.6, ticks: [1, 8, 16, 24, 32],
        series: [line('V/L∗', 'Sharp ratio', ratios, 1),
          line('e/(e−1)', 'Limit', ratios.map(() => limit), 2, '6 4')]};
    }
    const rows = data.star[state.mode];
    const series = Object.keys(rows[0]).map((key, i) => {
      const id = key.split('_')[0];
      return line(id, i < 2 ? id : `Thm ${id}`, rows.map(r => r[key]),
        [5, 2, 4, 3, 6, 1][i], ['2 4', '7 4', '5 2 1 2', '', '3 2', ''][i]);
    });
    const unit = rows.length / 4;
    return {first: 1, bottom: 0, top: rows.length * 4.4,
      ticks: [1, unit, 2*unit, 3*unit, 4*unit], series: lead ? [series[1], series[5]] : series};
  }

  function plot(canvas, source, work) {
    const {first, top, bottom, ticks, series} = source;
    const w = canvas.clientWidth, h = canvas.clientHeight;
    const last = ticks.at(-1), left = w < 450 ? 35 : 48;
    const labels = w >= 480 && work !== 1;
    const right = w - (labels ? 100 : 21), floor = h - 33;
    const x = n => left + (n-first)/(last-first)*(right-left);
    const y = v => floor - (v-bottom)/(top-bottom)*(floor-16);
    const path = (d, cls, attrs = {}) => svg('path', {d, class: cls, fill: 'none', ...attrs});
    const axis = svg('g', {class: 'axes'});
    const divisions = work === 1 ? 5 : 4;
    for (let i = 0; i <= divisions; i++) {
      const value = bottom + (top-bottom)*i/divisions;
      axis.append(path(`M${left} ${y(value)}H${right}`, 'gridline'),
        svg('text', {x: left-8, y: y(value)+4, 'text-anchor': 'end'}, +value.toFixed(2)));
    }
    for (const tick of ticks) {
      if (work === 1 && (right-left)/last < 24 && tick % 2 && tick !== last) continue;
      axis.append(path(`M${x(tick)} 16V${floor}`, 'tickline'),
        svg('text', {x: x(tick), y: floor+21, 'text-anchor': 'middle'}, tick));
    }
    canvas.setAttribute('viewBox', `0 0 ${w} ${h}`);
    canvas.replaceChildren(axis);
    const ends = [];
    for (const {values, color, key, dash} of series) {
      let d = '', pen = 'M';
      const cls = `ink${color}`;
      values.forEach((v, i) => {
        if (v === null) { pen = 'M'; return; }
        const cx = x(i+first), cy = y(v);
        if (key === 'Las' || work === 1) {
          canvas.append(svg('circle', {class: `point ${cls}`, cx, cy, r: key === 'Las' ? 5 : 3}));
        }
        d += `${pen}${cx.toFixed(3)},${cy.toFixed(3)}`;
        pen = 'L';
      });
      if (key !== 'Las') canvas.append(path(d, `curve ${cls}`, {'stroke-dasharray': dash || 'none', 'data-key': key}));
      if (labels) ends.push({key, cls, end: y(values.at(-1))});
    }
    // Separate endpoint labels, without moving the underlying curves.
    let next = 14;
    ends.sort((a, b) => a.end - b.end).forEach(({key, cls, end}) => {
      const pos = Math.max(next, end);
      canvas.append(path(`M${right} ${end}l16 ${pos-end}h6`, `leader ${cls}`),
        svg('text', {x: right+27, y: pos+4, class: 'direct'}, key));
      next = pos+18;
    });
    const cursor = svg('g', {class: 'cursor'});
    canvas.append(cursor);
    return {
      nearest(px) { return Math.max(first, Math.min(last, Math.round(first+(px-left)/(right-left)*(last-first)))); },
      mark(n) {
        const cx = x(n);
        cursor.replaceChildren(path(`M${cx} 9V${floor}`, 'hair'));
        for (const {values, color, key} of series) {
          const v = values[n-first];
          if (v !== null) cursor.append(svg('circle', {cx, cy: y(v), r: 4, class: `point ink${color}`, 'data-key': key}));
        }
      }
    };
  }

  function graph(canvas, m, data) {
    const coords = [[137, 130]];
    function add(cx, angle) { coords.push([cx+108*Math.cos(angle), 130+108*Math.sin(angle)]); }
    for (let i = 0; i < m; i++) {
      for (const side of [-.28, .28]) add(137, 2*Math.PI*(i+.5+side)/m);
    }
    for (let i = 0; i < 2*m+4; i++) add(421, Math.PI+2*Math.PI*(i-1)/(2*m+4));
    canvas.setAttribute('viewBox', '0 0 558 260');
    const edges = data.edges.map(([a,b]) => svg('line', {
      x1: coords[a][0], y1: coords[a][1], x2: coords[b][0], y2: coords[b][1],
      class: b <= 2*m ? 'blade' : a === 0 ? 'connection' : 'clique'
    }));
    canvas.replaceChildren(...edges, ...coords.map(([cx,cy], i) =>
      svg('circle', {cx, cy, r: i === 0 ? 7 : 4, class: i === 0 ? 'hub' : 'vertex'})));
  }

  return {svg, model, plot, graph};
})();
