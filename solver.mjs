// Core solver machinery for the nonogram entry.  The grid uses 1 for filled and 2 for empty;
// 0 is reserved for unknown in the exact-propagation code.
export const UNKNOWN = 0;
export const FILLED = 1;
export const EMPTY = 2;

export function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

export function lineClue(bits) {
  const out = [];
  let run = 0;
  for (const c of bits) {
    if (c === FILLED) run++;
    else if (run) {
      out.push(run);
      run = 0;
    }
  }
  if (run) out.push(run);
  return out;
}

function sameClue(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

export function verifyGrid(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const line = new Int8Array(Math.max(W, H));
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) line[x] = grid[y * W + x];
    if (!sameClue(lineClue(line.subarray(0, W)), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) line[y] = grid[y * W + x];
    if (!sameClue(lineClue(line.subarray(0, H)), cols[x])) return false;
  }
  return true;
}

// A small deterministic generator.  Its output is used only for search choices, never for answer bytes.
export function makeRng(seed) {
  let a = seed >>> 0;
  return function rng() {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// Compile one line clue into a deterministic finite automaton.  States are the positions in
// the canonical block/separator pattern; gaps loop on empty cells.  The number of states is
// at most n+1 because the minimal arrangement length is at most n.
export function compileAutomaton(clue) {
  const k = clue.length;
  const gap = new Int32Array(k + 1);
  let count = 0;
  for (let j = 0; j <= k; j++) gap[j] = count++;
  const sep = new Int32Array(k + 1).fill(-1);
  for (let j = 1; j < k; j++) sep[j] = count++;
  // remBase[j] is the state after the first cell of block j, with clue[j]-1 filled
  // cells still owed.  A one-cell block therefore has no state of its own.
  const remBase = new Int32Array(k).fill(-1);
  for (let j = 0; j < k; j++) {
    if (clue[j] > 1) {
      remBase[j] = count;
      count += clue[j] - 1;
    }
  }
  const trans0 = new Int16Array(count).fill(-1);
  const trans1 = new Int16Array(count).fill(-1);
  const afterBlock = (j) => (j === k - 1 ? gap[k] : sep[j + 1]);
  const enterBlock = (j) => (clue[j] === 1 ? afterBlock(j) : remBase[j]);
  for (let j = 0; j <= k; j++) {
    const g = gap[j];
    trans0[g] = g;
    if (j < k) trans1[g] = enterBlock(j);
  }
  for (let j = 1; j < k; j++) trans0[sep[j]] = gap[j];
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let r = len - 1; r >= 1; r--) {
      const st = remBase[j] + (len - 1 - r);
      trans1[st] = r === 1 ? afterBlock(j) : remBase[j] + (len - r);
    }
  }
  return { clue, k, states: count, start: gap[0], accept: gap[k], trans0, trans1 };
}

// Minimum Hamming distance from the column at x to any string accepted by comp.

export function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}


function supportScratch(maxN, maxS) {
  return {
    f: new Float64Array((maxN + 1) * maxS),
    b: new Float64Array((maxN + 1) * maxS),
    fill: new Float64Array(maxN),
    empty: new Float64Array(maxN),
  };
}

// Exact arrangement counts for one partially fixed line.  fill[x]/empty[x] are the numbers of
// valid completions with that value at x; a zero means that value is impossible.
export function automatonSupportLine(line, comp, scratch) {
  const n = line.length;
  const S = comp.states;
  const size = (n + 1) * S;
  const f = scratch.f;
  const b = scratch.b;
  f.fill(0, 0, size);
  b.fill(0, 0, size);
  f[comp.start] = 1;
  for (let pos = 0; pos < n; pos++) {
    const fixed = line[pos];
    const can0 = fixed !== FILLED;
    const can1 = fixed !== EMPTY;
    const a = pos * S;
    const z = (pos + 1) * S;
    for (let s = 0; s < S; s++) {
      const v = f[a + s];
      if (v === 0) continue;
      if (can0) {
        const t = comp.trans0[s];
        if (t >= 0) f[z + t] += v;
      }
      if (can1) {
        const t = comp.trans1[s];
        if (t >= 0) f[z + t] += v;
      }
    }
  }
  b[n * S + comp.accept] = 1;
  for (let pos = n - 1; pos >= 0; pos--) {
    const fixed = line[pos];
    const can0 = fixed !== FILLED;
    const can1 = fixed !== EMPTY;
    const a = pos * S;
    const z = (pos + 1) * S;
    for (let s = 0; s < S; s++) {
      let sum = 0;
      if (can0) {
        const t = comp.trans0[s];
        if (t >= 0) sum += b[z + t];
      }
      if (can1) {
        const t = comp.trans1[s];
        if (t >= 0) sum += b[z + t];
      }
      b[a + s] = sum;
    }
  }
  const total = f[n * S + comp.accept];
  for (let pos = 0; pos < n; pos++) {
    const fixed = line[pos];
    const can0 = fixed !== FILLED;
    const can1 = fixed !== EMPTY;
    const a = pos * S;
    const z = (pos + 1) * S;
    let n0 = 0;
    let n1 = 0;
    if (can0) {
      for (let s = 0; s < S; s++) {
        const v = f[a + s];
        if (v !== 0) {
          const t = comp.trans0[s];
          if (t >= 0) n0 += v * b[z + t];
        }
      }
    }
    if (can1) {
      for (let s = 0; s < S; s++) {
        const v = f[a + s];
        if (v !== 0) {
          const t = comp.trans1[s];
          if (t >= 0) n1 += v * b[z + t];
        }
      }
    }
    scratch.empty[pos] = n0;
    scratch.fill[pos] = n1;
  }
  return { total, fill: scratch.fill, empty: scratch.empty };
}

export function makeExactContext(puzzle) {
  const rowAutos = puzzle.rows.map((c) => compileAutomaton(c));
  const colAutos = puzzle.cols.map((c) => compileAutomaton(c));
  let maxRowS = 1;
  let maxColS = 1;
  for (const a of rowAutos) maxRowS = Math.max(maxRowS, a.states);
  for (const a of colAutos) maxColS = Math.max(maxColS, a.states);
  return {
    puzzle,
    rowAutos,
    colAutos,
    rowScratch: puzzle.rows.map(() => supportScratch(puzzle.width, maxRowS)),
    colScratch: puzzle.cols.map(() => supportScratch(puzzle.height, maxColS)),
    rowLine: new Int8Array(puzzle.width),
    colLine: new Int8Array(puzzle.height),
    rowProb: new Float64Array(puzzle.width * puzzle.height),
    colProb: new Float64Array(puzzle.width * puzzle.height),
    rowTotal: new Float64Array(puzzle.height),
    colTotal: new Float64Array(puzzle.width),
    lineSolves: 0,
  };
}

// Exact arc consistency on every dirty row and column.  This is complete single-line reasoning:
// every value unsupported by all completions of its line is ruled out.
export function propagateExact(ctx, grid, rowDirty, colDirty) {
  const { puzzle, rowAutos, colAutos, rowLine, colLine, rowProb, colProb } = ctx;
  const { width: W, height: H } = puzzle;
  let unknown = 0;
  for (;;) {
    let changed = false;
    let anyDirty = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      anyDirty = true;
      rowDirty[y] = 0;
      for (let x = 0; x < W; x++) rowLine[x] = grid[y * W + x];
      const r = automatonSupportLine(rowLine, rowAutos[y], ctx.rowScratch[y]);
      ctx.lineSolves++;
      ctx.rowTotal[y] = r.total;
      if (r.total === 0) return { status: 'contradiction', unknown: -1 };
      for (let x = 0; x < W; x++) {
        const idx = y * W + x;
        const nf = r.fill[x];
        const ne = r.empty[x];
        rowProb[idx] = nf / (nf + ne);
        if (grid[idx] === UNKNOWN) {
          if (nf === 0 && ne === 0) return { status: 'contradiction', unknown: -1 };
          if (nf === 0) {
            grid[idx] = EMPTY;
            colDirty[x] = 1;
            changed = true;
          } else if (ne === 0) {
            grid[idx] = FILLED;
            colDirty[x] = 1;
            changed = true;
          }
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      anyDirty = true;
      colDirty[x] = 0;
      for (let y = 0; y < H; y++) colLine[y] = grid[y * W + x];
      const r = automatonSupportLine(colLine, colAutos[x], ctx.colScratch[x]);
      ctx.lineSolves++;
      ctx.colTotal[x] = r.total;
      if (r.total === 0) return { status: 'contradiction', unknown: -1 };
      for (let y = 0; y < H; y++) {
        const idx = y * W + x;
        const nf = r.fill[y];
        const ne = r.empty[y];
        colProb[idx] = nf / (nf + ne);
        if (grid[idx] === UNKNOWN) {
          if (nf === 0 && ne === 0) return { status: 'contradiction', unknown: -1 };
          if (nf === 0) {
            grid[idx] = EMPTY;
            rowDirty[y] = 1;
            changed = true;
          } else if (ne === 0) {
            grid[idx] = FILLED;
            rowDirty[y] = 1;
            changed = true;
          }
        }
      }
    }
    if (!anyDirty || !changed) break;
  }
  unknown = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknown++;
  return { status: unknown === 0 ? 'solved' : 'stuck', unknown };
}

function chooseBranchCell(ctx, grid, belief = null, beliefMode = 'uncertain') {
  const { width: W, height: H } = ctx.puzzle;
  let best = -1;
  let bestScore = -1;
  let bestP = 0.5;
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] !== UNKNOWN) continue;
    const rp = ctx.rowProb[i];
    const cp = ctx.colProb[i];
    const both = rp * cp + (1 - rp) * (1 - cp);
    const p = both > 0 ? (rp * cp) / both : (rp + cp) / 2;
    let uncertainty;
    if (belief) {
      const bl = belief[i];
      const q = 1 / (1 + Math.exp(-bl));
      uncertainty = 1 - Math.abs(q - 0.5) * 2;
      // BP beliefs are much stronger evidence than one-line marginals.  Use them both to
      // choose the cell and to order its values; line constraint counts only break ties.
      const x0 = i % W;
      const y0 = (i / W) | 0;
      const lineScale0 = Math.log(1 + ctx.rowTotal[y0]) + Math.log(1 + ctx.colTotal[x0]);
      const confidence = 1 - uncertainty;
      const beliefScore = beliefMode === 'confident' ? confidence : uncertainty;
      const score0 = beliefScore * 10000 - lineScale0;
      if (score0 > bestScore) {
        bestScore = score0;
        best = i;
        bestP = q;
      }
      continue;
    }
    uncertainty = 1 - Math.abs(p - 0.5) * 2;
    const x = i % W;
    const y = (i / W) | 0;
    // Prefer genuinely uncertain cells, but break ties toward the more constrained lines.
    const lineScale = Math.log(1 + ctx.rowTotal[y]) + Math.log(1 + ctx.colTotal[x]);
    const score = uncertainty * 1000 - lineScale;
    if (score > bestScore) {
      bestScore = score;
      best = i;
      bestP = p;
    }
  }
  return { cell: best, first: bestP >= 0.5 ? FILLED : EMPTY, probability: bestP };
}

// Depth-first exact search over the propagation fixed point.  This is intentionally work-count
// bounded rather than clock bounded, so a given puzzle always explores the same tree.
export function solveExact(puzzle, options = {}) {
  const ctx = makeExactContext(puzzle);
  const nodeLimit = options.nodeLimit ?? 100000;
  const rootGrid = options.start ? Int8Array.from(options.start) : new Int8Array(puzzle.width * puzzle.height);
  const guide = options.guide ?? null;
  const branchBelief = options.belief ?? null;
  let nodes = 0;
  let solvedGrid = null;

  function dfs(grid, branchCell) {
    if (solvedGrid || nodes >= nodeLimit) return false;
    nodes++;
    const rowDirty = new Uint8Array(puzzle.height);
    const colDirty = new Uint8Array(puzzle.width);
    if (branchCell < 0) {
      rowDirty.fill(1);
      colDirty.fill(1);
    } else {
      rowDirty[(branchCell / puzzle.width) | 0] = 1;
      colDirty[branchCell % puzzle.width] = 1;
    }
    const fixed = propagateExact(ctx, grid, rowDirty, colDirty);
    if (fixed.status === 'contradiction') return false;
    if (fixed.status === 'solved') {
      if (verifyGrid(puzzle, grid)) {
        solvedGrid = grid.slice();
        return true;
      }
      return false;
    }
    const choice = chooseBranchCell(ctx, grid, branchBelief, options.beliefMode ?? 'uncertain');
    if (choice.cell < 0) return false;
    const preferred = guide && guide[choice.cell] !== UNKNOWN ? guide[choice.cell] : choice.first;
    const other = preferred === FILLED ? EMPTY : FILLED;
    for (const value of [preferred, other]) {
      const child = grid.slice();
      child[choice.cell] = value;
      if (dfs(child, choice.cell)) {
        grid.set(child);
        return true;
      }
      if (solvedGrid || nodes >= nodeLimit) return false;
    }
    return false;
  }

  dfs(rootGrid, -1);
  return { solved: solvedGrid !== null, grid: solvedGrid ?? rootGrid, nodes, lineSolves: ctx.lineSolves };
}

// Backward completion counts for a line under fixed-cell restrictions.  Unlike the full
// support calculation this keeps only the backwards table, enough for uniform sampling.

export function automatonWeightedSupportLine(line, comp, scratch, fillW, emptyW) {
  const n = line.length;
  const S = comp.states;
  const size = (n + 1) * S;
  const f = scratch.f;
  const b = scratch.b;
  f.fill(0, 0, size);
  b.fill(0, 0, size);
  f[comp.start] = 1;
  for (let pos = 0; pos < n; pos++) {
    const fixed = line[pos];
    const can0 = fixed !== FILLED && emptyW[pos] > 0;
    const can1 = fixed !== EMPTY && fillW[pos] > 0;
    const a = pos * S;
    const z = (pos + 1) * S;
    for (let s = 0; s < S; s++) {
      const v = f[a + s];
      if (v === 0) continue;
      if (can0) {
        const t = comp.trans0[s];
        if (t >= 0) f[z + t] += v * emptyW[pos];
      }
      if (can1) {
        const t = comp.trans1[s];
        if (t >= 0) f[z + t] += v * fillW[pos];
      }
    }
  }
  b[n * S + comp.accept] = 1;
  for (let pos = n - 1; pos >= 0; pos--) {
    const fixed = line[pos];
    const can0 = fixed !== FILLED && emptyW[pos] > 0;
    const can1 = fixed !== EMPTY && fillW[pos] > 0;
    const a = pos * S;
    const z = (pos + 1) * S;
    const w0 = emptyW[pos];
    const w1 = fillW[pos];
    for (let s = 0; s < S; s++) {
      let sum = 0;
      if (can0) {
        const t = comp.trans0[s];
        if (t >= 0) sum += w0 * b[z + t];
      }
      if (can1) {
        const t = comp.trans1[s];
        if (t >= 0) sum += w1 * b[z + t];
      }
      b[a + s] = sum;
    }
  }
  const total = f[n * S + comp.accept];
  for (let pos = 0; pos < n; pos++) {
    const fixed = line[pos];
    const can0 = fixed !== FILLED && emptyW[pos] > 0;
    const can1 = fixed !== EMPTY && fillW[pos] > 0;
    const a = pos * S;
    const z = (pos + 1) * S;
    let n0 = 0;
    let n1 = 0;
    if (can0) {
      const w = emptyW[pos];
      for (let s = 0; s < S; s++) {
        const v = f[a + s];
        if (v !== 0) {
          const t = comp.trans0[s];
          if (t >= 0) n0 += v * w * b[z + t];
        }
      }
    }
    if (can1) {
      const w = fillW[pos];
      for (let s = 0; s < S; s++) {
        const v = f[a + s];
        if (v !== 0) {
          const t = comp.trans1[s];
          if (t >= 0) n1 += v * w * b[z + t];
        }
      }
    }
    scratch.empty[pos] = n0;
    scratch.fill[pos] = n1;
  }
  return { total, fill: scratch.fill, empty: scratch.empty };
}

function logistic(x) {
  if (x >= 0) {
    const e = Math.exp(-x);
    return 1 / (1 + e);
  }
  const e = Math.exp(x);
  return e / (1 + e);
}
function clampLogit(x) {
  return x > 30 ? 30 : x < -30 ? -30 : x;
}

// Loopy sum-product belief propagation.  Row and column clues are large factors, but each
// factor-to-variable message is computed exactly by forward-backward on that line's automaton.
export function beliefPropagate(puzzle, options = {}) {
  const iterations = options.iterations ?? 100;
  const damping = options.damping ?? 0.65;
  const { width: W, height: H } = puzzle;
  let filled = 0;
  for (const r of puzzle.rows) for (const v of r) filled += v;
  const density = filled / (W * H);
  const prior = Math.log(density / (1 - density));
  const rowMsg = new Float64Array(W * H);
  const colMsg = new Float64Array(W * H);
  if (options.noise) {
    const noiseRng = makeRng(options.seed ?? 1);
    const amp = options.noise;
    for (let i = 0; i < W * H; i++) {
      rowMsg[i] = (noiseRng() * 2 - 1) * amp;
      colMsg[i] = (noiseRng() * 2 - 1) * amp;
    }
  }
  const belief = new Float64Array(W * H);
  const rowAutos = puzzle.rows.map(compileAutomaton);
  const colAutos = puzzle.cols.map(compileAutomaton);
  let maxRowS = 1;
  let maxColS = 1;
  for (const a of rowAutos) maxRowS = Math.max(maxRowS, a.states);
  for (const a of colAutos) maxColS = Math.max(maxColS, a.states);
  const rowScratch = puzzle.rows.map(() => supportScratch(W, maxRowS));
  const colScratch = puzzle.cols.map(() => supportScratch(H, maxColS));
  const rowLine = new Int8Array(W);
  const colLine = new Int8Array(H);
  const fillW = new Float64Array(Math.max(W, H));
  const emptyW = new Float64Array(Math.max(W, H));
  let lastDelta = 0;

  for (let iter = 0; iter < iterations; iter++) {
    lastDelta = 0;
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        const idx = y * W + x;
        const l = clampLogit((prior + colMsg[idx]) / (options.temperature ?? 1));
        const p = logistic(l);
        fillW[x] = p;
        emptyW[x] = 1 - p;
      }
      const r = automatonWeightedSupportLine(rowLine, rowAutos[y], rowScratch[y], fillW, emptyW);
      for (let x = 0; x < W; x++) {
        const idx = y * W + x;
        const input = clampLogit((prior + colMsg[idx]) / (options.temperature ?? 1));
        const nf = Math.max(r.fill[x], 1e-300);
        const ne = Math.max(r.empty[x], 1e-300);
        const marg = Math.log(nf / ne);
        const out = clampLogit(marg - input);
        const nv = clampLogit((1 - damping) * rowMsg[idx] + damping * out);
        lastDelta = Math.max(lastDelta, Math.abs(nv - rowMsg[idx]));
        rowMsg[idx] = nv;
      }
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) {
        const idx = y * W + x;
        const l = clampLogit((prior + rowMsg[idx]) / (options.temperature ?? 1));
        const p = logistic(l);
        fillW[y] = p;
        emptyW[y] = 1 - p;
      }
      const r = automatonWeightedSupportLine(colLine, colAutos[x], colScratch[x], fillW, emptyW);
      for (let y = 0; y < H; y++) {
        const idx = y * W + x;
        const input = clampLogit((prior + rowMsg[idx]) / (options.temperature ?? 1));
        const nf = Math.max(r.fill[x === 0 ? y : y], 1e-300);
        const ne = Math.max(r.empty[x === 0 ? y : y], 1e-300);
        const marg = Math.log(nf / ne);
        const out = clampLogit(marg - input);
        const nv = clampLogit((1 - damping) * colMsg[idx] + damping * out);
        lastDelta = Math.max(lastDelta, Math.abs(nv - colMsg[idx]));
        colMsg[idx] = nv;
      }
    }
    if (lastDelta < (options.tolerance ?? 1e-4)) break;
  }
  let confident = 0;
  let meanAbs = 0;
  for (let i = 0; i < W * H; i++) {
    belief[i] = clampLogit(prior + rowMsg[i] + colMsg[i]);
    const a = Math.abs(belief[i]);
    meanAbs += a;
    if (a > 5) confident++;
  }
  return { belief, rowMsg, colMsg, prior, density, confident, meanAbs: meanAbs / (W * H), lastDelta };
}


function suffixPossibleTable(comp, maxLen) {
  const S = comp.states;
  const table = Array.from({ length: maxLen + 1 }, () => new Uint8Array(S));
  table[0][comp.accept] = 1;
  for (let len = 1; len <= maxLen; len++) {
    for (let s = 0; s < S; s++) {
      const t0 = comp.trans0[s];
      const t1 = comp.trans1[s];
      table[len][s] = (t0 >= 0 && table[len - 1][t0]) || (t1 >= 0 && table[len - 1][t1]) ? 1 : 0;
    }
  }
  return table;
}

export function automatonWeightedBackwardLine(line, comp, scratch, fillW, emptyW) {
  const n = line.length;
  const S = comp.states;
  const size = (n + 1) * S;
  const b = scratch.b;
  b.fill(0, 0, size);
  b[n * S + comp.accept] = 1;
  for (let pos = n - 1; pos >= 0; pos--) {
    const fixed = line[pos];
    const can0 = fixed !== FILLED && emptyW[pos] > 0;
    const can1 = fixed !== EMPTY && fillW[pos] > 0;
    const a = pos * S;
    const z = (pos + 1) * S;
    const w0 = emptyW[pos];
    const w1 = fillW[pos];
    for (let s = 0; s < S; s++) {
      let sum = 0;
      if (can0) {
        const t = comp.trans0[s];
        if (t >= 0) sum += w0 * b[z + t];
      }
      if (can1) {
        const t = comp.trans1[s];
        if (t >= 0) sum += w1 * b[z + t];
      }
      b[a + s] = sum;
    }
  }
  return b;
}

function sampleWeightedWithBackward(line, comp, b, fillW, emptyW, rng, out) {
  const n = line.length;
  const S = comp.states;
  if (b[comp.start] === 0) return null;
  let state = comp.start;
  for (let pos = 0; pos < n; pos++) {
    const fixed = line[pos];
    let c0 = 0;
    let c1 = 0;
    let t0 = -1;
    let t1 = -1;
    if (fixed !== FILLED) {
      t0 = comp.trans0[state];
      if (t0 >= 0) c0 = emptyW[pos] * b[(pos + 1) * S + t0];
    }
    if (fixed !== EMPTY) {
      t1 = comp.trans1[state];
      if (t1 >= 0) c1 = fillW[pos] * b[(pos + 1) * S + t1];
    }
    const total = c0 + c1;
    if (total === 0) return null;
    const useEmpty = c0 > 0 && (c1 === 0 || rng() * total < c0);
    if (useEmpty) {
      out[pos] = EMPTY;
      state = t0;
    } else {
      out[pos] = FILLED;
      state = t1;
    }
  }
  return state === comp.accept ? out : null;
}

export function solveConstructiveWeighted(puzzle, belief, options = {}) {
  const attempts = options.attempts ?? 1000;
  const rng = makeRng(options.seed ?? 1);
  const { width: W, height: H } = puzzle;
  const rowAutos = puzzle.rows.map(compileAutomaton);
  const colAutos = puzzle.cols.map(compileAutomaton);
  let maxRowS = 1;
  for (const a of rowAutos) maxRowS = Math.max(maxRowS, a.states);
  const rowScratch = supportScratch(W, maxRowS);
  const colPossible = colAutos.map((a) => suffixPossibleTable(a, H));
  const colStates = new Int16Array(W);
  const line = new Int8Array(W);
  const out = new Int8Array(W);
  const fillW = new Float64Array(W);
  const emptyW = new Float64Array(W);
  let bestRow = 0;

  for (let attempt = 0; attempt < attempts; attempt++) {
    const grid = new Int8Array(W * H);
    for (let x = 0; x < W; x++) colStates[x] = colAutos[x].start;
    let failedRow = H;
    for (let y = 0; y < H; y++) {
      const remAfter = H - y - 1;
      let dead = false;
      for (let x = 0; x < W; x++) {
        const a = colAutos[x];
        const s = colStates[x];
        const t0 = a.trans0[s];
        const t1 = a.trans1[s];
        const ok0 = t0 >= 0 && colPossible[x][remAfter][t0];
        const ok1 = t1 >= 0 && colPossible[x][remAfter][t1];
        if (ok0 && ok1) line[x] = UNKNOWN;
        else if (ok0) line[x] = EMPTY;
        else if (ok1) line[x] = FILLED;
        else {
          dead = true;
          break;
        }
        const idx = y * W + x;
        const p = logistic(clampLogit(belief[idx]));
        // Max-normalization keeps the DP numerically large without changing arrangement weights.
        const q = Math.max(p, 1 - p);
        fillW[x] = p / q;
        emptyW[x] = (1 - p) / q;
      }
      if (dead) {
        failedRow = y;
        break;
      }
      const b = automatonWeightedBackwardLine(line, rowAutos[y], rowScratch, fillW, emptyW);
      const bits = sampleWeightedWithBackward(line, rowAutos[y], b, fillW, emptyW, rng, out);
      if (!bits) {
        failedRow = y;
        break;
      }
      for (let x = 0; x < W; x++) {
        const bit = out[x];
        grid[y * W + x] = bit;
        colStates[x] = bit === FILLED ? colAutos[x].trans1[colStates[x]] : colAutos[x].trans0[colStates[x]];
      }
    }
    bestRow = Math.max(bestRow, failedRow === H ? H : failedRow);
    if (failedRow === H) {
      let ok = true;
      for (let x = 0; x < W; x++) if (colStates[x] !== colAutos[x].accept) ok = false;
      if (ok && verifyGrid(puzzle, grid)) return { solved: true, grid, attemptsUsed: attempt + 1, bestRow: H };
    }
  }
  return { solved: false, grid: null, attemptsUsed: attempts, bestRow };
}


// Weighted backward DP, rescaled at every position. Rescaling is safe here because
// sampling only compares branches at the same position, which share that layer's scale.
function weightedBackwardRow(line, comp, b, fillW, emptyW) {
  const n = line.length;
  const S = comp.states;
  const size = (n + 1) * S;
  b.fill(0, 0, size);
  b[n * S + comp.accept] = 1;
  for (let pos = n - 1; pos >= 0; pos--) {
    const fixed = line[pos];
    const can0 = fixed !== FILLED && emptyW[pos] > 0;
    const can1 = fixed !== EMPTY && fillW[pos] > 0;
    const a = pos * S;
    const z = (pos + 1) * S;
    const w0 = emptyW[pos];
    const w1 = fillW[pos];
    let scale = 0;
    for (let s = 0; s < S; s++) {
      let sum = 0;
      if (can0) {
        const t = comp.trans0[s];
        if (t >= 0) sum += w0 * b[z + t];
      }
      if (can1) {
        const t = comp.trans1[s];
        if (t >= 0) sum += w1 * b[z + t];
      }
      b[a + s] = sum;
      if (sum > scale) scale = sum;
    }
    if (scale > 0 && scale !== 1) {
      const inv = 1 / scale;
      for (let s = 0; s < S; s++) b[a + s] *= inv;
    }
  }
  return b;
}

function sampleWeightedRow(line, comp, b, fillW, emptyW, rng, out) {
  const n = line.length;
  const S = comp.states;
  if (b[comp.start] === 0) return null;
  let state = comp.start;
  for (let pos = 0; pos < n; pos++) {
    const fixed = line[pos];
    let c0 = 0;
    let c1 = 0;
    let t0 = -1;
    let t1 = -1;
    if (fixed !== FILLED) {
      t0 = comp.trans0[state];
      if (t0 >= 0) c0 = emptyW[pos] * b[(pos + 1) * S + t0];
    }
    if (fixed !== EMPTY) {
      t1 = comp.trans1[state];
      if (t1 >= 0) c1 = fillW[pos] * b[(pos + 1) * S + t1];
    }
    const total = c0 + c1;
    if (total === 0) return null;
    if (c0 > 0 && (c1 === 0 || rng() * total < c0)) {
      out[pos] = EMPTY;
      state = t0;
    } else {
      out[pos] = FILLED;
      state = t1;
    }
  }
  return state === comp.accept ? out : null;
}

export function solveRowDfs(puzzle, belief, options = {}) {
  const { width: W, height: H } = puzzle;
  const budget = options.budget ?? (W * H >= 2600 ? 2500 : 1000);
  const rowTries = options.rowTries ?? 24;
  const rng = makeRng(options.seed ?? 1);
  const scaleBelief = options.beliefScale ?? 1;
  const rowAutos = puzzle.rows.map(compileAutomaton);
  const colAutos = puzzle.cols.map(compileAutomaton);
  let maxRowS = 1;
  for (const a of rowAutos) maxRowS = Math.max(maxRowS, a.states);
  const backs = Array.from({ length: H }, () => new Float64Array((W + 1) * maxRowS));
  const colPossible = colAutos.map((a) => suffixPossibleTable(a, H));
  const states = Array.from({ length: H + 1 }, () => new Int16Array(W));
  for (let x = 0; x < W; x++) states[0][x] = colAutos[x].start;
  const lines = Array.from({ length: H }, () => new Int8Array(W));
  const out = new Int8Array(W);
  const fillW = Array.from({ length: H }, () => new Float64Array(W));
  const emptyW = Array.from({ length: H }, () => new Float64Array(W));
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      const p = logistic(clampLogit(belief[y * W + x] * scaleBelief));
      const q = Math.max(p, 1 - p);
      fillW[y][x] = p / q;
      emptyW[y][x] = (1 - p) / q;
    }
  }
  const grid = new Int8Array(W * H);
  let nodes = 0;
  let maxDepth = 0;
  let solved = false;

  function search(y) {
    if (nodes >= budget) return false;
    maxDepth = Math.max(maxDepth, y);
    if (y === H) {
      for (let x = 0; x < W; x++) if (states[y][x] !== colAutos[x].accept) return false;
      return true;
    }
    const st = states[y];
    const line = lines[y];
    const remAfter = H - y - 1;
    for (let x = 0; x < W; x++) {
      const a = colAutos[x];
      const s = st[x];
      const t0 = a.trans0[s];
      const t1 = a.trans1[s];
      const ok0 = t0 >= 0 && colPossible[x][remAfter][t0];
      const ok1 = t1 >= 0 && colPossible[x][remAfter][t1];
      if (ok0 && ok1) line[x] = UNKNOWN;
      else if (ok0) line[x] = EMPTY;
      else if (ok1) line[x] = FILLED;
      else return false;
    }
    const b = backs[y];
    weightedBackwardRow(line, rowAutos[y], b, fillW[y], emptyW[y]);
    if (b[rowAutos[y].start] === 0) return false;
    const seen = new Set();
    let samples = 0;
    while (samples < rowTries && nodes < budget) {
      samples++;
      const bits = sampleWeightedRow(line, rowAutos[y], b, fillW[y], emptyW[y], rng, out);
      if (!bits) break;
      let key = '';
      for (let x = 0; x < W; x++) key += out[x] === FILLED ? '1' : '0';
      if (seen.has(key)) continue;
      seen.add(key);
      nodes++;
      const nx = states[y + 1];
      for (let x = 0; x < W; x++) {
        grid[y * W + x] = out[x];
        nx[x] = out[x] === FILLED ? colAutos[x].trans1[st[x]] : colAutos[x].trans0[st[x]];
      }
      if (search(y + 1)) return true;
    }
    return false;
  }

  if (search(0) && verifyGrid(puzzle, grid)) solved = true;
  return { solved, grid: solved ? grid.slice() : null, nodes, maxDepth };
}

export function transformPuzzleOp(p, op) {
  if (op === 'T') return { width: p.height, height: p.width, rows: p.cols, cols: p.rows };
  if (op === 'H') return { width: p.width, height: p.height, rows: p.rows.map((c) => c.slice().reverse()), cols: p.cols.slice().reverse() };
  if (op === 'V') return { width: p.width, height: p.height, rows: p.rows.slice().reverse(), cols: p.cols.map((c) => c.slice().reverse()) };
  throw new Error('bad op ' + op);
}
export function transformGridOp(g, W, H, op) {
  if (op === 'T') {
    const out = new g.constructor(H * W);
    for (let y2 = 0; y2 < W; y2++) for (let x2 = 0; x2 < H; x2++) out[y2 * H + x2] = g[x2 * W + y2];
    return out;
  }
  if (op === 'H') {
    const out = new g.constructor(W * H);
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) out[y * W + x] = g[y * W + (W - 1 - x)];
    return out;
  }
  if (op === 'V') {
    const out = new g.constructor(W * H);
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) out[y * W + x] = g[(H - 1 - y) * W + x];
    return out;
  }
  throw new Error('bad op ' + op);
}
export function transformPuzzle(p, ops) {
  let q = p;
  for (const op of ops) q = transformPuzzleOp(q, op);
  return q;
}
export function transformData(g, W, H, ops) {
  let out = g, width = W, height = H;
  for (const op of ops) {
    const next = transformGridOp(out, width, height, op);
    out = next;
    if (op === 'T') [width, height] = [height, width];
  }
  return out;
}
export function invertData(g, W, H, ops) {
  let out = g, width = W, height = H;
  for (let z = ops.length - 1; z >= 0; z--) {
    const op = ops[z];
    out = transformGridOp(out, width, height, op);
    if (op === 'T') [width, height] = [height, width];
  }
  return out;
}
export const ORIENTATIONS = [
  [], ['V'], ['H'], ['H','V'],
  ['T'], ['T','V'], ['T','H'], ['T','H','V'],
];

export function solveSmart(puzzle, options = {}) {
  const bp = beliefPropagate(puzzle, {
    iterations: options.bpIterations ?? 50,
    damping: options.bpDamping ?? 0.65,
  });
  const guide = new Int8Array(puzzle.width * puzzle.height);
  for (let i = 0; i < guide.length; i++) guide[i] = bp.belief[i] > 0 ? FILLED : EMPTY;
  if (verifyGrid(puzzle, guide)) return { solved: true, grid: guide, method: 'bp' };

  const area = puzzle.width * puzzle.height;
  const cons = solveConstructiveWeighted(puzzle, bp.belief, {
    attempts: options.constructiveAttempts ?? (area < 1000 ? 150 : area < 2600 ? 500 : 1500),
    seed: options.constructiveSeed ?? 1,
  });
  if (cons.solved) return { solved: true, grid: cons.grid, method: 'bp+constructive', nodes: cons.attemptsUsed };

  let rowNodes = 0;
  const rowBudget = options.rowBudget ?? (area < 1000 ? 300 : area < 2600 ? 700 : 1500);
  for (let oi = 0; oi < ORIENTATIONS.length; oi++) {
    const ops = ORIENTATIONS[oi];
    const q = transformPuzzle(puzzle, ops);
    const b = transformData(bp.belief, puzzle.width, puzzle.height, ops);
    const rr = solveRowDfs(q, b, {
      budget: rowBudget,
      rowTries: options.rowTries ?? 24,
      seed: (options.rowSeed ?? 1) + oi * 100000,
      beliefScale: 1,
    });
    rowNodes += rr.nodes;
    if (rr.solved) {
      const grid = invertData(rr.grid, q.width, q.height, ops);
      if (verifyGrid(puzzle, grid)) {
        return { solved: true, grid, method: 'bp+rowdfs', nodes: rowNodes, orientation: ops.join('') || 'O' };
      }
    }
  }

  const defaultLimit = area < 1000 ? 2500 : 5000;
  const exact = solveExact(puzzle, {
    nodeLimit: options.nodeLimit ?? defaultLimit,
    guide,
    belief: bp.belief,
    beliefMode: 'confident',
  });
  if (exact.solved) return { solved: true, grid: exact.grid, method: 'bp+exact', nodes: exact.nodes };
  return { solved: false, grid: guide, method: 'bp-best', nodes: exact.nodes, rowNodes };
}
