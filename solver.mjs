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
// This is exact dynamic programming, not a heuristic approximation: cost zero iff the column is valid.
export function automatonCostGrid(grid, height, width, x, comp, scratch) {
  const S = comp.states;
  let cur = scratch.cur;
  let next = scratch.next;
  if (!cur || cur.length < S) {
    cur = scratch.cur = new Uint8Array(S);
    next = scratch.next = new Uint8Array(S);
  }
  cur.fill(255, 0, S);
  next.fill(255, 0, S);
  cur[comp.start] = 0;
  const inf = 200;
  for (let y = 0; y < height; y++) {
    next.fill(255, 0, S);
    const bit = grid[y * width + x];
    const add0 = bit === FILLED ? 1 : 0;
    const add1 = bit === EMPTY ? 1 : 0;
    for (let s = 0; s < S; s++) {
      const v = cur[s];
      if (v >= inf) continue;
      const t0 = comp.trans0[s];
      if (t0 >= 0) {
        const c = v + add0;
        if (c < next[t0]) next[t0] = c;
      }
      const t1 = comp.trans1[s];
      if (t1 >= 0) {
        const c = v + add1;
        if (c < next[t1]) next[t1] = c;
      }
    }
    const tmp = cur;
    cur = next;
    next = tmp;
    scratch.cur = cur;
    scratch.next = next;
  }
  return cur[comp.accept];
}

function distributeSpaces(rng, gaps, extra) {
  for (let i = 0; i < extra; i++) gaps[(rng() * gaps.length) | 0]++;
}

export function makeRowState(width, clue, rng) {
  const k = clue.length;
  const bits = new Int8Array(width).fill(EMPTY);
  if (k === 0) return { clue, k: 0, gaps: new Uint8Array(1), starts: new Int16Array(0), bits, movable: false };
  let filled = 0;
  for (const v of clue) filled += v;
  const extra = width - filled - (k - 1);
  const gaps = new Uint8Array(k + 1);
  distributeSpaces(rng, gaps, extra);
  const starts = new Int16Array(k);
  let pos = gaps[0];
  for (let j = 0; j < k; j++) {
    starts[j] = pos;
    for (let x = pos; x < pos + clue[j]; x++) bits[x] = FILLED;
    pos += clue[j];
    if (j + 1 < k) pos += 1 + gaps[j + 1];
  }
  return { clue, k, gaps, starts, bits, movable: extra > 0 };
}

function rowFromGaps(width, row) {
  row.bits.fill(EMPTY);
  let pos = row.gaps[0];
  for (let j = 0; j < row.k; j++) {
    row.starts[j] = pos;
    for (let x = pos; x < pos + row.clue[j]; x++) row.bits[x] = FILLED;
    pos += row.clue[j];
    if (j + 1 < row.k) pos += 1 + row.gaps[j + 1];
  }
}

export function initialArrangement(puzzle, seed) {
  const rng = makeRng(seed);
  const grid = new Int8Array(puzzle.width * puzzle.height);
  const rows = [];
  for (let y = 0; y < puzzle.height; y++) {
    const row = makeRowState(puzzle.width, puzzle.rows[y], rng);
    rows.push(row);
    for (let x = 0; x < puzzle.width; x++) grid[y * puzzle.width + x] = row.bits[x];
  }
  return { grid, rows, rng };
}

// One improving-or-annealing local search over the exact row-arrangement space.  A move shifts
// one block by one cell.  Since only its two end cells change, just two column DPs are redone.
export function solveAnnealing(puzzle, options = {}) {
  const iterations = options.iterations ?? 200000;
  const seed = options.seed ?? 1;
  const restartCount = options.restarts ?? 1;
  let best = null;

  for (let restart = 0; restart < restartCount; restart++) {
    const arrangement = initialArrangement(puzzle, (seed + restart * 0x9e3779b9) >>> 0);
    const { grid, rows, rng } = arrangement;
    const { width: W, height: H } = puzzle;
    const colAutos = puzzle.cols.map(compileAutomaton);
    const scratches = Array.from({ length: W }, () => ({}));
    const colCost = new Uint8Array(W);
    let total = 0;
    for (let x = 0; x < W; x++) {
      colCost[x] = automatonCostGrid(grid, H, W, x, colAutos[x], scratches[x]);
      total += colCost[x];
    }
    if (!best || total < best.cost) best = { cost: total, grid: grid.slice() };
    if (total === 0) return { solved: true, grid, cost: 0, iterationsUsed: 0, restart };

    const t0 = options.startTemp ?? 1.7;
    const t1 = options.endTemp ?? 0.035;
    const cooling = Math.log(t1 / t0);
    let iterationsUsed = 0;
    for (let iter = 0; iter < iterations; iter++) {
      iterationsUsed = iter + 1;
      let y = (rng() * H) | 0;
      let row = rows[y];
      if (!row.movable) continue;
      const j = (rng() * row.k) | 0;
      const leftOk = row.gaps[j] > 0;
      const rightOk = row.gaps[j + 1] > 0;
      if (!leftOk && !rightOk) continue;
      const goLeft = leftOk && (!rightOk || rng() < 0.5);
      const len = row.clue[j];
      const st = row.starts[j];
      let xA, xB, valA, valB;
      if (goLeft) {
        xA = st - 1;
        valA = FILLED;
        xB = st + len - 1;
        valB = EMPTY;
      } else {
        xA = st;
        valA = EMPTY;
        xB = st + len;
        valB = FILLED;
      }
      const baseA = y * W + xA;
      const baseB = y * W + xB;
      const oldA = grid[baseA];
      const oldB = grid[baseB];
      const oldCostA = colCost[xA];
      const oldCostB = colCost[xB];
      grid[baseA] = valA;
      grid[baseB] = valB;
      const newCostA = automatonCostGrid(grid, H, W, xA, colAutos[xA], scratches[xA]);
      const newCostB = xB === xA ? newCostA : automatonCostGrid(grid, H, W, xB, colAutos[xB], scratches[xB]);
      const delta = newCostA + newCostB - oldCostA - oldCostB;
      const temp = t0 * Math.exp(cooling * (iter / iterations));
      if (delta <= 0 || rng() < Math.exp(-delta / temp)) {
        if (goLeft) {
          row.gaps[j]--;
          row.gaps[j + 1]++;
          row.starts[j]--;
        } else {
          row.gaps[j + 1]--;
          row.gaps[j]++;
          row.starts[j]++;
        }
        row.bits[xA] = valA;
        row.bits[xB] = valB;
        colCost[xA] = newCostA;
        colCost[xB] = newCostB;
        total += delta;
        if (total < best.cost) best = { cost: total, grid: grid.slice() };
        if (total === 0) return { solved: true, grid, cost: 0, iterationsUsed, restart };
      } else {
        grid[baseA] = oldA;
        grid[baseB] = oldB;
      }
    }
  }
  return { solved: false, grid: best.grid, cost: best.cost, iterationsUsed: iterations * restartCount, restart: restartCount - 1 };
}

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
export function automatonBackwardLine(line, comp, scratch) {
  const n = line.length;
  const S = comp.states;
  const size = (n + 1) * S;
  const b = scratch.b;
  b.fill(0, 0, size);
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
  return b;
}

// Sample uniformly-ish (exactly uniform, up to floating point rounding) among row strings
// accepted by comp and consistent with the fixed cells in line.  Returns null when none exist.
export function sampleAutomatonLine(line, comp, scratch, rng, out) {
  const n = line.length;
  const S = comp.states;
  const b = automatonBackwardLine(line, comp, scratch);
  if (b[comp.start] === 0) return null;
  let state = comp.start;
  for (let pos = 0; pos < n; pos++) {
    const fixed = line[pos];
    const choices = [];
    let total = 0;
    if (fixed !== FILLED) {
      const t = comp.trans0[state];
      if (t >= 0) {
        const c = b[(pos + 1) * S + t];
        if (c > 0) {
          choices.push([EMPTY, t, c]);
          total += c;
        }
      }
    }
    if (fixed !== EMPTY) {
      const t = comp.trans1[state];
      if (t >= 0) {
        const c = b[(pos + 1) * S + t];
        if (c > 0) {
          choices.push([FILLED, t, c]);
          total += c;
        }
      }
    }
    if (total === 0) return null;
    let pick = rng() * total;
    let chosen = choices[choices.length - 1];
    for (const c of choices) {
      pick -= c[2];
      if (pick <= 0) {
        chosen = c;
        break;
      }
    }
    out[pos] = chosen[0];
    state = chosen[1];
  }
  return state === comp.accept ? out : null;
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

// Randomized constructive search, rows from top to bottom.  At every row the row clue is
// sampled exactly under the unary restrictions imposed by the current column automaton states.
// This is not merely a random grid: every prefix is guaranteed able to complete every column so far.
export function constructiveAttempt(puzzle, rng, scratchBundle) {
  const { width: W, height: H } = puzzle;
  if (!scratchBundle) {
    const rowAutos = puzzle.rows.map(compileAutomaton);
    const colAutos = puzzle.cols.map(compileAutomaton);
    let maxRowS = 1;
    for (const a of rowAutos) maxRowS = Math.max(maxRowS, a.states);
    scratchBundle = {
      rowAutos,
      colAutos,
      rowScratch: supportScratch(W, maxRowS),
      colPossible: colAutos.map((a) => suffixPossibleTable(a, H)),
      colStates: new Int16Array(W),
      line: new Int8Array(W),
      out: new Int8Array(W),
    };
  }
  const { rowAutos, colAutos, rowScratch, colPossible, colStates, line, out } = scratchBundle;
  const grid = new Int8Array(W * H);
  for (let x = 0; x < W; x++) colStates[x] = colAutos[x].start;
  for (let y = 0; y < H; y++) {
    let dead = false;
    const remainingAfter = H - y - 1;
    for (let x = 0; x < W; x++) {
      const a = colAutos[x];
      const s = colStates[x];
      const t0 = a.trans0[s];
      const t1 = a.trans1[s];
      const ok0 = t0 >= 0 && colPossible[x][remainingAfter][t0];
      const ok1 = t1 >= 0 && colPossible[x][remainingAfter][t1];
      if (ok0 && ok1) line[x] = UNKNOWN;
      else if (ok0) line[x] = EMPTY;
      else if (ok1) line[x] = FILLED;
      else {
        dead = true;
        break;
      }
    }
    if (dead) return { solved: false, grid, row: y, scratchBundle };
    const sampled = sampleAutomatonLine(line, rowAutos[y], rowScratch, rng, out);
    if (!sampled) return { solved: false, grid, row: y, scratchBundle };
    for (let x = 0; x < W; x++) {
      const bit = out[x];
      grid[y * W + x] = bit;
      colStates[x] = bit === FILLED ? colAutos[x].trans1[colStates[x]] : colAutos[x].trans0[colStates[x]];
    }
  }
  for (let x = 0; x < W; x++) if (colStates[x] !== colAutos[x].accept) return { solved: false, grid, row: H, scratchBundle };
  return { solved: verifyGrid(puzzle, grid), grid, row: H, scratchBundle };
}

export function solveConstructive(puzzle, options = {}) {
  const attempts = options.attempts ?? 1000;
  const seed = options.seed ?? 1;
  const rng = makeRng(seed);
  let bundle = null;
  let best = null;
  for (let i = 0; i < attempts; i++) {
    const r = constructiveAttempt(puzzle, rng, bundle);
    bundle = r.scratchBundle;
    if (!best || r.row > best.row) best = r;
    if (r.solved) return { solved: true, grid: r.grid, attemptsUsed: i + 1, bestRow: HOrZero(puzzle) };
  }
  return { solved: false, grid: best.grid, attemptsUsed: attempts, bestRow: best.row };
}
function HOrZero(puzzle) { return puzzle.height; }

function sampleWithBackward(line, comp, b, rng, out) {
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
      if (t0 >= 0) c0 = b[(pos + 1) * S + t0];
    }
    if (fixed !== EMPTY) {
      t1 = comp.trans1[state];
      if (t1 >= 0) c1 = b[(pos + 1) * S + t1];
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

function suffixCountTable(comp, maxLen) {
  const S = comp.states;
  const table = Array.from({ length: maxLen + 1 }, () => new Float64Array(S));
  table[0][comp.accept] = 1;
  for (let len = 1; len <= maxLen; len++) {
    for (let s = 0; s < S; s++) {
      let c = 0;
      const t0 = comp.trans0[s];
      if (t0 >= 0) c += table[len - 1][t0];
      const t1 = comp.trans1[s];
      if (t1 >= 0) c += table[len - 1][t1];
      table[len][s] = c;
    }
  }
  return table;
}

// Beam search over complete rows.  Each expansion is an exactly sampled row arrangement that
// keeps every column completable; states are ranked by how much freedom remains in the columns.
export function solveBeam(puzzle, options = {}) {
  const beamWidth = options.beamWidth ?? 80;
  const samplesPerState = options.samples ?? 8;
  const flexibility = options.flexibility ?? 1;
  const guide = options.guide ?? null;
  const guideWeight = options.guideWeight ?? 0;
  const rng = makeRng(options.seed ?? 1);
  const { width: W, height: H } = puzzle;
  const rowAutos = puzzle.rows.map(compileAutomaton);
  const colAutos = puzzle.cols.map(compileAutomaton);
  let maxRowS = 1;
  for (const a of rowAutos) maxRowS = Math.max(maxRowS, a.states);
  const rowScratch = supportScratch(W, maxRowS);
  const suffixCounts = colAutos.map((a) => suffixCountTable(a, H));
  const line = new Int8Array(W);
  const out = new Int8Array(W);
  let beam = [{
    rows: [],
    states: Int16Array.from(colAutos.map((a) => a.start)),
    score: 0,
  }];
  let expansions = 0;

  for (let y = 0; y < H; y++) {
    const remAfter = H - y - 1;
    const candidates = [];
    for (const state of beam) {
      let dead = false;
      for (let x = 0; x < W; x++) {
        const a = colAutos[x];
        const s = state.states[x];
        const t0 = a.trans0[s];
        const t1 = a.trans1[s];
        const ok0 = t0 >= 0 && suffixCounts[x][remAfter][t0] > 0;
        const ok1 = t1 >= 0 && suffixCounts[x][remAfter][t1] > 0;
        if (ok0 && ok1) line[x] = UNKNOWN;
        else if (ok0) line[x] = EMPTY;
        else if (ok1) line[x] = FILLED;
        else {
          dead = true;
          break;
        }
      }
      if (dead) continue;
      const b = automatonBackwardLine(line, rowAutos[y], rowScratch);
      if (b[rowAutos[y].start] === 0) continue;
      const seen = new Set();
      for (let sample = 0; sample < samplesPerState; sample++) {
        const bits = sampleWithBackward(line, rowAutos[y], b, rng, out);
        if (!bits) continue;
        const key = Array.from(bits).join('');
        if (seen.has(key)) continue;
        seen.add(key);
        expansions++;
        const ns = new Int16Array(W);
        let score = 0;
        let valid = true;
        for (let x = 0; x < W; x++) {
          const a = colAutos[x];
          const t = bits[x] === FILLED ? a.trans1[state.states[x]] : a.trans0[state.states[x]];
          if (t < 0 || suffixCounts[x][remAfter][t] === 0) {
            valid = false;
            break;
          }
          ns[x] = t;
          // Log-flexibility keeps the beam from collapsing into premature dead ends.  The tiny
          // random term is deterministic and breaks otherwise rigid ties.
          score += flexibility * Math.log(1 + suffixCounts[x][remAfter][t]) + rng();
        }
        if (!valid) continue;
        if (guide && guideWeight !== 0) {
          let same = 0;
          for (let x = 0; x < W; x++) if (bits[x] === guide[y * W + x]) same++;
          score += guideWeight * same;
        }
        const rows = state.rows.slice();
        rows.push(Int8Array.from(bits));
        candidates.push({ rows, states: ns, score });
      }
    }
    if (candidates.length === 0) return { solved: false, grid: null, row: y, expansions };
    candidates.sort((a, b) => b.score - a.score);
    beam = candidates.slice(0, beamWidth);
    if (y === H - 1) {
      for (const st of beam) {
        let ok = true;
        for (let x = 0; x < W; x++) if (st.states[x] !== colAutos[x].accept) { ok = false; break; }
        if (!ok) continue;
        const grid = new Int8Array(W * H);
        for (let yy = 0; yy < H; yy++) for (let xx = 0; xx < W; xx++) grid[yy * W + xx] = st.rows[yy][xx];
        if (verifyGrid(puzzle, grid)) return { solved: true, grid, row: H, expansions };
      }
    }
  }
  return { solved: false, grid: null, row: H, expansions };
}

// Decode one closest valid column arrangement.  The returned cost is the same exact minimum
// Hamming cost; closest is the bits of one arrangement attaining it.
export function automatonDecodeGrid(grid, height, width, x, comp) {
  const S = comp.states;
  const size = (height + 1) * S;
  const cost = new Uint8Array(size);
  const parentState = new Int16Array(size);
  const parentBit = new Int8Array(size);
  cost.fill(255, 0, size);
  cost[comp.start] = 0;
  const inf = 200;
  for (let y = 0; y < height; y++) {
    const bit = grid[y * width + x];
    const add0 = bit === FILLED ? 1 : 0;
    const add1 = bit === EMPTY ? 1 : 0;
    for (let s = 0; s < S; s++) {
      const v = cost[y * S + s];
      if (v >= inf) continue;
      const t0 = comp.trans0[s];
      if (t0 >= 0) {
        const c = v + add0;
        const at = (y + 1) * S + t0;
        if (c < cost[at]) {
          cost[at] = c;
          parentState[at] = s;
          parentBit[at] = EMPTY;
        }
      }
      const t1 = comp.trans1[s];
      if (t1 >= 0) {
        const c = v + add1;
        const at = (y + 1) * S + t1;
        if (c < cost[at]) {
          cost[at] = c;
          parentState[at] = s;
          parentBit[at] = FILLED;
        }
      }
    }
  }
  const best = cost[height * S + comp.accept];
  const closest = new Int8Array(height).fill(EMPTY);
  let s = comp.accept;
  for (let y = height - 1; y >= 0; y--) {
    const at = (y + 1) * S + s;
    closest[y] = parentBit[at];
    s = parentState[at];
  }
  return { cost: best, closest };
}

function moveCellsFor(row, j, goLeft) {
  const len = row.clue[j];
  const st = row.starts[j];
  if (goLeft) return [st - 1, st + len - 1];
  return [st, st + len];
}

function applyOneShift(grid, row, y, width, j, goLeft) {
  const len = row.clue[j];
  const st = row.starts[j];
  let xA;
  let xB;
  let valA;
  let valB;
  if (goLeft) {
    xA = st - 1;
    valA = FILLED;
    xB = st + len - 1;
    valB = EMPTY;
    row.gaps[j]--;
    row.gaps[j + 1]++;
    row.starts[j]--;
  } else {
    xA = st;
    valA = EMPTY;
    xB = st + len;
    valB = FILLED;
    row.gaps[j + 1]--;
    row.gaps[j]++;
    row.starts[j]++;
  }
  row.bits[xA] = valA;
  row.bits[xB] = valB;
  grid[y * width + xA] = valA;
  grid[y * width + xB] = valB;
  return [xA, xB];
}

function unapplyOneShift(grid, row, y, width, j, goLeft) {
  // Undo by applying the opposite shift.  The cells are already the shifted ones, so this is
  // exactly the inverse state transition.
  applyOneShift(grid, row, y, width, j, !goLeft);
}

// Enumerate single-cell shifts in row y that immediately change target column x toward desired.
function directMovesToCell(row, x, desired) {
  const out = [];
  for (let j = 0; j < row.k; j++) {
    const st = row.starts[j];
    const len = row.clue[j];
    if (desired === FILLED) {
      if (row.gaps[j] > 0 && st - 1 === x) out.push([j, true]);
      if (row.gaps[j + 1] > 0 && st + len === x) out.push([j, false]);
    } else {
      if (row.gaps[j] > 0 && st + len - 1 === x) out.push([j, true]);
      if (row.gaps[j + 1] > 0 && st === x) out.push([j, false]);
    }
  }
  return out;
}

// Focused min-conflicts style local search.  Column decodes tell us which cells are implicated
// in a column's nearest valid arrangement, and moves are chosen among block shifts that repair
// those cells instead of uniformly over the whole row space.
export function solveFocused(puzzle, options = {}) {
  const iterations = options.iterations ?? 100000;
  const seed = options.seed ?? 1;
  const rng = makeRng(seed);
  const arrangement = options.startGrid ? null : initialArrangement(puzzle, seed);
  const grid = arrangement ? arrangement.grid.slice() : Int8Array.from(options.startGrid);
  const rows = arrangement ? arrangement.rows : [];
  if (!arrangement) {
    // Reconstruct gap/start state from a grid whose rows are already valid.
    for (let y = 0; y < puzzle.height; y++) {
      const clue = puzzle.rows[y];
      const row = { clue, k: clue.length, gaps: new Uint8Array(clue.length + 1), starts: new Int16Array(clue.length), bits: grid.slice(y * puzzle.width, (y + 1) * puzzle.width), movable: true };
      let pos = 0;
      for (let j = 0; j < clue.length; j++) {
        while (grid[y * puzzle.width + pos] !== FILLED) pos++;
        row.starts[j] = pos;
        pos += clue[j];
      }
      // Fill gaps from the starts.
      row.gaps[0] = row.k ? row.starts[0] : puzzle.width;
      for (let j = 1; j < row.k; j++) row.gaps[j] = row.starts[j] - (row.starts[j - 1] + clue[j - 1] + 1);
      if (row.k) row.gaps[row.k] = puzzle.width - (row.starts[row.k - 1] + clue[row.k - 1]);
      row.movable = row.k > 0 && Array.from(row.gaps).some((v) => v > 0);
      rows.push(row);
    }
  }
  const { width: W, height: H } = puzzle;
  const colAutos = puzzle.cols.map(compileAutomaton);
  const scratches = Array.from({ length: W }, () => ({}));
  const colCost = new Uint8Array(W);
  const decoded = new Array(W);
  let total = 0;
  for (let x = 0; x < W; x++) {
    const d = automatonDecodeGrid(grid, H, W, x, colAutos[x]);
    decoded[x] = d;
    colCost[x] = d.cost;
    total += d.cost;
  }
  let best = { cost: total, grid: grid.slice() };

  const evalMove = (y, j, goLeft) => {
    const row = rows[y];
    const len = row.clue[j];
    const st = row.starts[j];
    let xA;
    let xB;
    let valA;
    let valB;
    if (goLeft) {
      xA = st - 1;
      valA = FILLED;
      xB = st + len - 1;
      valB = EMPTY;
    } else {
      xA = st;
      valA = EMPTY;
      xB = st + len;
      valB = FILLED;
    }
    const idxA = y * W + xA;
    const idxB = y * W + xB;
    const oldA = grid[idxA];
    const oldB = grid[idxB];
    const oldCostA = colCost[xA];
    const oldCostB = colCost[xB];
    grid[idxA] = valA;
    grid[idxB] = valB;
    const newCostA = automatonCostGrid(grid, H, W, xA, colAutos[xA], scratches[xA]);
    const newCostB = automatonCostGrid(grid, H, W, xB, colAutos[xB], scratches[xB]);
    grid[idxA] = oldA;
    grid[idxB] = oldB;
    return { delta: newCostA + newCostB - oldCostA - oldCostB, xA, xB, valA, valB, newCostA, newCostB };
  };

  const commitMove = (y, j, goLeft, ev) => {
    applyOneShift(grid, rows[y], y, W, j, goLeft);
    colCost[ev.xA] = ev.newCostA;
    colCost[ev.xB] = ev.newCostB;
    decoded[ev.xA] = null;
    decoded[ev.xB] = null;
    total += ev.delta;
    if (total < best.cost) best = { cost: total, grid: grid.slice() };
  };

  let accepted = 0;
  for (let iter = 0; iter < iterations; iter++) {
    if (total === 0) return { solved: true, grid, cost: 0, iterationsUsed: iter, accepted };
    // Pick a damaged column, biased toward high cost but with every damaged column reachable.
    let x = -1;
    let seen = 0;
    let weight = 0;
    for (let xx = 0; xx < W; xx++) if (colCost[xx] > 0) weight += colCost[xx];
    let pick = rng() * weight;
    for (let xx = 0; xx < W; xx++) if (colCost[xx] > 0) {
      pick -= colCost[xx];
      if (pick <= 0) { x = xx; break; }
    }
    if (x < 0) x = (rng() * W) | 0;
    if (!decoded[x]) decoded[x] = automatonDecodeGrid(grid, H, W, x, colAutos[x]);
    const close = decoded[x].closest;
    const errors = [];
    for (let y = 0; y < H; y++) if (grid[y * W + x] !== close[y]) errors.push(y);
    let bestMove = null;
    const samples = Math.min(errors.length, options.errorSamples ?? 8);
    for (let sample = 0; sample < samples; sample++) {
      const y = errors[(rng() * errors.length) | 0];
      const desired = close[y];
      const moves = directMovesToCell(rows[y], x, desired);
      for (const [j, goLeft] of moves) {
        const ev = evalMove(y, j, goLeft);
        if (!bestMove || ev.delta < bestMove.ev.delta) bestMove = { y, j, goLeft, ev };
      }
    }
    // If no endpoint can repair a sampled error immediately, use a random shift in a row where
    // this column is wrong; even when it does not flip the target yet, it walks a block there.
    if (!bestMove && errors.length) {
      for (let sample = 0; sample < Math.min(errors.length, 6); sample++) {
        const y = errors[(rng() * errors.length) | 0];
        const row = rows[y];
        if (!row.movable) continue;
        const j = (rng() * row.k) | 0;
        const leftOk = row.gaps[j] > 0;
        const rightOk = row.gaps[j + 1] > 0;
        if (!leftOk && !rightOk) continue;
        const goLeft = leftOk && (!rightOk || rng() < 0.5);
        const ev = evalMove(y, j, goLeft);
        if (!bestMove || ev.delta < bestMove.ev.delta) bestMove = { y, j, goLeft, ev };
      }
    }
    if (!bestMove) {
      // Completely unavoidable structural case: make any legal move anywhere.
      for (;;) {
        const y = (rng() * H) | 0;
        const row = rows[y];
        if (!row.movable) continue;
        const j = (rng() * row.k) | 0;
        const leftOk = row.gaps[j] > 0;
        const rightOk = row.gaps[j + 1] > 0;
        if (!leftOk && !rightOk) continue;
        const goLeft = leftOk && (!rightOk || rng() < 0.5);
        const ev = evalMove(y, j, goLeft);
        bestMove = { y, j, goLeft, ev };
        break;
      }
    }
    const temp = options.temperature ?? 0.25;
    if (bestMove.ev.delta <= 0 || rng() < Math.exp(-bestMove.ev.delta / temp)) {
      commitMove(bestMove.y, bestMove.j, bestMove.goLeft, bestMove.ev);
      accepted++;
    }
  }
  return { solved: false, grid: best.grid, cost: best.cost, iterationsUsed: iterations, accepted };
}

export function automatonDecodeLine(bits, comp) {
  const n = bits.length;
  const S = comp.states;
  const size = (n + 1) * S;
  const cost = new Uint8Array(size);
  const parentState = new Int16Array(size);
  const parentBit = new Int8Array(size);
  cost.fill(255, 0, size);
  cost[comp.start] = 0;
  const inf = 200;
  for (let pos = 0; pos < n; pos++) {
    const bit = bits[pos];
    const add0 = bit === FILLED ? 1 : 0;
    const add1 = bit === EMPTY ? 1 : 0;
    for (let s = 0; s < S; s++) {
      const v = cost[pos * S + s];
      if (v >= inf) continue;
      const t0 = comp.trans0[s];
      if (t0 >= 0) {
        const c = v + add0;
        const at = (pos + 1) * S + t0;
        if (c < cost[at]) {
          cost[at] = c;
          parentState[at] = s;
          parentBit[at] = EMPTY;
        }
      }
      const t1 = comp.trans1[s];
      if (t1 >= 0) {
        const c = v + add1;
        const at = (pos + 1) * S + t1;
        if (c < cost[at]) {
          cost[at] = c;
          parentState[at] = s;
          parentBit[at] = FILLED;
        }
      }
    }
  }
  const best = cost[n * S + comp.accept];
  const closest = new Int8Array(n).fill(EMPTY);
  let s = comp.accept;
  for (let pos = n - 1; pos >= 0; pos--) {
    const at = (pos + 1) * S + s;
    closest[pos] = parentBit[at];
    s = parentState[at];
  }
  return { cost: best, closest };
}

function columnCostBits(bits, comp) {
  // A compact exact cost for a line already materialized as a bit array.
  return automatonDecodeLine(bits, comp).cost;
}

// Alternating projections between the row-constraint set and the column-constraint set,
// with deterministic pseudo-random kicks when a cycle or fixed point stops progress.
export function solveProjection(puzzle, options = {}) {
  const sweeps = options.sweeps ?? 300;
  const seed = options.seed ?? 1;
  const rng = makeRng(seed);
  const { width: W, height: H } = puzzle;
  const rowAutos = puzzle.rows.map(compileAutomaton);
  const colAutos = puzzle.cols.map(compileAutomaton);
  const arrangement = initialArrangement(puzzle, seed);
  const grid = arrangement.grid.slice();
  const line = new Int8Array(Math.max(W, H));
  let best = { cost: Infinity, grid: grid.slice() };
  let lastCost = Infinity;
  let stagnant = 0;

  const columnTotal = () => {
    let total = 0;
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) line[y] = grid[y * W + x];
      total += columnCostBits(line.subarray(0, H), colAutos[x]);
    }
    return total;
  };

  for (let sweep = 0; sweep < sweeps; sweep++) {
    // Project rows exactly.
    let rowChanges = 0;
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) line[x] = grid[y * W + x];
      const d = automatonDecodeLine(line.subarray(0, W), rowAutos[y]);
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] !== d.closest[x]) rowChanges++;
        grid[y * W + x] = d.closest[x];
      }
    }
    const costAfterRows = columnTotal();
    if (costAfterRows < best.cost) best = { cost: costAfterRows, grid: grid.slice() };
    if (costAfterRows === 0) {
      if (verifyGrid(puzzle, grid)) return { solved: true, grid, sweepsUsed: sweep + 1, cost: 0 };
    }
    if (costAfterRows >= lastCost) stagnant++;
    else stagnant = 0;
    lastCost = costAfterRows;

    // Project columns exactly.
    let colChanges = 0;
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) line[y] = grid[y * W + x];
      const d = automatonDecodeLine(line.subarray(0, H), colAutos[x]);
      for (let y = 0; y < H; y++) {
        if (grid[y * W + x] !== d.closest[y]) colChanges++;
        grid[y * W + x] = d.closest[y];
      }
    }

    // A deterministic kick: reverse a few cells before the next row projection.  Kicks are
    // rare and small; the row projection immediately repairs their row clues again.
    if (stagnant >= (options.stagnantLimit ?? 8)) {
      const kicks = options.kicks ?? 2;
      for (let k = 0; k < kicks; k++) {
        const idx = (rng() * grid.length) | 0;
        grid[idx] = grid[idx] === FILLED ? EMPTY : FILLED;
      }
      stagnant = 0;
    }
    if (rowChanges === 0 && colChanges === 0) break;
  }
  return { solved: false, grid: best.grid, cost: best.cost, sweepsUsed: sweeps };
}

// Weighted exact line support.  fillW/emptyW are unary weights; fixed cells in line are hard
// restrictions.  The returned values are unnormalized arrangement weights by cell value.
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

// Constructive row-by-row random search where row arrangements are sampled in proportion to
// externally supplied cell beliefs (usually BP logits), rather than uniformly.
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

// The competition pipeline: probabilistic line-factor inference, then exact repair/search.
export function solveSmart(puzzle, options = {}) {
  const bp = beliefPropagate(puzzle, {
    iterations: options.bpIterations ?? 50,
    damping: options.bpDamping ?? 0.65,
  });
  const guide = new Int8Array(puzzle.width * puzzle.height);
  for (let i = 0; i < guide.length; i++) guide[i] = bp.belief[i] > 0 ? FILLED : EMPTY;
  if (verifyGrid(puzzle, guide)) return { solved: true, grid: guide, method: 'bp' };
  const area = puzzle.width * puzzle.height;
  const defaultLimit = area < 1000 ? 2500 : area < 2600 ? 7000 : 12000;
  const exact = solveExact(puzzle, {
    nodeLimit: options.nodeLimit ?? defaultLimit,
    guide,
    belief: bp.belief,
    beliefMode: 'confident',
  });
  if (exact.solved) return { solved: true, grid: exact.grid, method: 'bp+exact', nodes: exact.nodes };
  return { solved: false, grid: guide, method: 'bp-best', nodes: exact.nodes };
}
