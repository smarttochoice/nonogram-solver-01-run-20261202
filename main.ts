// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Own implementation, written from scratch: exact line DP (forward/backward
// feasibility) + incremental queue propagation + probing (every unknown cell
// tried both ways, root only) + depth-first search branching on the line with
// the fewest consistent placements (falling back to one cell when a line has
// too many). Deterministic: all budgets are counted in work (line solves),
// never in wall-clock time, so two runs write the same bytes. Node 22, no
// dependencies, single file.
//
// Input: /input/<id>/puzzle.txt (or MAKEFUN_INPUT_DIR). Output:
// /output/<id>/solution.txt (or MAKEFUN_OUTPUT_DIR), '#' filled, '.' empty.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNK = 0;
const FIL = 1;
const EMP = 2;

// Search work budget per puzzle, counted in line solves. Pass 1 is cheap
// (most random puzzles crack fast); pass 2 spends more on the rest. The
// GLOBAL_WORK cap bounds the whole set: the four large puzzles must not eat
// the 60 s wall between them, so unsolved puzzles stop early and the set
// always finishes with every instance answered.
const PASS1_WORK = 20000;
const PASS2_WORK = 150000;
const GLOBAL_WORK = 600000;
let globalWorkLeft = GLOBAL_WORK;
// A line with more than this many placements is not branched on as a whole.
const PLACEMENT_CAP = 24;

// Scratch tables for the line DP, sized for the largest line (70 cells,
// at most 35 blocks). Single-threaded, so module-level reuse is safe.
const MAXL = 72;
const MAXK = 72;
const fwd = new Uint8Array(MAXK * MAXL);
const bwd = new Uint8Array(MAXK * MAXL);
const prefF = new Int32Array(MAXL);
const prefE = new Int32Array(MAXL);
const forcedBuf = new Int8Array(MAXL);
const lineBuf = new Int8Array(MAXL);

/**
 * Line DP tables. line: Int8Array-like of UNK/FIL/EMP, clue: block lengths.
 * fwd[j*(L+1)+i] = first j blocks fit in [0,i); bwd[j*(L+1)+i] = blocks
 * j..k-1 fit in [i,L). Returns false when no placement fits (contradiction).
 * The DP writes fwd[j][i] for i >= 1 and bwd[j][i] for i < L; the edge cells
 * fwd[j][0] (j >= 1) and bwd[j][L] (j < k) are read but never written, so
 * they are zeroed explicitly here (the scratch is reused across calls).
 */
function lineTables(line, clue) {
  const L = line.length;
  const k = clue.length;
  const W = L + 1;
  for (let j = 1; j <= k; j++) fwd[j * W] = 0;
  for (let j = 0; j < k; j++) bwd[j * W + L] = 0;
  prefF[0] = 0;
  prefE[0] = 0;
  for (let i = 0; i < L; i++) {
    prefF[i + 1] = prefF[i] + (line[i] === FIL ? 1 : 0);
    prefE[i + 1] = prefE[i] + (line[i] === EMP ? 1 : 0);
  }
  const noF = (a, b) => prefF[b] - prefF[a] === 0;
  const noE = (a, b) => prefE[b] - prefE[a] === 0;
  for (let i = 0; i <= L; i++) fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let ok = line[i - 1] !== FIL && fwd[j * W + i - 1] === 1;
      if (!ok) {
        const s = i - len;
        if (s >= 0 && noE(s, i)) {
          ok =
            j === 1
              ? fwd[s] === 1
              : s >= 1 && line[s - 1] !== FIL && fwd[(j - 1) * W + s - 1] === 1;
        }
      }
      fwd[j * W + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W + L] !== 1) return false;
  for (let i = 0; i <= L; i++) bwd[k * W + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FIL && bwd[j * W + i + 1] === 1;
      if (!ok) {
        const e = i + len;
        if (e <= L && noE(i, e)) {
          ok =
            j === k - 1
              ? bwd[k * W + e] === 1
              : e < L && line[e] !== FIL && bwd[(j + 1) * W + e + 1] === 1;
        }
      }
      bwd[j * W + i] = ok ? 1 : 0;
    }
  }
  return true;
}

/**
 * Exact line solve: cells forced by every consistent placement.
 * Returns null on contradiction, else forcedBuf (0 = not forced; valid until
 * the next solveLine call).
 */
function solveLine(line, clue) {
  const L = line.length;
  const k = clue.length;
  const W = L + 1;
  if (!lineTables(line, clue)) return null;
  for (let c = 0; c < L; c++) forcedBuf[c] = 0;
  for (let c = 0; c < L; c++) {
    if (line[c] !== UNK) continue;
    let canE = false;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] === 1 && bwd[j * W + c + 1] === 1) {
        canE = true;
        break;
      }
    }
    let canF = false;
    for (let j = 0; j < k && !canF; j++) {
      const len = clue[j];
      const sMin = Math.max(0, c - len + 1);
      const sMax = Math.min(c, L - len);
      for (let s = sMin; s <= sMax; s++) {
        const e = s + len;
        if (prefE[e] - prefE[s] !== 0) continue;
        const before =
          j === 0
            ? fwd[s] === 1
            : s >= 1 && line[s - 1] !== FIL && fwd[j * W + s - 1] === 1;
        if (!before) continue;
        const after =
          j === k - 1
            ? bwd[k * W + e] === 1
            : e < L && line[e] !== FIL && bwd[(j + 1) * W + e + 1] === 1;
        if (after) {
          canF = true;
          break;
        }
      }
    }
    if (!canE && !canF) return null;
    if (!canE) forcedBuf[c] = FIL;
    else if (!canF) forcedBuf[c] = EMP;
  }
  return forcedBuf;
}

/**
 * Enumerate a line's consistent placements (block-start arrays), up to cap+1
 * entries (cap+1 means "more than cap"). Uses the DP tables.
 */
function enumPlacements(line, clue, cap) {
  const L = line.length;
  const k = clue.length;
  const W = L + 1;
  if (!lineTables(line, clue)) return [];
  const out = [];
  const starts = new Int32Array(k);
  const rec = (j, minS) => {
    if (out.length > cap) return;
    if (j === k) {
      out.push(Array.from(starts));
      return;
    }
    const len = clue[j];
    for (let s = minS; s + len <= L; s++) {
      if (prefE[s + len] - prefE[s] !== 0) continue;
      const before =
        j === 0
          ? fwd[s] === 1
          : s >= 1 && line[s - 1] !== FIL && fwd[j * W + s - 1] === 1;
      if (!before) continue;
      const e = s + len;
      const after =
        j === k - 1
          ? bwd[k * W + e] === 1
          : e < L && line[e] !== FIL && bwd[(j + 1) * W + e + 1] === 1;
      if (!after) continue;
      starts[j] = s;
      rec(j + 1, e + 1);
      if (out.length > cap) return;
    }
  };
  rec(0, 0);
  return out;
}

/** Parse puzzle.txt into {W, H, rows, cols}. */
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    W,
    H,
    rows: lines.slice(1, 1 + H).map(clue),
    cols: lines.slice(1 + H, 1 + H + W).map(clue),
  };
}

/** Whether a full grid satisfies every clue. */
function verify(p, grid) {
  const { W, H, rows, cols } = p;
  const lineClue = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c === FIL) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = new Int8Array(H);
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!same(lineClue(col), cols[x])) return false;
  }
  return true;
}

/** Whether a fully-known line's cells match its clue. */
function lineMatches(line, clue) {
  let j = 0;
  let run = 0;
  for (let i = 0; i <= line.length; i++) {
    const f = i < line.length && line[i] === FIL;
    if (f) run++;
    else if (run > 0) {
      if (j >= clue.length || clue[j] !== run) return false;
      j++;
      run = 0;
    }
  }
  return j === clue.length;
}

/**
 * Incremental propagation to a fixpoint. dirtyRows/dirtyCols mark the lines
 * to (re-)solve; lines are re-queued when a crossing cell is set. Counts one
 * unit of work per line solved that still has unknown cells. Fully-known
 * lines are checked against their clue instead. Mutates grid.
 * Returns {status: 'solved'|'stuck'|'contra', work}. `budget` caps work.
 */
function propagate(p, grid, dirtyRows, dirtyCols, budget) {
  const { W, H, rows, cols } = p;
  const inQ = new Uint8Array(H + W);
  const q = [];
  for (let y = 0; y < H; y++) {
    if (dirtyRows[y]) {
      inQ[y] = 1;
      q.push(y);
    }
  }
  for (let x = 0; x < W; x++) {
    if (dirtyCols[x]) {
      inQ[H + x] = 1;
      q.push(H + x);
    }
  }
  const line = new Int8Array(Math.max(W, H));
  let work = 0;
  let qi = 0;
  while (qi < q.length) {
    const id = q[qi++];
    inQ[id] = 0;
    if (id < H) {
      let unk = 0;
      for (let x = 0; x < W; x++) {
        line[x] = grid[id * W + x];
        if (line[x] === UNK) unk++;
      }
      if (unk === 0) {
        if (!lineMatches(line.subarray(0, W), rows[id])) return { status: 'contra', work };
        continue;
      }
      if (++work > budget) return { status: 'stuck', work };
      const forced = solveLine(line.subarray(0, W), rows[id]);
      if (forced === null) return { status: 'contra', work };
      for (let x = 0; x < W; x++) {
        if (forced[x] !== UNK && grid[id * W + x] === UNK) {
          grid[id * W + x] = forced[x];
          const cid = H + x;
          if (!inQ[cid]) {
            inQ[cid] = 1;
            q.push(cid);
          }
        }
      }
    } else {
      const x = id - H;
      let unk = 0;
      for (let y = 0; y < H; y++) {
        line[y] = grid[y * W + x];
        if (line[y] === UNK) unk++;
      }
      if (unk === 0) {
        if (!lineMatches(line.subarray(0, H), cols[x])) return { status: 'contra', work };
        continue;
      }
      if (++work > budget) return { status: 'stuck', work };
      const forced = solveLine(line.subarray(0, H), cols[x]);
      if (forced === null) return { status: 'contra', work };
      for (let y = 0; y < H; y++) {
        if (forced[y] !== UNK && grid[y * W + x] === UNK) {
          grid[y * W + x] = forced[y];
          if (!inQ[y]) {
            inQ[y] = 1;
            q.push(y);
          }
        }
      }
    }
  }
  for (let i = 0; i < W * H; i++) if (grid[i] === UNK) return { status: 'stuck', work };
  return { status: verify(p, grid) ? 'solved' : 'contra', work };
}

/** One trial: set cell to value on a copy, propagate from its row+column. */
function trial(p, grid, cell, value, budget) {
  const { W, H } = p;
  const g = grid.slice();
  g[cell] = value;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const r = propagate(p, g, dr, dc, budget);
  return { grid: g, status: r.status, work: r.work };
}

/**
 * Probing: propagate, then try every unknown cell both ways; a value that
 * contradicts is ruled out, cells both trials agree on are set; repeat until
 * a full pass moves nothing. Mutates grid.
 * Returns {status, work}. `budget` caps total work.
 */
function probe(p, grid, budget) {
  const { W, H } = p;
  let work = 0;
  const allR = new Uint8Array(H).fill(1);
  const allC = new Uint8Array(W).fill(1);
  let r = propagate(p, grid, allR, allC, budget);
  work += r.work;
  if (r.status !== 'stuck' || work > budget) return { status: r.status, work };
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNK) continue;
      const a = trial(p, grid, cell, FIL, budget - work);
      work += a.work;
      if (a.status === 'solved') {
        grid.set(a.grid);
        return { status: 'solved', work };
      }
      const b = trial(p, grid, cell, EMP, budget - work);
      work += b.work;
      if (work > budget) return { status: 'stuck', work };
      if (b.status === 'solved' && a.status === 'contra') {
        grid.set(b.grid);
        return { status: 'solved', work };
      }
      if (a.status === 'contra' && b.status === 'contra') {
        return { status: 'contra', work };
      }
      let changed = false;
      if (a.status === 'contra') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contra') {
        grid.set(a.grid);
        changed = true;
      } else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNK && a.grid[i] !== UNK && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) {
          r = propagate(p, grid, new Uint8Array(H).fill(1), new Uint8Array(W).fill(1), budget - work);
          work += r.work;
          if (r.status !== 'stuck') return { status: r.status, work };
        }
      }
      if (changed) moved = true;
    }
  }
  return { status: 'stuck', work };
}

/** Read one line's current cells into lineBuf; returns its length. */
function readLine(p, grid, lineId) {
  const { W, H } = p;
  if (lineId < H) {
    for (let x = 0; x < W; x++) lineBuf[x] = grid[lineId * W + x];
    return W;
  }
  const x = lineId - H;
  for (let y = 0; y < H; y++) lineBuf[y] = grid[y * W + x];
  return H;
}

/** Apply a placement (block starts) to one line of the grid. */
function applyPlacement(p, grid, lineId, clue, starts) {
  const { W, H } = p;
  if (lineId < H) {
    const y = lineId;
    for (let x = 0; x < W; x++) grid[y * W + x] = EMP;
    for (let j = 0; j < clue.length; j++) {
      for (let x = starts[j]; x < starts[j] + clue[j]; x++) grid[y * W + x] = FIL;
    }
  } else {
    const x = lineId - H;
    for (let y = 0; y < H; y++) grid[y * W + x] = EMP;
    for (let j = 0; j < clue.length; j++) {
      for (let y = starts[j]; y < starts[j] + clue[j]; y++) grid[y * W + x] = FIL;
    }
  }
}

/**
 * Depth-first search. state.work counts line solves spent in this puzzle.
 * At the root (depth 0) probing runs once; deeper nodes propagate only.
 * Returns 'solved' | 'contra' | 'abort' (work budget exhausted). On
 * 'solved', grid holds a full solution. `dirtyRows`/`dirtyCols` seed the
 * first propagation (the lines the parent branch touched).
 */
function dfs(p, grid, budget, state, depth, dirtyRows, dirtyCols) {
  if (state.work > budget) return 'abort';
  let r;
  if (depth === 0) {
    r = probe(p, grid, budget - state.work);
  } else {
    r = propagate(p, grid, dirtyRows, dirtyCols, budget - state.work);
  }
  state.work += r.work;
  if (state.work > budget) return 'abort';
  if (r.status === 'contra') return 'contra';
  if (r.status === 'solved') return 'solved';
  const { W, H, rows, cols } = p;
  // Line with the fewest unknown cells; branch on its placements when there
  // are few, else on one of its cells.
  let bestId = -1;
  let bestUnk = Infinity;
  for (let id = 0; id < H + W; id++) {
    const L = readLine(p, grid, id);
    let unk = 0;
    for (let i = 0; i < L; i++) if (lineBuf[i] === UNK) unk++;
    if (unk > 0 && unk < bestUnk) {
      bestUnk = unk;
      bestId = id;
    }
  }
  if (bestId === -1) return 'contra';
  const clue = bestId < H ? rows[bestId] : cols[bestId - H];
  const L = readLine(p, grid, bestId);
  const pls = enumPlacements(lineBuf.subarray(0, L), clue, PLACEMENT_CAP);
  if (pls.length === 0) return 'contra';
  if (pls.length <= PLACEMENT_CAP) {
    for (const starts of pls) {
      const g2 = grid.slice();
      applyPlacement(p, g2, bestId, clue, starts);
      // The placement rewrites a whole line, so every crossing line is dirty.
      const dr = new Uint8Array(H);
      const dc = new Uint8Array(W);
      if (bestId < H) {
        dr[bestId] = 1;
        dc.fill(1);
      } else {
        dc[bestId - H] = 1;
        dr.fill(1);
      }
      const s = dfs(p, g2, budget, state, depth + 1, dr, dc);
      if (s === 'solved') {
        grid.set(g2);
        return 'solved';
      }
      if (s === 'abort') return 'abort';
    }
    return 'contra';
  }
  // Too many placements: branch on the first unknown cell of that line.
  let cell = -1;
  if (bestId < H) {
    for (let x = 0; x < W; x++) {
      if (grid[bestId * W + x] === UNK) {
        cell = bestId * W + x;
        break;
      }
    }
  } else {
    const x = bestId - H;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNK) {
        cell = y * W + x;
        break;
      }
    }
  }
  if (cell === -1) return 'contra';
  for (const v of [FIL, EMP]) {
    const g2 = grid.slice();
    g2[cell] = v;
    const dr = new Uint8Array(H);
    const dc = new Uint8Array(W);
    dr[(cell / W) | 0] = 1;
    dc[cell % W] = 1;
    const s = dfs(p, g2, budget, state, depth + 1, dr, dc);
    if (s === 'solved') {
      grid.set(g2);
      return 'solved';
    }
    if (s === 'abort') return 'abort';
  }
  return 'contra';
}

/** Solve one puzzle. Returns {solved, grid, work}. */
function solvePuzzle(p) {
  const grid = new Int8Array(p.W * p.H);
  const state = { work: 0 };
  const pass1 = Math.min(PASS1_WORK, globalWorkLeft);
  let r = dfs(p, grid, pass1, state, 0, null, null);
  globalWorkLeft -= state.work;
  if (r !== 'solved' && globalWorkLeft > 0) {
    const grid2 = new Int8Array(p.W * p.H);
    const state2 = { work: 0 };
    const pass2 = Math.min(PASS2_WORK, globalWorkLeft);
    r = dfs(p, grid2, pass2, state2, 0, null, null);
    globalWorkLeft -= state2.work;
    if (r === 'solved') return { solved: true, grid: grid2, work: state.work + state2.work };
    return { solved: false, grid: grid2, work: state.work + state2.work };
  }
  if (r === 'solved') return { solved: true, grid, work: state.work };
  return { solved: false, grid, work: state.work };
}

function gridText(p, grid) {
  const out = [];
  for (let y = 0; y < p.H; y++) {
    let row = '';
    for (let x = 0; x < p.W; x++) row += grid[y * p.W + x] === FIL ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const { solved, grid } = solvePuzzle(p);
  void solved;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(p, grid));
}
