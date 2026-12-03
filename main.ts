// Nonogram solver — deterministic line solving + probing + backtracking search.
//
// Strategy (all my own code, written for this competition):
//  1. Line solving by dynamic programming: for each row/column, a forward and a
//     backward DP over its clue decide which cells are forced filled / forced
//     empty in every placement consistent with the cells known so far.
//  2. Constraint propagation: forced cells are applied until no line changes.
//  3. Probing: every still-unknown cell is tried both ways (on a copy); a value
//     that contradicts is ruled out for real. Repeated to a fixpoint.
//  4. Backtracking: branch on the first unknown cell of the most-constrained
//     line, filled first, with propagation at every node.
//  5. The search budget is counted in line-solve operations, never in wall
//     time, so two runs on the same set write byte-identical output.
// SPDX-License-Identifier: MIT

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const EMPTY = 1;
const FILLED = 2;

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Work budget, counted in line-solve calls (deterministic, not wall time).
// The whole set shares this pool; an instance that exhausts its share is
// answered with its best-known grid so the run still finishes in format.
let workUsed = 0;
const WORK_LIMIT = 700000;
// One instance may not eat the whole set's budget: each gets a share of the
// work pool (reset per instance), so a hard puzzle still leaves time for the
// rest. A share of ~400k line solves is ~10 s of the slowest observed rate.
let instanceWorkLimit = WORK_LIMIT;
// A large puzzle (60-70 a side) is not cracked by this search: its lines
// hold tens of thousands of placements and probing settles ~3 cells, so a
// deep DFS makes no progress. Give it a small share and fail fast instead
// of burning the set's wall on it; smaller puzzles get the full share.
const INSTANCE_WORK_SHARE = 400000;
const LARGE_WORK_SHARE = 50000;
const LARGE_CELLS = 3000;
let instanceNodeLimit = 400000;
const INSTANCE_NODE_SHARE = 60000;
// Search nodes are budgeted too: choosing a branch line costs counting work
// that lineSolve never sees, so an unbounded DFS could otherwise spin while
// the line-solve budget barely moves.
let nodesUsed = 0;
const NODE_LIMIT = 400000;

function budgetLeft(): boolean {
  return (
    workUsed < WORK_LIMIT &&
    workUsed < instanceWorkLimit &&
    nodesUsed < NODE_LIMIT &&
    nodesUsed < instanceNodeLimit
  );
}

// ---- line solver -----------------------------------------------------------
// Scratch buffers, sized for the largest line the competition draws (70) and
// the largest clue count a 70-cell line can hold (35 blocks of 1).
const MAXN = 70;
const MAXK = 35;
const pref = new Uint8Array((MAXN + 1) * (MAXK + 1));
const suff = new Uint8Array((MAXN + 1) * (MAXK + 1));
const emptyPref = new Int32Array(MAXN + 1);

// Solve one line in place.
//   line: Int8Array-like view of length n with UNKNOWN/EMPTY/FILLED cells.
//   clue: block lengths.
//   forced: Int8Array(n) written with UNKNOWN/EMPTY/FILLED for cells this line
//     forces (only cells that were UNKNOWN in `line` are ever forced).
// Returns false when no placement of the clue fits the known cells.
function lineSolve(line: Int8Array, n: number, clue: number[], forced: Int8Array): boolean {
  const k = clue.length;
  const stride = MAXK + 1;
  workUsed += 1;

  // Prefix counts of EMPTY cells, so a block's cells can be checked in O(1).
  emptyPref[0] = 0;
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
  const blockOk = (s: number, len: number): boolean => emptyPref[s + len] - emptyPref[s] === 0;

  // pref[i][j]: the first j blocks fit inside the first i cells (cells 0..i-1).
  for (let j = 0; j <= k; j++) pref[j] = j === 0 ? 1 : 0;
  for (let i = 1; i <= n; i++) {
    const base = i * stride;
    const prev = (i - 1) * stride;
    pref[base] = pref[prev] && line[i - 1] !== FILLED ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      let v = 0;
      if (line[i - 1] !== FILLED && pref[prev + j]) v = 1;
      const len = clue[j - 1]!;
      const s = i - len;
      if (s >= 0 && blockOk(s, len) && (s === 0 || line[s - 1] !== FILLED)) {
        const before = (s > 0 ? s - 1 : 0) * stride + (j - 1);
        if (pref[before]) v = 1;
      }
      pref[base + j] = v;
    }
  }
  if (!pref[n * stride + k]) return false;

  // suff[i][j]: the last j blocks fit inside cells i..n-1.
  for (let j = 0; j <= k; j++) suff[n * stride + j] = j === 0 ? 1 : 0;
  for (let i = n - 1; i >= 0; i--) {
    const base = i * stride;
    const next = (i + 1) * stride;
    suff[base] = suff[next] && line[i] !== FILLED ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      let v = 0;
      if (line[i] !== FILLED && suff[next + j]) v = 1;
      // The block placed at the left edge here is block k-j: suff[i][j] covers
      // the LAST j blocks, so its first block is clue[k - j], not clue[j - 1].
      const len = clue[k - j]!;
      const e = i + len;
      if (e <= n && blockOk(i, len) && (e === n || line[e] !== FILLED)) {
        const after = (e < n ? e + 1 : n) * stride + (j - 1);
        if (suff[after]) v = 1;
      }
      suff[base + j] = v;
    }
  }

  // A cell is forced filled when no valid placement leaves it empty, and
  // forced empty when no valid placement fills it.
  for (let p = 0; p < n; p++) {
    forced[p] = UNKNOWN;
    if (line[p] !== UNKNOWN) continue;
    let canBeEmpty = false;
    for (let j = 0; j <= k; j++) {
      if (pref[p * stride + j] && suff[(p + 1) * stride + (k - j)]) {
        canBeEmpty = true;
        break;
      }
    }
    if (!canBeEmpty) {
      forced[p] = FILLED;
      continue;
    }
    let canBeFilled = false;
    for (let b = 0; b < k && !canBeFilled; b++) {
      const len = clue[b]!;
      const sMin = p - len + 1 < 0 ? 0 : p - len + 1;
      const sMax = p < n - len ? p : n - len;
      for (let s = sMin; s <= sMax; s++) {
        const e = s + len;
        if (!blockOk(s, len)) continue;
        if (s > 0 && line[s - 1] === FILLED) continue;
        if (e < n && line[e] === FILLED) continue;
        if (!pref[(s > 0 ? s - 1 : 0) * stride + b]) continue;
        if (!suff[(e < n ? e + 1 : n) * stride + (k - b - 1)]) continue;
        canBeFilled = true;
        break;
      }
    }
    if (!canBeFilled) forced[p] = EMPTY;
  }
  return true;
}

// ---- puzzle ---------------------------------------------------------------

type Puzzle = {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
};

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0]!.split(' ').map(Number);
  const clue = (l: string): number[] => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width: width!,
    height: height!,
    rows: lines.slice(1, 1 + height!).map(clue),
    cols: lines.slice(1 + height!, 1 + height! + width!).map(clue),
  };
}

// ---- propagation ----------------------------------------------------------

const lineBuf = new Int8Array(MAXN);
const forcedBuf = new Int8Array(MAXN);

type PropResult = 'solved' | 'stalled' | 'contradiction' | 'budget';

// Propagate forced cells to a fixpoint. `grid` is mutated.
// `seed` lists the lines that may have changed: line indexes 0..H-1 are rows,
// H..H+W-1 are columns. When omitted, every line is seeded (the first pass
// over a fresh grid). Seeding only the lines touched by a changed cell makes
// a trial propagation cheap: only lines that can actually change are solved.
function propagate(grid: Int8Array, p: Puzzle, seed?: number[]): PropResult {
  const { width: W, height: H } = p;
  // Dirty flags: rows 0..H-1, cols H..H+W-1.
  const dirty = new Uint8Array(H + W);
  const queue: number[] = [];
  const seeds = seed ?? Array.from({ length: H + W }, (_, i) => i);
  for (const li of seeds) {
    dirty[li] = 1;
    queue.push(li);
  }
  let unknown = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknown++;

  while (queue.length > 0) {
    if (!budgetLeft()) return 'budget';
    const li = queue.pop()!;
    if (!dirty[li]) continue;
    dirty[li] = 0;
    const isRow = li < H;
    const idx = isRow ? li : li - H;
    const n = isRow ? W : H;
    const clue = isRow ? p.rows[idx]! : p.cols[idx]!;
    for (let i = 0; i < n; i++) {
      lineBuf[i] = isRow ? grid[idx * W + i]! : grid[i * W + idx]!;
    }
    if (!lineSolve(lineBuf, n, clue, forcedBuf)) return 'contradiction';
    for (let i = 0; i < n; i++) {
      const f = forcedBuf[i]!;
      if (f === UNKNOWN) continue;
      const gi = isRow ? idx * W + i : i * W + idx;
      const cur = grid[gi]!;
      if (cur === UNKNOWN) {
        grid[gi] = f;
        unknown--;
        const other = isRow ? H + i : i;
        if (!dirty[other]) {
          dirty[other] = 1;
          queue.push(other);
        }
      } else if (cur !== f) {
        return 'contradiction';
      }
    }
  }
  return unknown === 0 ? 'solved' : 'stalled';
}

// ---- line placement counting / enumeration -------------------------------
// Scratch for counting placements, capped so the count never overflows.
const cnt = new Int32Array((MAXN + 1) * (MAXK + 1));

// Number of placements of `clue` on `line` consistent with its known cells,
// capped at cap + 1 (a return above cap means "more than cap").
function countPlacements(line: Int8Array, n: number, clue: number[], cap: number): number {
  const k = clue.length;
  const stride = MAXK + 1;
  // A placement count is one DP pass, far cheaper than a line solve; charge
  // it as a few work units so the budget tracks real time, not raw loops.
  workUsed += 5;
  const emptyPre = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) emptyPre[i + 1] = emptyPre[i] + (line[i] === EMPTY ? 1 : 0);
  const blockOk = (s: number, len: number): boolean => emptyPre[s + len] - emptyPre[s] === 0;
  for (let j = 0; j <= k; j++) cnt[j] = j === 0 ? 1 : 0;
  for (let i = 1; i <= n; i++) {
    const base = i * stride;
    const prev = (i - 1) * stride;
    cnt[base] = line[i - 1] !== FILLED ? cnt[prev] : 0;
    for (let j = 1; j <= k; j++) {
      let v = line[i - 1] !== FILLED ? cnt[prev + j] : 0;
      const len = clue[j - 1]!;
      const s = i - len;
      if (s >= 0 && blockOk(s, len) && (s === 0 || line[s - 1] !== FILLED)) {
        v += cnt[(s > 0 ? s - 1 : 0) * stride + (j - 1)];
      }
      cnt[base + j] = v > cap ? cap + 1 : v;
    }
  }
  return cnt[n * stride + k]!;
}

// All placements of `clue` on `line`, each as an array of block start
// positions. Call only when countPlacements says the count is small.
function enumeratePlacements(
  line: Int8Array,
  n: number,
  clue: number[],
  out: number[][],
): void {
  const starts: number[] = [];
  const place = (pos: number, b: number): void => {
    if (b === clue.length) {
      for (let i = pos; i < n; i++) if (line[i] === FILLED) return;
      out.push(starts.slice());
      return;
    }
    const len = clue[b]!;
    for (let s = pos; s + len <= n; s++) {
      let ok = true;
      for (let i = pos; i < s; i++) if (line[i] === FILLED) { ok = false; break; }
      if (!ok) continue;
      for (let i = s; i < s + len; i++) if (line[i] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      if (s + len < n && line[s + len] === FILLED) continue;
      starts.push(s);
      place(s + len + 1, b + 1);
      starts.pop();
      if (line[s] === FILLED) break;
    }
  };
  place(0, 0);
}

// The line (row or column) with the fewest consistent placements, after a
// propagation fixpoint. Returns null when every line is complete.
// Cheap selection: rank lines by their unknown-cell count (a plain scan),
// count placements only for the three most-constrained candidates, and pick
// the smallest count. Counting every line at every node would dominate the
// search, since a count is a full DP per line.
function chooseBranchLine(
  grid: Int8Array,
  p: Puzzle,
): { isRow: boolean; idx: number; count: number } | null {
  const { width: W, height: H } = p;
  // Three most-constrained lines, ordered by (unknowns, row-before-column,
  // index): deterministic, no sort needed.
  const cands: { isRow: boolean; idx: number; unknown: number }[] = [];
  const consider = (isRow: boolean, idx: number, unknown: number): void => {
    if (unknown === 0) return;
    let at = cands.length;
    for (let i = 0; i < cands.length; i++) {
      const c = cands[i]!;
      if (
        unknown < c.unknown ||
        (unknown === c.unknown && ((!isRow && c.isRow) || (isRow === c.isRow && idx < c.idx)))
      ) {
        at = i;
        break;
      }
    }
    cands.splice(at, 0, { isRow, idx, unknown });
    if (cands.length > 3) cands.pop();
  };
  for (let y = 0; y < H; y++) {
    let unknown = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) unknown++;
    consider(true, y, unknown);
  }
  for (let x = 0; x < W; x++) {
    let unknown = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) unknown++;
    consider(false, x, unknown);
  }
  let best: { isRow: boolean; idx: number; count: number } | null = null;
  for (const cand of cands) {
    const n = cand.isRow ? W : H;
    for (let i = 0; i < n; i++) {
      lineBuf[i] = cand.isRow ? grid[cand.idx * W + i]! : grid[i * W + cand.idx]!;
    }
    const clue = cand.isRow ? p.rows[cand.idx]! : p.cols[cand.idx]!;
    const c = countPlacements(lineBuf, n, clue, 65536);
    if (!best || c < best.count) best = { isRow: cand.isRow, idx: cand.idx, count: c };
  }
  return best;
}

// First unknown cell of one line.
function firstUnknownOnLine(grid: Int8Array, p: Puzzle, isRow: boolean, idx: number): number {
  const { width: W, height: H } = p;
  if (isRow) {
    for (let x = 0; x < W; x++) if (grid[idx * W + x] === UNKNOWN) return idx * W + x;
  } else {
    for (let y = 0; y < H; y++) if (grid[y * W + idx] === UNKNOWN) return y * W + idx;
  }
  return -1;
}

// ---- search -----------------------------------------------------------------

// Try both values of every unknown cell; a value that contradicts is ruled
// out. A trial that solves the puzzle is adopted at once. Returns the state
// of the (possibly updated) grid. Only called at the search root: deeper
// nodes branch instead of probing again.
// A probe pass tries both values of unknown cells; cap the trials so one
// root probe cannot eat the whole set's budget on a 70x70 puzzle.
const PROBE_TRIAL_LIMIT = 200000;

function probe(grid: Int8Array, p: Puzzle): PropResult {
  const { width: W, height: H } = p;
  let trials = 0;
  for (;;) {
    const r0 = propagate(grid, p);
    if (process.env.DEBUG_WORK && r0 !== 'stalled') console.error('probe: initial propagate ->', r0);
    if (r0 !== 'stalled') return r0;
    let changed = false;
    const unknowns: number[] = [];
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknowns.push(i);
    for (const cell of unknowns) {
      if (grid[cell] !== UNKNOWN) continue;
      if (!budgetLeft() || trials >= PROBE_TRIAL_LIMIT) {
        if (process.env.DEBUG_WORK) console.error('probe: trial cap hit at', trials, 'trials');
        return 'stalled';
      }
      trials++;
      const y = Math.floor(cell / W);
      const x = cell % W;
      const seed = [y, H + x];
      const trial = grid.slice();
      trial[cell] = FILLED;
      const rf = propagate(trial, p, seed);
      if (rf === 'solved') {
        grid.set(trial);
        return 'solved';
      }
      if (rf === 'contradiction') {
        grid[cell] = EMPTY;
        changed = true;
        const r = propagate(grid, p, seed);
        if (process.env.DEBUG_WORK && r !== 'stalled') console.error('probe: after FILLED ruled out, cell', cell, '->', r);
        if (r !== 'stalled') return r;
        continue;
      }
      if (rf === 'budget') return 'budget';
      const trial2 = grid.slice();
      trial2[cell] = EMPTY;
      const re = propagate(trial2, p, seed);
      if (re === 'solved') {
        grid.set(trial2);
        return 'solved';
      }
      if (re === 'contradiction') {
        grid[cell] = FILLED;
        changed = true;
        const r = propagate(grid, p, seed);
        if (process.env.DEBUG_WORK && r !== 'stalled') console.error('probe: after EMPTY ruled out, cell', cell, '->', r);
        if (r !== 'stalled') return r;
        continue;
      }
      if (re === 'budget') return 'budget';
      // Both trials survived: every cell they agree on is forced. Those
      // newly set cells must be propagated before the next trial, or the
      // next trial runs on a stale grid (the kit's probe re-solves here).
      const agreeSeed: number[] = [];
      const agreeSeen = new Uint8Array(H + W);
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && trial[i] !== UNKNOWN && trial[i] === trial2[i]) {
          grid[i] = trial[i];
          changed = true;
          const yy = Math.floor(i / W);
          const xx = i % W;
          if (!agreeSeen[yy]) { agreeSeen[yy] = 1; agreeSeed.push(yy); }
          if (!agreeSeen[H + xx]) { agreeSeen[H + xx] = 1; agreeSeed.push(H + xx); }
        }
      }
      if (agreeSeed.length > 0) {
        const r = propagate(grid, p, agreeSeed);
        if (r !== 'stalled') return r;
      }
    }
    if (!changed) return 'stalled';
  }
}

function search(grid: Int8Array, p: Puzzle, depth: number, seed?: number[]): boolean {
  nodesUsed += 1;
  if (!budgetLeft()) {
    if (process.env.DEBUG_WORK && depth === 0) {
      console.error(`root abort: work=${workUsed} nodes=${nodesUsed}`);
    }
    return false;
  }
  const r = depth === 0 ? probe(grid, p) : propagate(grid, p, seed);
  if (r === 'solved') return true;
  if (r === 'contradiction' || r === 'budget') return false;
  if (!budgetLeft()) return false;
  const { width: W, height: H } = p;
  const branch = chooseBranchLine(grid, p);
  if (!branch) {
    // No line holds an unknown cell, so the grid is complete; propagate has
    // already verified every line, but check the grid directly to be safe.
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return false;
    return true;
  }
  if (branch.count <= 256) {
    // Branch on the whole line: try each of its consistent placements.
    const n = branch.isRow ? W : H;
    const clue = branch.isRow ? p.rows[branch.idx]! : p.cols[branch.idx]!;
    for (let i = 0; i < n; i++) {
      lineBuf[i] = branch.isRow ? grid[branch.idx * W + i]! : grid[i * W + branch.idx]!;
    }
    const placements: number[][] = [];
    enumeratePlacements(lineBuf, n, clue, placements);
    for (const starts of placements) {
      if (!budgetLeft()) return false;
      const trial = grid.slice();
      // Apply the placement: covered cells filled, the rest empty. Seed the
      // line itself plus the perpendicular line of every cell it changed, so
      // propagation re-solves exactly the lines that can have moved.
      const seed: number[] = [branch.isRow ? branch.idx : H + branch.idx];
      let si = 0;
      for (let i = 0; i < n; i++) {
        let v = EMPTY;
        if (si < starts.length) {
          const s = starts[si]!;
          const len = clue[si]!;
          if (i >= s && i < s + len) v = FILLED;
          if (i === s + len - 1) si++;
        }
        const gi = branch.isRow ? branch.idx * W + i : i * W + branch.idx;
        if (trial[gi] === UNKNOWN) seed.push(branch.isRow ? H + i : i);
        trial[gi] = v;
      }
      if (search(trial, p, depth + 1, seed)) {
        grid.set(trial);
        return true;
      }
    }
    return false;
  }
  // Too many placements: fall back to branching on one cell of this line.
  const cell = firstUnknownOnLine(grid, p, branch.isRow, branch.idx);
  if (cell < 0) return true;
  const cellSeed = [Math.floor(cell / W), H + (cell % W)];
  for (const value of [FILLED, EMPTY]) {
    if (!budgetLeft()) return false;
    const trial = grid.slice();
    trial[cell] = value;
    if (search(trial, p, depth + 1, cellSeed)) {
      grid.set(trial);
      return true;
    }
  }
  return false;
}

// ---- main -------------------------------------------------------------------

function solvePuzzle(p: Puzzle): Int8Array {
  const grid = new Int8Array(p.width * p.height);
  search(grid, p, 0);
  return grid;
}

function render(grid: Int8Array, p: Puzzle): string {
  const out: string[] = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) {
      row += grid[y * p.width + x] === FILLED ? '#' : '.';
    }
    out.push(row);
  }
  return out.join('\n') + '\n';
}

const ids = readdirSync(INPUT).sort();
for (const id of ids) {
  const text = readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8');
  const puzzle = parsePuzzle(text);
  const before = workUsed;
  const nodesBefore = nodesUsed;
  const cells = puzzle.width * puzzle.height;
  const share = cells > LARGE_CELLS ? LARGE_WORK_SHARE : INSTANCE_WORK_SHARE;
  instanceWorkLimit = Math.min(WORK_LIMIT, workUsed + share);
  instanceNodeLimit = nodesUsed + INSTANCE_NODE_SHARE;
  const grid = solvePuzzle(puzzle);
  if (process.env.DEBUG_WORK) {
    let unk = 0;
    for (const v of grid) if (v === UNKNOWN) unk++;
    console.error(`${id}: work=${workUsed - before} nodes=${nodesUsed - nodesBefore} unknown=${unk}`);
  }
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), render(grid, puzzle));
}
