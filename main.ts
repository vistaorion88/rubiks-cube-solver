// rubiks-cube-solver-01 entry: a two-phase solver for the 3x3x3 cube, written from the algorithm's
// published mathematics (Herbert Kociemba's two-phase method). Phase 1 brings the cube into the
// subgroup G1 = <U, D, R2, F2, L2, B2> (all orientations solved, the four middle-slice edges in the
// slice); phase 2 solves inside G1. The search deepens on the TOTAL solution length, so the first
// solution found at a given length is the shortest the two phases can join at that length, and the
// outer loop keeps lowering the target until the work budget runs out: shallow scrambles (16-18 moves)
// usually settle at or under the scramble's length less two.
//
// Everything is budgeted in SEARCH NODES, never in time: the program reads no clock, so two runs on
// the same set write byte-identical answers. Pruning tables are rebuilt from the move tables at
// startup by breadth-first search (a fixed amount of work), and every table lives in this one file.
//
// Cube model (the competition's own convention): facelet string of 54 letters, faces U R F D L B,
// corners URF UFL ULB UBR DFR DLF DBL DRB, edges UR UF UL UB DR DF DL DB FR FL BL BR. A move is
// face * 3 + power (0 quarter, 1 half, 2 counter-quarter), the half-turn metric.

import { mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------- the cube's six quarter turns (cubie permutations and orientation deltas) ----------
const QB = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
// The 18 moves: MV[m] applied to a cubie state x gives y with y.cp[to] = x.cp[mv.cp[to]] etc.
const MV = [];
for (let face = 0; face < 6; face++) {
  let cur = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  for (let power = 0; power < 3; power++) {
    const q = QB[face];
    const nxt = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
    for (let to = 0; to < 8; to++) { const fr = q.cp[to]; nxt.cp[to] = cur.cp[fr]; nxt.co[to] = (cur.co[fr] + q.co[to]) % 3; }
    for (let to = 0; to < 12; to++) { const fr = q.ep[to]; nxt.ep[to] = cur.ep[fr]; nxt.eo[to] = (cur.eo[fr] + q.eo[to]) % 2; }
    cur = nxt;
    MV.push(cur);
  }
}
const FACE_OF = MV.map((_, m) => (m / 3) | 0);
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of U R F D L B
const G1_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16]; // U U2 U' D D2 D' R2 F2 L2 B2
const IS_G1 = new Array(18).fill(false);
for (const m of G1_MOVES) IS_G1[m] = true;

// ---------- facelet string -> cubie state ----------
const FACES = 'URFDLB';
const fl = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fl('U', 9), fl('R', 1), fl('F', 3)], [fl('U', 7), fl('F', 1), fl('L', 3)],
  [fl('U', 1), fl('L', 1), fl('B', 3)], [fl('U', 3), fl('B', 1), fl('R', 3)],
  [fl('D', 3), fl('F', 9), fl('R', 7)], [fl('D', 1), fl('L', 9), fl('F', 7)],
  [fl('D', 7), fl('B', 9), fl('L', 7)], [fl('D', 9), fl('R', 9), fl('B', 7)],
];
const EDGE_FACELET = [
  [fl('U', 6), fl('R', 2)], [fl('U', 8), fl('F', 2)], [fl('U', 4), fl('L', 2)], [fl('U', 2), fl('B', 2)],
  [fl('D', 6), fl('R', 8)], [fl('D', 2), fl('F', 8)], [fl('D', 4), fl('L', 8)], [fl('D', 8), fl('B', 8)],
  [fl('F', 6), fl('R', 4)], [fl('F', 4), fl('L', 6)], [fl('B', 6), fl('L', 4)], [fl('B', 4), fl('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function fromFacelets(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    const c0 = s[CORNER_FACELET[i][ori]];
    const c1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    cp[i] = CORNER_COLOR.findIndex((cc) => cc[0] === c0 && cc[1] === c1 && cc[2] === c2);
    co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    if (j >= 0) { ep[i] = j; eo[i] = 0; }
    else { ep[i] = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); eo[i] = 1; }
  }
  return { cp, co, ep, eo };
}

// ---------- coordinates ----------
// twist: co[0..6] in base 3 (co[7] follows from the twist sum). flip: eo[0..10] in base 2.
// slice: which 4 of the 12 edge positions hold the slice edges (FR FL BL BR), a combination rank.
// cpRank / epRank: Lehmer ranks of the corner permutation and of the 8 U/D edges' permutation.
// spRank: Lehmer rank of the 4 slice edges' order inside the slice (phase 2 only).
const Cnk = (n, k) => { if (k < 0 || n < k) return 0; let r = 1; for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1); return r; };
function twistOf(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function flipOf(eo) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + eo[i]; return f; }
function sliceOf(ep) {
  let c = 0, k = 0;
  for (let pos = 0; pos < 12 && k < 4; pos++) if (ep[pos] >= 8) { k++; c += Cnk(pos, k); }
  return c;
}
function permRank(p, n) {
  let r = 0;
  for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++; r = r * (n - i) + c; }
  return r;
}
const SLICE_SOLVED = sliceOf([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]); // 494 in this encoding

// ---------- coordinate move tables (built once, by decode -> turn -> encode) ----------
function buildTables() {
  const twistMove = new Int32Array(2187 * 18);
  const flipMove = new Int32Array(2048 * 18);
  const sliceMove = new Int32Array(495 * 18);
  const cpMove = new Int32Array(40320 * 18);
  const epMove = new Int32Array(40320 * 18); // U/D-edge permutation; only G1 columns are meaningful
  const spMove = new Int32Array(24 * 18);     // slice-edge order; only G1 columns are meaningful
  const co = new Array(8), eo = new Array(12), ep = new Array(12), cp = new Array(8);
  for (let t = 0; t < 2187; t++) {
    let x = t, sum = 0;
    for (let i = 6; i >= 0; i--) { co[i] = x % 3; sum += co[i]; x = (x / 3) | 0; }
    co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      const mv = MV[m]; let nt = 0;
      for (let to = 0; to < 7; to++) nt = nt * 3 + ((co[mv.cp[to]] + mv.co[to]) % 3);
      twistMove[t * 18 + m] = nt;
    }
  }
  for (let f = 0; f < 2048; f++) {
    let sum = 0;
    for (let i = 0; i < 11; i++) { eo[i] = (f >> (10 - i)) & 1; sum += eo[i]; }
    eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) {
      const mv = MV[m]; let nf = 0;
      for (let to = 0; to < 11; to++) nf = nf * 2 + ((eo[mv.ep[to]] + mv.eo[to]) % 2);
      flipMove[f * 18 + m] = nf;
    }
  }
  for (let s = 0; s < 495; s++) {
    // unrank the combination: positions of the four slice edges
    const pos = [];
    let rem = s;
    for (let k = 4; k >= 1; k--) { let p = k - 1; while (Cnk(p + 1, k) <= rem) p++; rem -= Cnk(p, k); pos.push(p); }
    pos.reverse();
    ep.fill(-1);
    pos.forEach((p, i) => { ep[p] = 8 + i; });
    let nxt = 0;
    for (let i = 0; i < 12; i++) if (ep[i] < 0) ep[i] = nxt++;
    for (let m = 0; m < 18; m++) {
      const mv = MV[m]; const nep = new Array(12);
      for (let to = 0; to < 12; to++) nep[to] = ep[mv.ep[to]];
      sliceMove[s * 18 + m] = sliceOf(nep);
    }
  }
  const unrankPerm = (rank, n, out) => {
    const avail = []; for (let i = 0; i < n; i++) avail.push(i);
    let r = rank;
    for (let i = 0; i < n; i++) { const fct = [1, 1, 2, 6, 24, 120, 720, 5040][n - 1 - i] || 1; const k = (r / fct) | 0; r -= k * fct; out[i] = avail.splice(k, 1)[0]; }
  };
  for (let c = 0; c < 40320; c++) {
    unrankPerm(c, 8, cp);
    for (let m = 0; m < 18; m++) {
      const mv = MV[m]; const ncp = new Array(8);
      for (let to = 0; to < 8; to++) ncp[to] = cp[mv.cp[to]];
      cpMove[c * 18 + m] = permRank(ncp, 8);
    }
  }
  for (let e = 0; e < 40320; e++) {
    unrankPerm(e, 8, cp); // reuse buffer as the U/D edge permutation
    for (let i = 0; i < 8; i++) ep[i] = cp[i];
    ep[8] = 8; ep[9] = 9; ep[10] = 10; ep[11] = 11;
    for (const m of G1_MOVES) {
      const mv = MV[m]; const nep = new Array(12);
      for (let to = 0; to < 12; to++) nep[to] = ep[mv.ep[to]];
      epMove[e * 18 + m] = permRank(nep.slice(0, 8), 8);
    }
  }
  for (let s = 0; s < 24; s++) {
    unrankPerm(s, 4, cp);
    for (let i = 0; i < 8; i++) ep[i] = i;
    for (let i = 0; i < 4; i++) ep[8 + i] = 8 + cp[i];
    for (const m of G1_MOVES) {
      const mv = MV[m]; const nep = new Array(12);
      for (let to = 0; to < 12; to++) nep[to] = ep[mv.ep[to]];
      spMove[s * 18 + m] = permRank(nep.slice(8).map((v) => v - 8), 4);
    }
  }
  return { twistMove, flipMove, sliceMove, cpMove, epMove, spMove };
}

// ---------- pruning tables (breadth-first distances over coordinate pairs) ----------
function bfsPairs(sizeA, sizeB, moveA, moveB, rootB, moves) {
  const size = sizeA * sizeB;
  const dist = new Int8Array(size).fill(-1);
  const queue = new Int32Array(size);
  let qh = 0, qt = 0;
  dist[rootB] = 0; queue[qt++] = rootB;
  while (qh < qt) {
    const cur = queue[qh++];
    const a = (cur / sizeB) | 0, b = cur % sizeB;
    const d = dist[cur] + 1;
    for (const m of moves) {
      const nidx = moveA[a * 18 + m] * sizeB + moveB[b * 18 + m];
      if (dist[nidx] === -1) { dist[nidx] = d; queue[qt++] = nidx; }
    }
  }
  return dist;
}
function bfsSingle(size, moveT, moves) {
  const dist = new Int8Array(size).fill(-1);
  const queue = new Int32Array(size);
  let qh = 0, qt = 0;
  dist[0] = 0; queue[qt++] = 0;
  while (qh < qt) {
    const cur = queue[qh++];
    const d = dist[cur] + 1;
    for (const m of moves) {
      const n = moveT[cur * 18 + m];
      if (dist[n] === -1) { dist[n] = d; queue[qt++] = n; }
    }
  }
  return dist;
}

const T = buildTables();
const ALL = Array.from({ length: 18 }, (_, i) => i);
const pruneTwistSlice = bfsPairs(2187, 495, T.twistMove, T.sliceMove, SLICE_SOLVED, ALL);
const pruneFlipSlice = bfsPairs(2048, 495, T.flipMove, T.sliceMove, SLICE_SOLVED, ALL);
const pruneCp = bfsSingle(40320, T.cpMove, ALL);
const pruneCpSp = bfsPairs(40320, 24, T.cpMove, T.spMove, 0, G1_MOVES);
const pruneEpSp = bfsPairs(40320, 24, T.epMove, T.spMove, 0, G1_MOVES);

// ---------- the search ----------
let nodes = 0;
let nodeLimit = 0;
let aborted = false;

// phase-1 stacks (coordinates after `depth` moves) and the phase-1 move stack
const MAXD = 40;
const sTw = new Int32Array(MAXD), sFl = new Int32Array(MAXD), sSl = new Int32Array(MAXD), sCp = new Int32Array(MAXD);
const sEp = Array.from({ length: MAXD }, () => new Int8Array(12)); // full edge permutation per depth
const sMv = new Int32Array(MAXD);
// phase-2 stacks
const sCp2 = new Int32Array(MAXD), sEp2 = new Int32Array(MAXD), sSp2 = new Int32Array(MAXD);
const sMv2 = new Int32Array(MAXD);
let solution = null;
let p2Used = 0;

// Phase 2: IDA* inside G1, accepting the first solved state at any depth up to the limit.
// Children are tried in order of their heuristic value, which finds first solutions faster.
const ordM = Array.from({ length: MAXD }, () => new Int32Array(10));
const ordH = Array.from({ length: MAXD }, () => new Int32Array(10));
function dfs2(depth, limit, prevFace) {
  const cp = sCp2[depth], ep = sEp2[depth], sp = sSp2[depth];
  const h = Math.max(pruneCpSp[cp * 24 + sp], pruneEpSp[ep * 24 + sp]);
  if (h === 0) { p2Used = depth; return true; }
  if (h > limit - depth) return false;
  if (++nodes > nodeLimit) { aborted = true; return false; }
  const oM = ordM[depth], oH = ordH[depth];
  let n = 0;
  for (const m of G1_MOVES) {
    const f = FACE_OF[m];
    if (f === prevFace) continue;
    if (prevFace >= 0 && OPP[f] === prevFace && f < prevFace) continue;
    const ncp = T.cpMove[cp * 18 + m], nep = T.epMove[ep * 18 + m], nsp = T.spMove[sp * 18 + m];
    oM[n] = m;
    oH[n] = Math.max(pruneCpSp[ncp * 24 + nsp], pruneEpSp[nep * 24 + nsp]);
    n++;
  }
  // insertion sort the n children by their heuristic, ascending
  for (let i = 1; i < n; i++) {
    const mm = oM[i], hh = oH[i];
    let j = i - 1;
    while (j >= 0 && oH[j] > hh) { oM[j + 1] = oM[j]; oH[j + 1] = oH[j]; j--; }
    oM[j + 1] = mm; oH[j + 1] = hh;
  }
  for (let i = 0; i < n; i++) {
    const m = oM[i];
    sCp2[depth + 1] = T.cpMove[cp * 18 + m];
    sEp2[depth + 1] = T.epMove[ep * 18 + m];
    sSp2[depth + 1] = T.spMove[sp * 18 + m];
    sMv2[depth] = m;
    if (dfs2(depth + 1, limit, FACE_OF[m])) return true;
    if (aborted) return false;
  }
  return false;
}

// Phase 1: DFS toward G1 with phase 1 capped at d1 moves and the whole solution at `total`.
// Reaching G1 (h1 == 0) at any depth <= d1 hands over to phase 2 with the moves left.
function dfs1(depth, d1, total) {
  const tw = sTw[depth], fl = sFl[depth], sl = sSl[depth], cp = sCp[depth];
  const h1 = Math.max(pruneTwistSlice[tw * 495 + sl], pruneFlipSlice[fl * 495 + sl]);
  if (h1 > d1 - depth) return false;
  if (depth + pruneCp[cp] > total) return false;
  if (++nodes > nodeLimit) { aborted = true; return false; }
  if (h1 === 0) {
    const epArr = sEp[depth];
    sCp2[0] = cp;
    sEp2[0] = permRank(epArr.slice(0, 8), 8);
    sSp2[0] = permRank(epArr.slice(8).map((v) => v - 8), 4);
    const prevFace = depth > 0 ? FACE_OF[sMv[depth - 1]] : -1;
    if (dfs2(0, total - depth, prevFace)) {
      solution = [...sMv.slice(0, depth), ...sMv2.slice(0, p2Used)];
      return true;
    }
    return false;
  }
  if (depth === d1) return false;
  const prevFace = depth > 0 ? FACE_OF[sMv[depth - 1]] : -1;
  const twB = tw * 18, flB = fl * 18, slB = sl * 18, cpB = cp * 18;
  for (let m = 0; m < 18; m++) {
    const f = FACE_OF[m];
    if (f === prevFace) continue;
    if (prevFace >= 0 && OPP[f] === prevFace && f < prevFace) continue;
    sTw[depth + 1] = T.twistMove[twB + m];
    sFl[depth + 1] = T.flipMove[flB + m];
    sSl[depth + 1] = T.sliceMove[slB + m];
    sCp[depth + 1] = T.cpMove[cpB + m];
    const mvEp = MV[m].ep, epHere = sEp[depth], epNext = sEp[depth + 1];
    for (let to = 0; to < 12; to++) epNext[to] = epHere[mvEp[to]];
    sMv[depth] = m;
    if (dfs1(depth + 1, d1, total)) return true;
    if (aborted) return false;
  }
  return false;
}

// Post-process a solution: if its trajectory visits a cubie state twice, the moves between the
// two visits cancel and can be cut; neighbouring turns of one face then merge. Both preserve
// the end state (solved), so the result still solves the cube, never longer than the input.
function shorten(cube, moves) {
  const keyOf = (s) => s.cp.join(',') + '|' + s.co.join(',') + '|' + s.ep.join(',') + '|' + s.eo.join(',');
  let seq = moves.slice();
  for (;;) {
    const seen = new Map();
    let st = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
    seen.set(keyOf(st), 0);
    let cut = null;
    for (let i = 0; i < seq.length; i++) {
      const mv = MV[seq[i]];
      const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
      for (let to = 0; to < 8; to++) { ncp[to] = st.cp[mv.cp[to]]; nco[to] = (st.co[mv.cp[to]] + mv.co[to]) % 3; }
      for (let to = 0; to < 12; to++) { nep[to] = st.ep[mv.ep[to]]; neo[to] = (st.eo[mv.ep[to]] + mv.eo[to]) % 2; }
      st = { cp: ncp, co: nco, ep: nep, eo: neo };
      const k = keyOf(st);
      if (seen.has(k)) { cut = [seen.get(k), i]; break; }
      seen.set(k, i + 1);
    }
    if (cut === null) break;
    seq = [...seq.slice(0, cut[0]), ...seq.slice(cut[1] + 1)];
  }
  let changed = true;
  while (changed) {
    changed = false;
    for (let i = 0; i + 1 < seq.length; i++) {
      const a = seq[i], b = seq[i + 1];
      if (((a / 3) | 0) === ((b / 3) | 0)) {
        const q = (((a % 3) + 1) + ((b % 3) + 1)) % 4;
        if (q === 0) seq = [...seq.slice(0, i), ...seq.slice(i + 2)];
        else seq = [...seq.slice(0, i), ((a / 3) | 0) * 3 + (q - 1), ...seq.slice(i + 2)];
        changed = true;
        break;
      }
    }
  }
  return seq;
}

// Solve one cube within a node budget: pass A joins the two phases at several phase-1
// lengths and keeps the shortest; pass B tries to re-join just under the incumbent.
function solveCube(cube, budget) {
  sTw[0] = twistOf(cube.co);
  sFl[0] = flipOf(cube.eo);
  sSl[0] = sliceOf(cube.ep);
  sCp[0] = permRank(cube.cp, 8);
  for (let i = 0; i < 12; i++) sEp[0][i] = cube.ep[i];
  const hStart = Math.max(pruneTwistSlice[sTw[0] * 495 + sSl[0]], pruneFlipSlice[sFl[0] * 495 + sSl[0]]);
  const lb = Math.max(hStart, pruneCp[sCp[0]]);
  nodes = 0;
  nodeLimit = budget;
  aborted = false;
  solution = null;
  let best = null;
  const tryJoin = (d1, total, cap) => {
    const save = nodeLimit;
    nodeLimit = Math.min(save, cap);
    aborted = false;
    if (dfs1(0, d1, total) && solution !== null && (best === null || solution.length < best.length)) best = solution;
    nodeLimit = save;
  };
  // Pass A (the guarantee, and diversity): one join attempt per phase-1 length near the G1
  // distance, each a success search (cheap), keeping the shortest join found.
  for (let d1 = hStart; d1 <= Math.min(hStart + 6, 16); d1++) {
    tryJoin(d1, d1 + 14, nodes + Math.floor(budget * 0.45));
    if (nodes > budget * 0.45) break;
  }
  if (best === null || best.length > 20) {
    for (let d1 = hStart; d1 <= Math.min(hStart + 6, 16); d1++) {
      tryJoin(d1, d1 + 20, nodes + Math.floor(budget * 0.6));
      if (nodes > budget * 0.6) break;
    }
  }
  if (best === null) return { moves: null, nodesUsed: nodes };
  // Pass B (targeted descent): try to join just under the incumbent -- one under, then
  // two, then three -- and restart the round after every improvement. Each attempt is
  // node-capped; a total that cannot be proven or joined leaves the incumbent standing.
  let improved = true;
  let rounds = 0;
  while (improved && nodes < nodeLimit && rounds++ < 4) {
    improved = false;
    for (const total of [best.length - 1, best.length - 2, best.length - 3]) {
      if (total < lb || nodes >= nodeLimit) continue;
      const cap = nodes + Math.floor((nodeLimit - nodes) * 0.5);
      const before = best;
      const d1Lo = Math.max(hStart, total - 16);
      const d1Hi = Math.min(hStart + 5, total);
      for (let d1 = d1Lo; d1 <= d1Hi; d1++) {
        tryJoin(d1, total, cap);
        if (best !== before || nodes >= cap) break;
      }
      if (best !== before) { improved = true; break; }
    }
  }
  return { moves: shorten(cube, best), nodesUsed: nodes };
}

// ---------- main ----------
const MOVE_NAME = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// One node budget for the whole set, shared with rollover: a cube may spend up to twice its
// equal share of what is left, so easy cubes leave their nodes to the hard ones.
const TOTAL_NODE_BUDGET = 14000000;
const ids = readdirSync(I).filter((id) => { try { return statSync(join(I, id)).isDirectory(); } catch { return false; } }).sort();
let spent = 0;
ids.forEach((id, idx) => {
  const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  const share = Math.floor(((TOTAL_NODE_BUDGET - spent) / (ids.length - idx)) * 1.5);
  const { moves, nodesUsed } = solveCube(cube, share);
  spent += nodesUsed;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map(MOVE_NAME).join(' ') + '\n');
});
