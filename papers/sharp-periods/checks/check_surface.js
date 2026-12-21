// Ranks for the two surface tests of (4.3). See REVIEW.md for the
// characteristic-zero upper bounds and the independent geometric counts.
// The prime gives lower bounds on ranks of integer matrices.
"use strict";
const assert = require("node:assert/strict");

const prime = 10007;
const dimension = d => (d + 1) * (d + 2) / 2;
// Within total degree d the index i selects x^i y^(d-i).
const index = (d, i) => dimension(d - 1) + i;

function inverse(a) {
  let x = 1;
  for (let b = prime - 2; b > 0; b >>= 1) {
    if (b & 1) x = x * a % prime;
    a = a * a % prime;
  }
  return x;
}

// A characteristic-zero test of the signs and the highest permitted degrees.
// Put G = product(P_i), r = x^k. Expand b_x dy - b_y dx = 2G dr + r dG
// and c_i = (b · grad(P_i))/P_i independently of the coefficient matrix.
function exactVector(labels, t) {
  const k = t + 2 - labels.reduce((s, [d]) => s + d, 0);
  assert(k > 0);
  const fields = Array.from({length: 2 + labels.length}, () => new Map());
  function add(v, x, y, c) {
    if (c === 0n) return;
    assert(x >= 0 && y >= 0 && x + y <= t + (v < 2 ? 1 : 0));
    const key = index(x + y, x);
    fields[v].set(key, (fields[v].get(key) || 0n) + c);
  }
  // Pick one monomial from each label. C x^A y^B is their product.
  function expand(picks, A, B, C) {
    if (picks.length < labels.length) {
      const [d, c, ay, ax] = labels[picks.length];
      for (const [a, b, h] of [[0,0,c], [0,d,ay], [d,0,ax]])
        expand([...picks, [a,b]], A + a, B + b, C * BigInt(h));
      return;
    }
    add(0, k + A - 1, B, -C * BigInt(2*k + A));
    add(1, k + A, B - 1, C * BigInt(B));
    picks.forEach(([a, b], i) =>
      add(2 + i, k + A - 1, B - 1, C * BigInt(B*a - (2*k + A)*b)));
  }
  expand([], 0, 0, 1n);
  return fields;
}

function check(labels, cutoff, firstCutoff, expected) {
  // Each label [r, c, ay, ax] gives the polynomial c + ay*y^r + ax*x^r.
  // The blocks are D = 2 div(b) - sum(c_i), followed by the conditions
  // E_i = b·grad(P_i) - c_i P_i. High blocks pivot first.
  const nD = dimension(cutoff);
  let nRows = nD;
  const blocks = labels.map(([r, c, ay, ax]) => {
    const start = nRows;
    nRows += dimension(cutoff + r);
    return {start, r, c, a: [ay, ax]};
  });
  const column = new Int32Array(nRows);
  const pivots = new Array(nRows);
  let rankE = 0, rankD = 0, added = 0;
  const witness = exactVector(labels, cutoff);
  const residual = Array(nRows).fill(0n);

  function testColumn(v, d, i, entries) {
    const weight = witness[v].get(index(d, i));
    if (weight) {
      for (const [j, c] of entries)
        if (c) residual[j] += weight * BigInt(c);
    }
    insert(entries);
  }

  function insert(entries, extra = false) {
    let hi = -1;
    for (const [j, c] of entries) {
      if (c === 0) continue;
      assert(j >= 0 && j < nRows);
      column[j] = (c + prime) % prime;
      hi = Math.max(hi, j);
    }
    for (; hi >= 0; --hi) {
      const a = column[hi];
      if (a === 0) continue;
      column[hi] = 0;
      const prior = pivots[hi];
      if (prior) {
        for (let k = 0; k < prior.length; k += 2) {
          const j = prior[k];
          column[j] = (column[j] + (prime - a) * prior[k + 1]) % prime;
        }
        continue;
      }
      const b = inverse(a), tail = [];
      for (let j = 0; j < hi; ++j) {
        if (column[j]) {
          tail.push(j, b * column[j] % prime);
          column[j] = 0;
        }
      }
      pivots[hi] = Int32Array.from(tail);
      if (extra) ++added;
      else if (hi < nD) ++rankD;
      else ++rankE;
      return;
    }
  }

  // Columns for b_y and b_x.
  for (let v = 0; v < 2; ++v) {
    for (let d = 0; d <= cutoff + 1; ++d) {
      for (let i = 0; i <= d; ++i) {
        const entries = [[index(d - 1, i - v), 2 * (v ? i : d - i)]];
        for (const {start, r, a} of blocks)
          entries.push([start + index(d + r - 1, i + (r - 1) * v), r * a[v]]);
        testColumn(v, d, i, entries);
      }
    }
  }
  // Nonzero divergence ensures the test would fail for the opposite sign on sum(c_i).
  assert(residual.slice(0, nD).some(x => x !== 0n));
  // Columns for the c_i. None of the monomials within a column coincide.
  for (let d = 0; d <= cutoff; ++d) {
    for (let i = 0; i <= d; ++i) {
      for (let u = 0; u < blocks.length; ++u) {
        const {start, r, c, a} = blocks[u];
        testColumn(2 + u, d, i, [[index(d, i), -1], [start + index(d, i), -c],
                                [start + index(d + r, i), -a[0]],
                                [start + index(d + r, i + r), -a[1]]]);
      }
    }
  }
  assert(residual.every(x => x === 0n));

  for (let j = 0; j < dimension(firstCutoff); ++j) insert([[j, 1]], true);
  const rankStack = rankE + rankD;
  const nCols = 2 * dimension(cutoff + 1) + labels.length * nD;
  const totalDegree = blocks.reduce((d, {r}) => d + r, 0);
  assert.equal(rankE, nRows - nD);
  assert.equal(rankStack, nCols - dimension(cutoff + 2 - totalDegree));
  assert.equal(nD - rankD, expected);
  assert.equal(added, expected);
  console.log("%d labels, cutoff %d, constraint rank %d, combined rank %d, quotient %d, added %d.",
              labels.length, cutoff, rankE, rankStack, expected, added);
}

const ball = [2, 1, -1, -1];
for (const t of [51, 101]) check([[8, 2, 1, 1], ball], t, 51, 65);
for (const t of [69, 139]) check([[10, 10, 2, 1], [2, 1, -3, -2], ball], t, 69, 125);

