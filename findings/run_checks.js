#!/usr/bin/env node
'use strict';
/*
 * run_checks.js - zero-dependency deterministic self-test & regression suite
 * for the P5-3 fixes in the findings JS files (per-problem subfolders:
 * conjecture84/, conjecture199/).
 *
 * It never writes a report file: every child process is invoked in a
 * non-mutating mode (--self-test or a tiny bounded run), and the hashes of all
 * findings .md files (all subfolders) are compared before/after to prove
 * nothing changed.
 *
 * Exit code: 0 iff every check passes, 1 otherwise.
 */

const { spawnSync } = require('child_process');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const DIR = __dirname;
const C84 = path.join(DIR, 'conjecture84');
const C199 = path.join(DIR, 'conjecture199');
const NODE = process.execPath;
const results = [];

function run(script, args, timeoutMs) {
  const res = spawnSync(NODE, [path.join(DIR, script), ...args], {
    cwd: DIR, encoding: 'utf8', timeout: timeoutMs || 60000, windowsHide: true,
  });
  return { status: res.status, stdout: res.stdout || '', stderr: res.stderr || '', error: res.error };
}
function check(name, fn) {
  const t0 = Date.now();
  try {
    const detail = fn();
    const ms = Date.now() - t0;
    results.push({ name, ok: true, detail: detail || '', ms });
    console.log('PASS ' + name + (detail ? ' :: ' + detail : '') + ' (' + ms + ' ms)');
  } catch (e) {
    const ms = Date.now() - t0;
    results.push({ name, ok: false, detail: e.message, ms });
    console.log('FAIL ' + name + ' :: ' + e.message);
  }
}
function assert(cond, msg) { if (!cond) throw new Error(msg); }
function tail(s, n) { s = String(s || '').trim(); return s.length > (n || 300) ? s.slice(-(n || 300)) : s; }

function listFiles(dir, ext) {
  const out = [];
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    const p = path.join(dir, ent.name);
    if (ent.isDirectory()) out.push(...listFiles(p, ext));
    else if (!ext || ent.name.endsWith(ext)) out.push(p);
  }
  return out;
}
function relOf(abs) { return path.relative(DIR, abs).replace(/\\/g, '/'); }
function mdSnapshot() {
  const out = {};
  for (const abs of listFiles(DIR, '.md')) {
    out[relOf(abs)] = crypto.createHash('sha1').update(fs.readFileSync(abs)).digest('hex');
  }
  return out;
}
const mdBefore = mdSnapshot();

// ---------------------------------------------------------------- checks

check('hunt_quoted_core: exact tree(G) is not equated with cyclo', () => {
  const res = run('conjecture84/hunt_quoted_core.js', ['--self-test', '--seed', '1234'], 60000);
  assert(res.status === 0, 'exit ' + res.status + ' ' + tail(res.stderr || res.stdout));
  assert(/exactTree\(C5\)=4 != cyclo=1/.test(res.stdout), 'missing tree!=cyclo marker: ' + tail(res.stdout));
  return 'exactTree(C5)=4, cyclo=1';
});

check('hunt_r5_deep: 64-bit BigInt popcount covers bits 0..63', () => {
  const res = run('conjecture84/hunt_r5_deep.js', ['--self-test'], 60000);
  assert(res.status === 0, 'exit ' + res.status + ' ' + tail(res.stderr || res.stdout));
  assert(res.stdout.includes('popcount(1n<<40n)=1'), 'popcount(1n<<40n) != 1');
  assert(res.stdout.includes('popcount((1n<<40n)|1n)=2'), 'popcount((1n<<40n)|1n) != 2');
  return 'popcount(1n<<40n)=1, popcount((1n<<40n)|1n)=2';
});

check('nemotron_d4_check: rad<=4 filter and separated D4 counts', () => {
  const res = run('conjecture84/nemotron_d4_check.js', [], 90000);
  assert(res.status === 0, 'exit ' + res.status + ' ' + tail(res.stderr || res.stdout));
  const mNon = res.stdout.match(/Residual sets with D4 nonempty:\s*(\d+)/);
  const mTot = res.stdout.match(/Residual sets checked \(rad<=4\):\s*(\d+)/);
  assert(mNon, 'missing "Residual sets with D4 nonempty" summary');
  assert(mTot, 'missing "Residual sets checked (rad<=4)" summary');
  assert(mNon[1] === '5', 'D4 nonempty expected 5, got ' + mNon[1]);
  assert(mTot[1] === '163', 'residual total expected 163, got ' + mTot[1]);
  return 'D4 nonempty=5, residuals checked=163';
});

check('test_S1_lemmaM_close: mask-0 firstBad and hasInducedTree vs brute force', () => {
  const res = run('conjecture84/test_S1_lemmaM_close.js', ['--self-test'], 60000);
  assert(res.status === 0, 'exit ' + res.status + ' ' + tail(res.stderr || res.stdout));
  assert(res.stdout.includes('firstBad mask-0: 0'), 'mask-0 firstBad regression missing');
  const m = res.stdout.match(/hasInducedTree vs brute force:\s*(\d+) cases/);
  assert(m && Number(m[1]) > 0, 'hasInducedTree vs brute force did not run');
  return 'firstBad mask-0=0; ' + m[1] + ' DFS-vs-brute cases';
});

const FOREIGN_DIR = ['C:', 'Users', 'davea'].join('/'); // deliberately not a literal
check('no foreign ' + FOREIGN_DIR + ' paths in findings/**/*.js', () => {
  const bad = [];
  for (const abs of listFiles(DIR, '.js')) {
    const text = fs.readFileSync(abs, 'utf8').replace(/\\/g, '/');
    if (text.includes(FOREIGN_DIR)) bad.push(relOf(abs));
  }
  assert(!bad.length, 'found in: ' + bad.join(', '));
  return '0 occurrences';
});

check('report paths are local and writing is opt-in', () => {
  for (const f of ['test_lemma_L.js', 'hunt_r4.js', 'test_induced_cages.js', 'hunt_r5_plus.js']) {
    const src = fs.readFileSync(path.join(C84, f), 'utf8');
    assert(src.includes('path.join(__dirname'), f + ' does not use path.join(__dirname, ...)');
    assert(src.includes('--write') && src.includes('--out'), f + ' has no --write/--out opt-in');
    assert(src.includes('--self-test'), f + ' has no --self-test mode');
  }
  return '4 scripts: local default paths, opt-in writing, self-test mode';
});

check('path scripts: --self-test runs cleanly', () => {
  const runs = [
    ['conjecture84/hunt_r4.js', 120000],
    ['conjecture84/test_lemma_L.js', 120000],
    ['conjecture84/test_induced_cages.js', 120000],
    ['conjecture84/hunt_r5_plus.js', 120000],
  ];
  for (const [f, t] of runs) {
    const res = run(f, ['--self-test'], t);
    assert(res.status === 0, f + ' --self-test exit ' + res.status + ' ' + tail(res.stderr || res.stdout));
  }
  return runs.length + ' scripts passed';
});

check('hunt_conj199_*: syntax and bounded exit behaviour', () => {
  const files = fs.readdirSync(C199).filter(f => /^hunt_conj199.*\.js$/.test(f)).sort();
  assert(files.length >= 4, 'expected at least 4 hunt_conj199_* files, got ' + files.length);
  for (const f of files) {
    const chk = spawnSync(NODE, ['--check', path.join(C199, f)], { encoding: 'utf8', windowsHide: true });
    assert(chk.status === 0, f + ' syntax error: ' + tail(chk.stderr));
  }
  const runs = [
    ['conjecture199/hunt_conj199_targeted.js', ['--seed', '1', '--n-max', '7', '--restarts', '1', '--steps', '5']],
    ['conjecture199/hunt_conj199_v3.js', ['--seed', '1', '--n-max', '8', '--restarts', '1', '--steps', '5']],
    ['conjecture199/hunt_conj199_tree4.js', ['--seed', '1', '--n-max', '8', '--trials', '1', '--steps', '3']],
    ['conjecture199/hunt_conj199_alpha.js', ['--seed', '1', '--trials', '1', '--k-max', '2', '--m-max', '4']],
  ];
  for (const [f, args] of runs) {
    const res = run(f, args, 60000);
    assert(res.status === 0 || res.status === 2, f + ' bounded run exit ' + res.status + ' ' + tail(res.stderr));
  }
  for (const f of ['hunt_conj199_targeted.js', 'hunt_conj199_v3.js']) {
    const src = fs.readFileSync(path.join(C199, f), 'utf8');
    assert(src.includes('process.exitCode = counterexamples.length ? 2 : 0'), f + ' missing exit-2-on-hit / exit-0-otherwise logic');
  }
  return files.length + ' files syntax-clean; 4 bounded runs exited 0/2';
});

check('test_lemma_M_gen: r=4..6 survivor counts', () => {
  const res = run('conjecture84/test_lemma_M_gen.js', [], 120000);
  assert(res.status === 0, 'exit ' + res.status + ' ' + tail(res.stderr || res.stdout));
  const counts = [...res.stdout.matchAll(/SURVIVING PATTERNS \((\d+)\)/g)].map(m => Number(m[1]));
  assert(counts.length === 3, 'expected 3 sections (r=4,5,6), got ' + counts.length);
  assert(counts[0] === 3 && counts[1] === 4 && counts[2] === 6,
    'counts expected [3,4,6], got [' + counts.join(',') + ']');
  assert(/match\s*:\s*true/.test(res.stdout), 'r=4 validation against E1/E2/E3 did not match');
  return 'r=4:3, r=5:4, r=6:6 survivors; r=4 E1/E2/E3 validation true';
});

check('tracked .md reports unchanged by this run', () => {
  const after = mdSnapshot();
  const names = new Set([...Object.keys(mdBefore), ...Object.keys(after)]);
  const changed = [];
  for (const f of names) if (mdBefore[f] !== after[f]) changed.push(f);
  assert(!changed.length, 'changed: ' + changed.join(', '));
  return names.size + ' report files unchanged';
});

// ---------------------------------------------------------------- summary
const failed = results.filter(r => !r.ok);
const totalMs = results.reduce((s, r) => s + r.ms, 0);
console.log('');
console.log('run_checks: ' + (results.length - failed.length) + ' passed, ' + failed.length + ' failed (' + totalMs + ' ms)');
if (failed.length) for (const f of failed) console.log('  FAILED ' + f.name + ' :: ' + f.detail);
process.exitCode = failed.length ? 1 : 0;
