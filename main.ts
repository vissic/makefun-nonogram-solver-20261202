// make.fun nonogram-solver-01 entry.  Reads every /input/<id>/puzzle.txt and writes
// /output/<id>/solution.txt.  The solver combines exact finite-automaton line reasoning,
// loopy belief propagation, deterministic constructive search, and exact backtracking repair.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { readPuzzle, solveSmart, gridText } from './solver.mjs';

const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(inputDir).sort()) {
  const puzzle = readPuzzle(readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8'));
  let result;
  try {
    result = solveSmart(puzzle);
  } catch {
    result = { grid: new Int8Array(puzzle.width * puzzle.height) };
  }
  mkdirSync(join(outputDir, id), { recursive: true });
  writeFileSync(join(outputDir, id, 'solution.txt'), gridText(puzzle, result.grid));
}
