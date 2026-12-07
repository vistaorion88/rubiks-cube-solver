# Rubik's Cube solver — two-phase, budgeted by nodes

A solver for the 3x3x3 Rubik's Cube, written for make.fun's
"Build the best Rubik's Cube solver, 6 December 2026" bounty. It reads a set of
scrambled cubes (`/input/<id>/cube.txt`, the 54-letter facelet string in
Kociemba's U R F D L B order) and writes a solution for each
(`/output/<id>/solution.txt`) in the half-turn metric.

## How it works

The solver is an implementation of Herbert Kociemba's two-phase method, written
from the algorithm's published mathematics:

- **Phase 1** brings the cube into the subgroup G1 = <U, D, R2, F2, L2, B2>:
  all corner and edge orientations solved and the four middle-slice edges in
  the slice. It searches with IDA* over the twist, flip and slice coordinates,
  pruned by exact breadth-first distance tables for the (twist, slice) and
  (flip, slice) coordinate pairs.
- **Phase 2** solves inside G1 with IDA* over the corner permutation, the U/D
  edge permutation and the slice-edge permutation, pruned by exact distance
  tables for the (corners, slice-order) and (edges, slice-order) pairs, trying
  children in heuristic order.
- **Joining the phases:** one attempt per phase-1 length near the cube's G1
  distance, keeping the shortest join; then a targeted descent tries to re-join
  one to three moves under the incumbent. A post-pass cuts any loop out of the
  move sequence (a repeated cubie state means the moves between cancel) and
  merges neighbouring turns of one face.

Everything is budgeted in **search nodes, never in time**: the program reads no
clock and uses no randomness, so two runs on the same set write byte-identical
answers. The node budget is shared across the set with rollover, so easy cubes
leave their nodes to the hard ones. All pruning tables are rebuilt from the
move tables at startup by breadth-first search; everything the program runs is
in `main.ts`.

On the kit's practice set it scores **649,939 of 1,000,000** (house baseline
two-phase 1.0.0: 585,405), answering all 10 instances in about 15 seconds of
the 60-second wall.

## Running it

```
node main.ts            # reads /input, writes /output
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Node 22, no dependencies.
