# Central-entry lemma for 3 × 3 magic squares

In `MagicResearch.Center`, the theorem
`MagicResearch.center_and_opposite_pairs` takes a grid
`m : Fin 3 → Fin 3 → Nat` and a proof of `MagicResearch.HasMagicSum m t`.
The hypothesis lists all three rows, all three columns, and both diagonals
as explicit sums equal to `t`. With `c = m 1 1`, the conclusion gives
`t = c + c + c` and the sum `c + c` for each of the four pairs of cells
opposite across the center.

The middle column and both diagonals together count each entry in the two
outer rows once and the center three times. The three line sums total
`t + t + t`, and the outer rows total `t + t`. Cancelling the outer-row
total gives `t = c + c + c`. On each line through the center, cancelling
one copy of `c` then gives the sum of its opposite pair. Lean's bundled
`omega` tactic checks these additive identities.

## Connection to the open problem

`MagicSquares.exists_magic_square_squares` asks for a grid with these line
sums whose nine entries are pairwise distinct positive perfect squares.
A Mathlib wrapper can import `MagicResearch.Center`, specialize the
conjecture's row and column hypotheses at each index, and expand each
`Fin 3` sum with `Fin.sum_univ_three` to construct `HasMagicSum`. The
diagonal hypotheses already have the required shape. In any such witness,
the four opposite pairs together with the center would give four
three-term arithmetic progressions of distinct squares sharing the
same middle square. The existence question is listed as open.
[Left to Solve problem statement](https://lefttosolve.com/p/MagicSquares.exists_magic_square_squares) ·
[Upstream Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/MagicSquares.lean)

Bremner studied families of partially square grids using elliptic curves.
Rome and Yamagishi prove existence for orders at least four and describe
order three as an open case.
[Bremner, *On squares of squares*](https://doi.org/10.4064/aa-88-3-289-297) ·
[Rome and Yamagishi, *On the existence of magic squares of powers*](https://research-explorer.ista.ac.at/download/20423/20463/2025_ResearchNumberTheory_Rome.pdf)

## Verification

Run from the project root with the pinned Lean 4.33.1 toolchain already
installed. Lake can build offline because the package list is empty.

```sh
lean --version
lake build
lake env lean --stdin <<'LEAN'
import MagicResearch

#print axioms MagicResearch.HasMagicSum
#print axioms MagicResearch.center_and_opposite_pairs
LEAN
```

Lean reports `[propext]` for `HasMagicSum` and `[propext, Quot.sound]`
for `center_and_opposite_pairs`.

Replay the compiled module's declarations with the bundled kernel checker.

```sh
lake env leanchecker -v MagicResearch.Center
```
