# MagicResearch: a partial result on 3 × 3 magic squares of squares

`MagicSquares.exists_magic_square_squares` asks whether there is a 3 × 3 magic
square whose nine entries are pairwise distinct positive perfect squares.
**The problem is open. Nothing in this repository solves it.**
([Left to Solve problem page](https://lefttosolve.com/p/MagicSquares.exists_magic_square_squares) ·
[upstream Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/MagicSquares.lean))

This repository proves, in Lean 4 core without Mathlib, the center identity,
the exact mod-11 residue locus of one Gaussian index class (`I0:0000/0101/0110`),
an obstruction for that class when the factor norms are `5, 61, r`, and a
compatible 11-adic tower of local solutions for the same class. It does not
prove that any magic square of squares belongs to that class, it says nothing
about the other index classes, and it constructs no global solution.

The citable note, with exact statements, statuses, audit verdicts and prior
work, is [`docs/PARTIAL_RESULT.md`](docs/PARTIAL_RESULT.md). Module-level
detail is in [`docs/core.md`](docs/core.md), [`docs/obstruction.md`](docs/obstruction.md)
and [`docs/tower.md`](docs/tower.md); the audits are
[`docs/audit/obstruction.md`](docs/audit/obstruction.md) and
[`docs/audit/tower.md`](docs/audit/tower.md) (both: *sound with limits*).

## Theorems

| Theorem | File | Meaning |
| --- | --- | --- |
| `MagicResearch.center_and_opposite_pairs` | `MagicResearch/Center.lean` | In a natural-valued 3 × 3 grid with all eight line sums `t`, `t = 3·center` and each of the four pairs opposite across the center sums to `2·center`. |
| `MagicResearch.Residue11.residue_locus` | `MagicResearch/Residue11.lean` | For norm-one Gaussian residues `p, q, r` mod 11, the signed I0 edge relations hold iff each of `p, q, r` lies in `{±1, ±i}`. |
| `MagicResearch.IntegralColumns.class_columns_mod11` | `MagicResearch/IntegralColumns.lean` | A magic grid with integral I0 class data (`InClassI0`) and center `e²`, `11 ∤ e`, forces the signed column relations mod 11 in one of the two edge orders. |
| `MagicResearch.I0Obstruction.class_forces_mu4` | `MagicResearch/I0Obstruction.lean` | Under the same hypotheses, every Gaussian factor `a + bi` satisfies `11 ∣ ab(a² − b²)`. |
| `MagicResearch.I0Obstruction.no_grid_1525r` | `MagicResearch/I0Obstruction.lean` | No magic grid has I0 class data with factor norms `5, 61, r`, `11 ∤ r`, and center `(1525·r)²`. |
| `MagicResearch.I0Tower.exists_i0_tower` | `MagicResearch/I0Tower.lean` | From the seed `(1,77,1,22,1,44)` there is a compatible sequence of solutions of the I0 norm-one system modulo `11^(n+2)` for every `n`, with every column value of 11-adic valuation exactly 1 and the values distinct up to sign mod 121. |
| `MagicResearch.Certificate1331.witness` | `MagicResearch/Certificate1331.lean` | The triple `((1090,22),(1090,22),(122,1243))` is a norm-one solution of the coupled I0 equations mod 1331 with column values `(88,1111,1023,132)`, each of valuation exactly 1. |
| `MagicResearch.Grid.hasMagicSum` | `MagicResearch/GridBridge.lean` (Mathlib) | The upstream conjecture's conjunction (`Grid m t`) implies this repository's `HasMagicSum m t`. |
| `MagicResearch.exists_grid_iff_upstream` | `MagicResearch/GridBridge.lean` (Mathlib) | `∃ m t, Grid m t` is, by `Iff.rfl`, the body of the upstream existential statement. |

The first seven are compiled with warnings as errors and kernel-replayed with
`leanchecker --fresh` on Lean 4.36.0; each depends only on a subset of
`propext`, `Classical.choice`, `Quot.sound`. `GridBridge.lean` imports Mathlib.
It was compiled on Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
and is **not** rechecked by the commands below, so the link from these results
to the upstream predicate through `Grid.hasMagicSum` is stated, not compiled here.

## Verifying the core modules from a clean checkout

Requirements: Linux x86-64, `curl`, `sha256sum`, `tar` with zstd support.
No Lake, no Mathlib, no network beyond the toolchain download. Run from the
repository root; all build output goes under `test/scratch/`.

```sh
# 1. Fetch and pin Lean 4.36.0 (lean-4.36.0-linux).
mkdir -p test/scratch/toolchain test/scratch/tmp
curl -fL -o test/scratch/lean-4.36.0-linux.tar.zst \
  https://github.com/Identity-md/lean-bundles/releases/download/pequalnp-e125f04d0dc6/lean-4.36.0-linux.tar.zst
echo '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  test/scratch/lean-4.36.0-linux.tar.zst' | sha256sum -c -
tar --zstd -xf test/scratch/lean-4.36.0-linux.tar.zst -C test/scratch/toolchain

# 2. Compile every core module with warnings as errors.
export TMPDIR="$PWD/test/scratch/tmp"
export PATH="$(dirname "$(find "$PWD/test/scratch/toolchain" -path '*/bin/lean' -type f | head -n1)"):$PATH"
P=MagicResearch; B="$PWD/test/scratch/build"
mkdir -p "$B/$P/Linear" "$B/$P/Audit"; export LEAN_PATH="$B"
lean --version   # Lean (version 4.36.0, ..., commit 611c117bfaf7...)
: > "$B/l"
for m in Center Residue11 IntegralColumns GaussianDirections Certificate1331 Audit/Core \
         I0Obstruction Audit/Obstruction \
         DigitTower Linear/Polynomial Linear/Gaussian I0Linear I0Tower Audit/Tower; do
  lean -DwarningAsError=true -o "$B/$P/$m.olean" "$P/$m.lean" >>"$B/l" || exit 1
done

# 3. Replay all declarations in the kernel (each takes minutes).
for a in Core Obstruction Tower; do leanchecker --fresh "$P.Audit.$a" || exit 1; done

# 4. Every printed axiom list uses only propext, Classical.choice, Quot.sound.
! tr -d '\n' <"$B/l" | grep -oE 'axioms: \[[^]]*\]' |
  grep -vqE '\[(propext|Classical.choice|Quot.sound|,| )+\]' && echo AXIOMS-OK
grep -E "(center_and_opposite_pairs|residue_locus|class_columns_mod11|class_forces_mu4|no_grid_1525r|exists_i0_tower|witness)' " "$B/l"
```

`leanchecker` needs `lean` on `PATH`, which step 2 provides. On the run
recorded in `docs/PARTIAL_RESULT.md`, compilation took about 90 s in total
(Residue11 48 s), and the three replays took 164 s, 174 s and 92 s. Delete
`test/scratch/` afterwards; nothing in it belongs to the repository.

`MagicResearch/GridBridge.lean` is not part of this check. It needs Lean
4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; see
`tools/magic-replay/README.md` for the replay tooling used for that module.
