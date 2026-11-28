# magic-replay

Pinned, offline-replayable build of modules in this checkout against the
standard Lean 4.33.1 Linux release and the selected Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474` cache closure: the 839 modules
that `Mathlib.Algebra.BigOperators.Fin` and `Mathlib.Algebra.Group.Even` need,
transitively.

Files:

- `replay.py`: the tool (Python 3.8+, standard library only).
- `archives.tsv`: the receipt. It has 839 rows of `module<TAB>URL<TAB>bytes<TAB>sha256`,
  sorted, LF-terminated, 149721 bytes, SHA256
  `0946208ddd39a20ecff44d551ef72bfff36bd5046e2386d6f21a3b93217b9cb5`.
  I regenerated it byte for byte with the published `Select.lean`/`download.py`
  recipe (report `9336882d…a06758`). All rows point at `mathlib4-master`, and the
  archives total 68,585,420 bytes.

## Contract

```sh
python3 tools/magic-replay/replay.py prepare DIR
```
Online. Writes `DIR/lean-4.33.1-linux.tar.zst` (570405234 bytes, SHA256
`890afd18…aecaf235`), `DIR/archives.tsv` (copied from here after its digest is checked) and
`DIR/ltar/<cachekey>.ltar` for each row. Every file is checked for size and SHA256.
Files that are already valid are kept, so prepare can be re-run safely.

```sh
python3 tools/magic-replay/replay.py check DIR Module... \
    [--scratch EMPTY_DIR] [--keep-scratch] [--axioms DECL]...
```
Offline: it uses no network. DIR is read-only input, and any extra entries in it
(e.g. a published `compiled/` build folder) are ignored. Steps:

1. Verifies the receipt digest, row count and sort order, the release size and SHA256,
   and every listed archive's size and SHA256.
2. Extracts the release and the 839 archives (`leantar -x`) into scratch, which is a
   new temporary directory unless `--scratch` is given. Scratch must be outside DIR.
3. Resolves the named modules and their local transitive imports, meaning imports whose
   `.lean` file exists in this checkout. It compiles them in dependency order with
   `lean -DwarningAsError=true`, writing the oleans only to scratch.
4. Runs `leanchecker --verbose Module...`, and `#print axioms DECL` for each `--axioms`.

Any failure exits 1 with `[replay] FAIL: …`. Success prints `[replay] check: PASS`.

Extracting the `.tar.zst` release needs one of these: the `zstd` program, Python ≥ 3.14
(`compression.zstd`), or the `zstandard` module on `PYTHONPATH`.

## Example

```sh
python3 tools/magic-replay/replay.py prepare /data/magic
python3 tools/magic-replay/replay.py check /data/magic MagicResearch.Center \
  --axioms MagicResearch.HasMagicSum --axioms MagicResearch.center_and_opposite_pairs
```
Expected: `replaying MagicResearch.Center`, then `[propext]` and `[propext, Quot.sound]`,
then `check: PASS`.
