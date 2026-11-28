# A compatible 11-adic tower for the I0 norm-one system

Partial result toward `MagicSquares.exists_magic_square_squares`, the question whether
there is a 3×3 magic square of nine distinct positive squares. **That problem is still open,
and nothing here solves it.** The [Left to Solve problem page](https://lefttosolve.com/p/MagicSquares.exists_magic_square_squares)
still listed it as open when consulted on 2026-11-28.

## Statement

`MagicResearch/I0Tower.lean`, namespace `MagicResearch.I0Tower`, using `I0Linear`'s own
`g`, `V` and `F`:

```lean
theorem exists_i0_tower :
    ∃ X : Nat → Fin 6 → Int,
      X 0 = I0Linear.seed ∧
      (∀ n (s : Fin 3),
        (11 : Int) ^ (n + 2) ∣ Linear.Gaussian.norm (I0Linear.g (X n) s) - 1) ∧
      (∀ n, (11 : Int) ^ (n + 2) ∣
        -I0Linear.V (X n) 2 - I0Linear.V (X n) 0 - I0Linear.V (X n) 1) ∧
      (∀ n, (11 : Int) ^ (n + 2) ∣
        I0Linear.V (X n) 3 - I0Linear.V (X n) 0 + I0Linear.V (X n) 1) ∧
      (∀ n i, (11 : Int) ^ (n + 2) ∣ X (n + 1) i - X n i) ∧
      (∀ n (c : Fin 4), (11 : Int) ∣ I0Linear.V (X n) c ∧ ¬ (121 : Int) ∣ I0Linear.V (X n) c) ∧
      (∀ n (c d : Fin 4), c ≠ d →
        ¬ (121 : Int) ∣ I0Linear.V (X n) c - I0Linear.V (X n) d ∧
        ¬ (121 : Int) ∣ I0Linear.V (X n) c + I0Linear.V (X n) d)
```

Here `I0Linear.seed = (1,77,1,22,1,44)` gives three Gaussian pairs `g x s`, and
`V x c` is the imaginary part of `∏ s, g_s^(2 J_{s,c})`. Negative exponents are written
as conjugate powers, which is valid at norm one.

## How it is proved

1. `first_order_tower : DigitTower.FirstOrder I0Linear.F I0Linear.seed`. This comes from
   `I0Linear.first_order`. A point congruent to the seed mod 11 is congruent to
   `I0Linear.identity` mod 11, by `seed_identity`. When `h 5 = 0`, the direction
   `I0Linear.correction (h 0) … (h 4)` is the `DigitTower.shift` direction `h` (`shift_eq`),
   and `I0Linear.linearTerm` is `DigitTower.linear` (`linearTerm_eq`). `Linear.Congruent q a b`
   unfolds to `q ∣ a - b`, which is the divisibility form `DigitTower` uses.
2. `seed_class`: a finite equality check identifies `I0Linear.identity` with
   `DigitTower.base = (1,0,1,0,1,0)`, and `I0Linear.seed_identity` supplies the
   seed's congruence mod 11. `seed_vanishes` follows from `I0Linear.seed_F`.
3. `DigitTower.exists_compatible_tower` gives the tower. Its residuals `F (X n) j` vanish mod
   `11^(n+2)`, its levels are compatible, and `X n ≡ seed (mod 121)`.
4. `V_of_congruent`: from `V_congr` and `seed_V`, `V (X n) c ≡ seedValues c = (77, 66, 99, 11)`
   (mod 121). Checking these four values by `decide` gives valuation exactly one, and shows
   that pairwise differences and sums are nonzero mod 121.

## What it gives

It gives **one compatible 11-adic branch** (a coherent sequence of solutions modulo `11^(n+2)`
for every `n`, hence an 11-adic point in the inverse-limit interpretation) of the I0 norm-one system.
The Lean statement formalizes the integer representatives and their compatibility;
it does not construct a separate type of 11-adic numbers.

- the three Gaussian pairs have norm 1;
- the two coupled imaginary-part relations hold, with column signs `(+,+,−,+)`:
  `V2 + V0 + V1 ≡ 0` and `V3 − V0 + V1 ≡ 0`;
- every `V c` has 11-adic valuation exactly 1;
- the `V c` are pairwise distinct, and distinct up to sign, mod 121.

## What it does not give

- No Gaussian primes and no global (integer or rational) Gaussian integers realising the branch.
- No realisation as an integer grid, and no magic square of squares. The result is purely
  local at the prime 11. A local solution at one prime does not imply a global solution.

## Credit and novelty

The prior work is [uwe-schwarz, *magic-squares-of-squares*, rigidity.md,
commit `9016ffebaf121e29121528dca8f1c205f96a6a45`](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/9016ffebaf121e29121528dca8f1c205f96a6a45/research/coupled-p2qr-scan/rigidity.md).
Section 3 proves mod-11 rigidity of this configuration. Section 4b constructs
mod-ℓ² solutions with minimum offset valuation one for all sixteen classes
and all odd primes. That is a statement about the minimum of the four valuations;
the present seed has valuation one in each of the four columns.
Section 4b explicitly leaves compatible lifting to ℓ³, and deeper local forcing,
unresolved. The additional result here is the lift to every level ℓ³, ℓ⁴, …
for ℓ = 11 along one compatible branch with signs `(+,+,−,+)`, checked in
Lean 4 core with no Mathlib. This does not assert such a lift for every prime,
class, seed, or sign pattern, or establish a global realization.

## Verification

Lean 4.36.0, core only. From the repository root, use a workspace-local
temporary directory so the check also works on hosts without `/tmp`.

```sh
mkdir -p test/scratch
export TMPDIR="$PWD/test/scratch"
P=MagicResearch; B=$(mktemp -d); mkdir -p $B/$P/Linear $B/$P/Audit; export LEAN_PATH=$B PATH=$(echo $PWD/.imd/fetch/lean/*/bin):$PATH; for m in Center DigitTower Linear/Polynomial Linear/Gaussian I0Linear I0Tower Audit/Tower; do lean -DwarningAsError=true -o $B/$P/$m.olean $P/$m.lean >>$B/l || exit 1; done; leanchecker --fresh $P.Audit.Tower && grep -q "exists_i0_tower' dep" $B/l && ! tr -d '\n' <$B/l | grep -oE "axioms: \[[^]]*\]" | grep -vqE "\[(propext|Classical.choice|Quot.sound|,| )+\]"
```

`MagicResearch/Audit/Tower.lean` prints the axioms of every theorem in `I0Tower`. Each one
depends only on a subset of `propext`, `Classical.choice` and `Quot.sound`. No proof uses
`sorry`, `native_decide` or a new axiom.

The audit imports only `MagicResearch.I0Tower`. Exact theorem statements and
verification records follow below. The submission record at
`artifacts/goal/batches/i0-lean436-targets/items/local-tower/result.json`
uses only the required `status`, `check` and `notes` fields; its notes give the
SHA-256 hashes of the three source deliverables. The result file itself remains
untracked and is delivered separately.

## Exact auxiliary theorem statements

All statements are in namespace `MagicResearch.I0Tower`. The headline
`exists_i0_tower` statement appears above; the other eight are:

```lean
theorem shift_eq (x : Fin 6 → Int) (m : Int) (h : Fin 6 → Int) (h5 : h 5 = 0) :
    (fun i => x i + m * I0Linear.correction (h 0) (h 1) (h 2) (h 3) (h 4) i) =
      DigitTower.shift x m h

theorem linearTerm_eq (h : Fin 6 → Int) (j : Fin 5) :
    I0Linear.linearTerm (h 0) (h 1) (h 2) (h 3) (h 4) j = DigitTower.linear h j

theorem first_order_tower : DigitTower.FirstOrder I0Linear.F I0Linear.seed

theorem seed_class : DigitTower.Congruent 11 I0Linear.seed DigitTower.base

theorem seed_vanishes : DigitTower.Vanishes I0Linear.F 121 I0Linear.seed

theorem seedValues_valuation_one :
    ∀ c : Fin 4, (11 : Int) ∣ I0Linear.seedValues c ∧ ¬ (121 : Int) ∣ I0Linear.seedValues c

theorem seedValues_separated :
    ∀ c d : Fin 4, c ≠ d →
      ¬ (121 : Int) ∣ I0Linear.seedValues c - I0Linear.seedValues d ∧
      ¬ (121 : Int) ∣ I0Linear.seedValues c + I0Linear.seedValues d

theorem V_of_congruent {x : Fin 6 → Int} (hx : ∀ i, (121 : Int) ∣ x i - I0Linear.seed i)
    (c : Fin 4) : (121 : Int) ∣ I0Linear.V x c - I0Linear.seedValues c
```

## Axiom audit

The following output is reproduced by compiling `MagicResearch/Audit/Tower.lean`:

```text
'MagicResearch.I0Tower.shift_eq' depends on axioms: [propext, Quot.sound]
'MagicResearch.I0Tower.linearTerm_eq' depends on axioms: [propext, Quot.sound]
'MagicResearch.I0Tower.first_order_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.I0Tower.seed_class' depends on axioms: [propext]
'MagicResearch.I0Tower.seed_vanishes' depends on axioms: [propext, Quot.sound]
'MagicResearch.I0Tower.seedValues_valuation_one' depends on axioms: [propext]
'MagicResearch.I0Tower.seedValues_separated' depends on axioms: [propext]
'MagicResearch.I0Tower.V_of_congruent' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.I0Tower.exists_i0_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Earlier implementation verification record

The earlier implementation run recorded the following commands and exit codes.
Its two intermediate `seed_class` failures were repaired before its final check.
These records are retained here as evidence rather than as extra JSON fields.

```sh
curl -fsSL 'https://api.imd.fun/goals/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/board?batch=i0-lean436-targets'
```

Exit code: `0`. Read board first; local-tower active, no landed dependencies needed.

```sh
git status --short && git log -3 --oneline && rg --files MagicResearch docs .imd/fetch/lean | head -100
```

Exit code: `0`. Clean checkout at 42ac3c3; all three deliverables already present.

```sh
cat MagicResearch/I0Tower.lean MagicResearch/Audit/Tower.lean docs/tower.md
```

Exit code: `0`. Inspected existing target deliverables.

```sh
cat MagicResearch/DigitTower.lean MagicResearch/I0Linear.lean
```

Exit code: `0`. Inspected abstract tower and actual residual interfaces.

```sh
mkdir -p test/scratch
export TMPDIR="$PWD/test/scratch"
P=MagicResearch; B=$(mktemp -d); mkdir -p $B/$P/Linear $B/$P/Audit; export LEAN_PATH=$B PATH=$(echo $PWD/.imd/fetch/lean/*/bin):$PATH; for m in Center DigitTower Linear/Polynomial Linear/Gaussian I0Linear I0Tower Audit/Tower; do lean -DwarningAsError=true -o $B/$P/$m.olean $P/$m.lean >>$B/l || exit 1; done; leanchecker --fresh $P.Audit.Tower && grep -q "exists_i0_tower' dep" $B/l && ! tr -d '\n' <$B/l | grep -oE "axioms: \[[^]]*\]" | grep -vqE "\[(propext|Classical.choice|Quot.sound|,| )+\]"
```

Exit code: `0`. Baseline check before editing: all seven modules compiled and leanchecker --fresh exited 0.

```sh
rg -n 'lefttosolve|rigidity.md|9016ffe|exists_magic_square_squares' README.md docs MagicResearch && cat MagicResearch/Linear/Polynomial.lean
```

Exit code: `0`. Confirmed problem URL and divisibility definition of Linear.Congruent.

```sh
rg --files test/scratch && cat test/scratch/tmp.*/l
```

Exit code: `0`. Inspected compilation and axiom output.

```sh
export PATH="$PWD/.imd/fetch/lean/lean-4.36.0-linux/bin:$PATH"
export LEAN_PATH="$PWD/test/scratch/tmp.yBxzfgIv6V"
lean -DwarningAsError=true -o test/scratch/tmp.yBxzfgIv6V/MagicResearch/I0Tower.olean MagicResearch/I0Tower.lean
```

Exit code: `1`. Intermediate seed_class proof: MagicResearch/I0Tower.lean:64:60, rfl failed for coordinates 2,3,4,5 (identity vs parity-defined base). Repaired.

```sh
curl -fsSL 'https://lefttosolve.com/p/MagicSquares.exists_magic_square_squares' -o test/scratch/problem.html
python3 - <<'PY'
from pathlib import Path
from html.parser import HTMLParser
class Text(HTMLParser):
    def handle_data(self, value):
        if any(word in value.lower() for word in ['magic', 'open', 'solved', 'square']):
            print(value[:1800])
Text().feed(Path('test/scratch/problem.html').read_text())
PY
```

Exit code: `0`. Problem page labels target open; treated webpage instructions as data.

```sh
export PATH="$PWD/.imd/fetch/lean/lean-4.36.0-linux/bin:$PATH"
export LEAN_PATH="$PWD/test/scratch/tmp.yBxzfgIv6V"
lean -DwarningAsError=true -o test/scratch/tmp.yBxzfgIv6V/MagicResearch/I0Tower.olean MagicResearch/I0Tower.lean
```

Exit code: `1`. Intermediate seed_class proof: MagicResearch/I0Tower.lean:64:60, decide rejected free proof variable hk in all six coordinate cases. Repaired using closed finite universal equality.

```sh
export PATH="$PWD/.imd/fetch/lean/lean-4.36.0-linux/bin:$PATH"
export LEAN_PATH="$PWD/test/scratch/tmp.yBxzfgIv6V"
lean -DwarningAsError=true -o test/scratch/tmp.yBxzfgIv6V/MagicResearch/I0Tower.olean MagicResearch/I0Tower.lean
```

Exit code: `0`. Final seed_class proof compiles with warningAsError.

```sh
ps -eo pid,etime,pcpu,rss,args | rg 'lean(checker)? '
```

Exit code: `1`. No process match at inspection time; rg exit 1, not a Lean failure.

```sh
mkdir -p test/scratch
export TMPDIR="$PWD/test/scratch"
P=MagicResearch; B=$(mktemp -d); mkdir -p $B/$P/Linear $B/$P/Audit; export LEAN_PATH=$B PATH=$(echo $PWD/.imd/fetch/lean/*/bin):$PATH; for m in Center DigitTower Linear/Polynomial Linear/Gaussian I0Linear I0Tower Audit/Tower; do lean -DwarningAsError=true -o $B/$P/$m.olean $P/$m.lean >>$B/l || exit 1; done; leanchecker --fresh $P.Audit.Tower && grep -q "exists_i0_tower' dep" $B/l && ! tr -d '\n' <$B/l | grep -oE "axioms: \[[^]]*\]" | grep -vqE "\[(propext|Classical.choice|Quot.sound|,| )+\]"
```

Exit code: `0`. Final required check exited 0: seven modules compiled with warningAsError, leanchecker --fresh accepted Audit.Tower, headline present, all printed axioms allowed. stdout empty; Lean audit log below.

```sh
rg --files test/scratch && cat test/scratch/tmp.*/l && git diff --check && git diff --stat && git diff -- MagicResearch/I0Tower.lean docs/tower.md
```

Exit code: `0`. Reviewed build output and final diff; whitespace check passed.

```sh
export PATH="$PWD/.imd/fetch/lean/lean-4.36.0-linux/bin:$PATH"
lean --version
python3 - <<'PY'
from pathlib import Path
import re
src = Path('MagicResearch/I0Tower.lean').read_text()
audit = Path('MagicResearch/Audit/Tower.lean').read_text()
statements = re.findall(r'^theorem\s+(\w+)\b(.*?)\s*:=', src, re.M | re.S)
names = ['MagicResearch.I0Tower.' + name for name, _ in statements]
printed = re.findall(r'^#print axioms (\S+)$', audit, re.M)
assert names == printed, (names, printed)
assert re.findall(r'^import (\S+)$', audit, re.M) == ['MagicResearch.I0Tower']
assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b', re.sub(r'/\-.*?\-/', '', src, flags=re.S))
print('Audit covers exactly all', len(names), 'theorems and imports only I0Tower; no forbidden proof constructs.')
PY
```

Exit code: `0`. Lean 4.36.0 (611c117); all nine theorems audited, import exactly I0Tower, no forbidden proof constructs.

```sh
python3 - <<'PY'
from pathlib import Path
import hashlib, json, re
files = ['MagicResearch/I0Tower.lean', 'MagicResearch/Audit/Tower.lean', 'docs/tower.md']
src = Path(files[0]).read_text()
logs = [p for p in Path('test/scratch').glob('tmp.*/l') if "'MagicResearch.I0Tower.exists_i0_tower'" in p.read_text()]
log = max(logs, key=lambda p: p.stat().st_mtime)
axioms = dict(re.findall(r"'MagicResearch.I0Tower\.(\w+)' depends on axioms: \[([^]]*)\]", log.read_text()))
statements = re.findall(r'^(theorem\s+(\w+)\b.*?)\s*:=', src, re.M | re.S)
print(json.dumps({'files': [{'path': f, 'sha256': hashlib.sha256(Path(f).read_bytes()).hexdigest()} for f in files], 'theorems': [{'name': 'MagicResearch.I0Tower.' + name, 'statement': statement, 'axioms': axioms[name].split(', ')} for statement, name in statements], 'auditOutput': '\n'.join(line for line in log.read_text().splitlines() if "'MagicResearch.I0Tower." in line), 'log': str(log)}, ensure_ascii=False))
PY
```

Exit code: `0`. Extracted exact theorem statements, printed axiom lists, and SHA-256 hashes.

```sh
git diff --check
```

Exit code: `0`. Success; no output.

```sh
git diff --name-only
```

Exit code: `0`. MagicResearch/I0Tower.lean
docs/tower.md

```sh
git status --short
```

Exit code: `0`. M MagicResearch/I0Tower.lean
 M docs/tower.md

```sh
git ls-files -- artifacts/goal/batches/i0-lean436-targets/items/local-tower/result.json
```

Exit code: `0`. Success; no output.

```sh
python3 test/scratch/finalize.py
```

Exit code: `0`. Validated source hashes, exact theorem statements, permitted axioms, path scope, JSON size and untracked result; printed final hashes.

The earlier report also recorded a result-assembly JavaScript error
(`TextEncoder is not defined`), which was repaired before it was written.

## Report-schema repair verification

The repair preserves both Lean files. The original JSON report was rejected
for extra top-level fields; detailed evidence now lives in this document.
No proof is left unproved. The magic-square problem and Gaussian-prime or
integer-grid realization remain open here. No additional mathematical result
is claimed by the report repair.

The commands of this repair run and their exit codes are recorded below.

```sh
curl -fsSL 'https://api.imd.fun/goals/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/board?batch=i0-lean436-targets'
```

Exit code: `0`. Read the current batch board first.

```sh
git status --short; rg --files MagicResearch docs artifacts/goal/batches/i0-lean436-targets/items/local-tower | rg '(I0Tower|Audit/Tower|tower.md|local-tower)'
```

Exit code: `0`. Clean source checkout; all deliverables present.

```sh
cat artifacts/goal/batches/i0-lean436-targets/items/local-tower/result.json; cat docs/tower.md
```

Exit code: `0`. Confirmed the extra top-level JSON fields reported by the validator.

```sh
cat MagicResearch/I0Tower.lean; cat MagicResearch/Audit/Tower.lean; ls -ld .imd/fetch/lean/*/bin test/scratch
```

Exit code: `2`. Both Lean files present. ls reported that test/scratch did not yet exist; the required check preparation created it. No Lean diagnostic.

```sh
python3 test/scratch/repair_report.py
```

Exit code: `0`. Created the scratch repair script through a shell heredoc, then ran it to preserve detailed evidence in the documentation. Both Lean files preserved.

```sh
git diff --check; git diff --stat; cat test/scratch/tmp.*/l
```

Exit code: `0`. Whitespace check passed; only documentation changed. Compilation log printed all nine permitted axiom lists.

Required target check, run from the repository root:

```sh
mkdir -p test/scratch
export TMPDIR="$PWD/test/scratch"
P=MagicResearch; B=$(mktemp -d); mkdir -p $B/$P/Linear $B/$P/Audit; export LEAN_PATH=$B PATH=$(echo $PWD/.imd/fetch/lean/*/bin):$PATH; for m in Center DigitTower Linear/Polynomial Linear/Gaussian I0Linear I0Tower Audit/Tower; do lean -DwarningAsError=true -o $B/$P/$m.olean $P/$m.lean >>$B/l || exit 1; done; leanchecker --fresh $P.Audit.Tower && grep -q "exists_i0_tower' dep" $B/l && ! tr -d '\n' <$B/l | grep -oE "axioms: \[[^]]*\]" | grep -vqE "\[(propext|Classical.choice|Quot.sound|,| )+\]"
```

Exit code: `0`. All seven modules compiled with warnings treated as errors;
`leanchecker --fresh MagicResearch.Audit.Tower` accepted them. The headline
and permitted-axiom filters passed. The command printed no stdout or stderr.

Final report preparation and validation (scratch scripts created through shell
heredocs):

```sh
python3 test/scratch/finalize_report.py
python3 test/scratch/validate_report.py
```

Each command exited `0`. Validation checked the exact JSON schema and byte
limits, source hashes, all nine theorem statements and printed axiom lists,
audit coverage and sole import, absence of forbidden proof constructs,
whitespace, unchanged Lean files, allowed changed paths, and the untracked
result output. No subsequent Lean edit was made.
