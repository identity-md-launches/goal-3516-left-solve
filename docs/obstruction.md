# A class-specific obstruction modulo 11

This is a partial result for the open problem of a 3×3 magic square of nine
**distinct positive integer squares** (`MagicSquares.exists_magic_square_squares`).
It does not solve that problem.

The theorem `class_forces_mu4` assumes exactly the hypotheses of
`IntegralColumns.class_columns_mod11`: a natural-number grid `m` with
`HasMagicSum m t`, Gaussian integer factors `π`, norms `p,q,r`, a center root
`e = p²qr` with `11 ∤ e`, center `(m 1 1 : Int) = e²`, and `InClassI0 m π`.
Writing `π s = ⟨a,b⟩`, it proves, for every `s : Fin 3`,

\[
  11 \mid ab(a^2-b^2).
\]

The theorem `no_grid_1525r` rules out such a grid in the same explicit class
when the factor norms are `5,61,r`, `11 ∤ r`, and the center is `(1525r)²`.
It quantifies over all integer `r` and every choice of Gaussian factors of
these norms, so no orientation or unit choice is silently fixed. In fact the
formal statement does not need positivity or distinctness of the cells.

## Proof and conventions

`IntegralColumns.sgnF true x = -x`, whereas `Residue11.sgn true = 1`.
The bridge uses `sgnF b x = Residue11.sgn (!b) * x`, including the exchange
of the two edge columns. The former module defines a general field inverse
as `N(x)^9 * conjugate(x)`; the latter uses conjugation for negative powers.
On norm one these are equal. Every `gq π s = π s / conjugate(π s)` has norm
one when its integral norm is not divisible by 11. The two local-index
matrices agree, hence their entire column functions `V` agree.

The integer column theorem consequently gives `Residue11.Signed`. The exact
`residue_locus` theorem then puts each of the three quotients in
`{(1,0),(10,0),(0,1),(0,10)}`. A kernel-checked table over the 121 coordinate
pairs proves that membership forces `ab(a²-b²) = 0` modulo 11. The
contrapositive of `toF_ne_zero` lifts this to integer divisibility.

Finally `1525 = 5²·61` and `1525 ≡ 7 (mod 11)`, so the center root is
invertible when `r` is. Applying `class_forces_mu4` to factor 0 contradicts
`GaussianDirections.norm_five_not_dvd`, which covers every integral
representation of 5, including all signs and coordinate orders.

## Scope and credit

Only the index class **I0:0000/0101/0110** is addressed, as given by the
explicit Gaussian factor data in `IntegralColumns.InClassI0`. Its matrix is

```
(-1, -2, -2, -2)
(-1,  1, -1,  1)
(-1,  1,  1, -1)
```

with block exponents `(2,1,1)`. The results do not prove that arbitrary magic
squares admit these data. Other classes, norms divisible by 11, and the
open existence problem are untouched. No primality hypothesis is needed
for the formal results, but no completeness of this factorization model
is asserted either.

Mod-11 rigidity of this class is prior work, not a discovery claimed here:
[uwe-schwarz, *magic-squares-of-squares*, `rigidity.md` §3, commit `9016ffe`](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/9016ffe/research/coupled-p2qr-scan/rigidity.md#3-the-small-prime-theorems).
That section states: “The criterion is exact: of the sixteen classes,
exactly the eight with `c_0 + c_1 in (2Z)^3` are rigid at `7`, and exactly the
one class `I0:0000/0101/0110` with `c_0 + c_1 = (-3, 0, 0) in (3Z)^3` is rigid
at `11` and at `13`.” The contribution here is the Lean composition from
explicit integral grid witnesses through the previously formalized exact
residue locus, and its norm-five specialization.

## Reproduction

Only prebuilt Lean 4.36.0 core is used. No Lake or Mathlib is required.
Build output is temporary. On a machine without `/tmp`, first set `TMPDIR`
to an existing scratch directory (locally `test/scratch/obstruction/tmp`).
Run from the repository root:

```sh
P=MagicResearch; B=$(mktemp -d); mkdir -p $B/$P/Audit; export LEAN_PATH=$B PATH=$(echo $PWD/.imd/fetch/lean/*/bin):$PATH; for m in Center Residue11 IntegralColumns GaussianDirections I0Obstruction Audit/Obstruction; do lean -DwarningAsError=true -o $B/$P/$m.olean $P/$m.lean >>$B/l || exit 1; done; leanchecker --fresh $P.Audit.Obstruction && grep -q "no_grid_1525r' dep" $B/l && ! tr -d '\n' <$B/l | grep -oE "axioms: \[[^]]*\]" | grep -vqE "\[(propext|Classical.choice|Quot.sound|,| )+\]"
```

`MagicResearch/Audit/Obstruction.lean` imports only the new module and prints
axioms for every theorem defined there. All finite tables use `decide
+kernel`; no unproved result, `sorry`, `admit`, `native_decide`, or new axiom
is introduced.

## Exact new theorem statements

All statements below are in `namespace MagicResearch.I0Obstruction` with
`open IntegralColumns`, following imports of `IntegralColumns`, `Residue11`,
and `GaussianDirections`.

```lean
theorem sign_bridge (b : Bool) (x : Fin 11) :
    sgnF b x = Residue11.sgn (!b) * x
```

```lean
theorem inv_eq_conj : ∀ a b : Fin 11, Residue11.norm (a, b) = 1 →
    G11.inv (a, b) = Residue11.conj (a, b)
```

```lean
theorem pow_bridge (x : G11) (n : Nat) : G11.pow x n = Residue11.npow x n
```

```lean
theorem zpow_bridge (x : G11) (j : Int) (hx : Residue11.norm x = 1) :
    G11.zpow x j = Residue11.zpow x j
```

```lean
theorem J_bridge : ∀ s c, IntegralColumns.J s c = Residue11.J s c
```

```lean
theorem quotient_norm_table : ∀ a b : Fin 11, G11.norm (a, b) ≠ 0 →
    Residue11.norm (G11.mul (a, b) (G11.inv (G11.conj (a, b)))) = 1
```

```lean
theorem gq_norm_one (π : Fin 3 → GInt) (s : Fin 3)
    (hn : ¬ (11 : Int) ∣ GInt.norm (π s)) : Residue11.norm (gq π s) = 1
```

```lean
theorem V_bridge (π : Fin 3 → GInt)
    (hn : ∀ s, Residue11.norm (gq π s) = 1) :
    IntegralColumns.V π = Residue11.V (gq π 0) (gq π 1) (gq π 2)
```

```lean
theorem factor_norm_not_dvd (π : Fin 3 → GInt) (p q r e : Int)
    (he : e = p ^ 2 * q * r) (h11 : ¬ (11 : Int) ∣ e)
    (hp : GInt.norm (π 0) = p) (hq : GInt.norm (π 1) = q)
    (hr : GInt.norm (π 2) = r) : ∀ s, ¬ (11 : Int) ∣ GInt.norm (π s)
```

```lean
theorem class_signed {m : Fin 3 → Fin 3 → Nat} {t : Nat} (h : HasMagicSum m t)
    (π : Fin 3 → GInt) (p q r e : Int)
    (he : e = p ^ 2 * q * r) (hC : (m 1 1 : Int) = e ^ 2) (h11 : ¬ (11 : Int) ∣ e)
    (hp : GInt.norm (π 0) = p) (hq : GInt.norm (π 1) = q) (hr : GInt.norm (π 2) = r)
    (hcls : InClassI0 m π) :
    Residue11.Signed (Residue11.V (gq π 0) (gq π 1) (gq π 2))
```

```lean
theorem mu4_polynomial_table : ∀ a b : Fin 11,
    Residue11.InMu4 (G11.mul (a, b) (G11.inv (G11.conj (a, b)))) →
    a * b * (a * a - b * b) = 0
```

```lean
theorem class_forces_mu4 {m : Fin 3 → Fin 3 → Nat} {t : Nat} (h : HasMagicSum m t)
    (π : Fin 3 → GInt) (p q r e : Int)
    (he : e = p ^ 2 * q * r) (hC : (m 1 1 : Int) = e ^ 2) (h11 : ¬ (11 : Int) ∣ e)
    (hp : GInt.norm (π 0) = p) (hq : GInt.norm (π 1) = q) (hr : GInt.norm (π 2) = r)
    (hcls : InClassI0 m π) :
    ∀ s, (11 : Int) ∣ (π s).re * (π s).im * ((π s).re ^ 2 - (π s).im ^ 2)
```

```lean
theorem no_grid_1525r {m : Fin 3 → Fin 3 → Nat} {t : Nat}
    (π : Fin 3 → GInt) (r : Int) (h : HasMagicSum m t)
    (hp : GInt.norm (π 0) = 5) (hq : GInt.norm (π 1) = 61)
    (hr : GInt.norm (π 2) = r) (h11 : ¬ (11 : Int) ∣ r)
    (hC : (m 1 1 : Int) = (1525 * r) ^ 2) (hcls : InClassI0 m π) : False
```

## Axiom report

The audit prints the following lists (names have namespace
`MagicResearch.I0Obstruction`):

| Theorem | Axioms |
| --- | --- |
| `sign_bridge` | `propext, Classical.choice, Quot.sound` |
| `inv_eq_conj` | `propext` |
| `pow_bridge` | `propext` |
| `zpow_bridge` | `propext` |
| `J_bridge` | none |
| `quotient_norm_table` | `propext` |
| `gq_norm_one` | `propext, Classical.choice, Quot.sound` |
| `V_bridge` | `propext, Quot.sound` |
| `factor_norm_not_dvd` | `propext, Classical.choice, Quot.sound` |
| `class_signed` | `propext, Classical.choice, Quot.sound` |
| `mu4_polynomial_table` | `propext` |
| `class_forces_mu4` | `propext, Classical.choice, Quot.sound` |
| `no_grid_1525r` | `propext, Classical.choice, Quot.sound` |

## Local validation command ledger

The shell invocations below were run from the repository root. All build
products are under the permitted disposable `test/scratch/` tree.

1. Bootstrap dependency compilation (exit 0):

   ```sh
   mkdir -p test/scratch/obstruction/build/MagicResearch/Audit test/scratch/obstruction/tmp
   export PATH="$PWD/.imd/fetch/lean/lean-4.36.0-linux/bin:$PATH" LEAN_PATH="$PWD/test/scratch/obstruction/build"
   for m in Center Residue11 IntegralColumns GaussianDirections; do lean -DwarningAsError=true -o "$LEAN_PATH/MagicResearch/$m.olean" "MagicResearch/$m.lean" || exit 1; done
   ```

2. Incremental new-module compilation, same command on three attempts
   (exit codes **1, 1, 0**, respectively):

   ```sh
   export PATH="$PWD/.imd/fetch/lean/lean-4.36.0-linux/bin:$PATH" LEAN_PATH="$PWD/test/scratch/obstruction/build"
   lean -DwarningAsError=true -o "$LEAN_PATH/MagicResearch/I0Obstruction.olean" MagicResearch/I0Obstruction.lean
   ```

   The first attempt ran before dependencies finished: line 1 reported a
   missing `IntegralColumns.olean`. The second found a rewrite-target
   mismatch at line 47 and two non-progressing simplifications at lines 71
   and 116. The proof was repaired by explicitly presenting the reduced
   norm and using `omega` for the three `Fin 3` cases. The third attempt
   compiled without diagnostics.

3. Print all new theorem axioms (exit 0; lists above):

   ```sh
   export PATH="$PWD/.imd/fetch/lean/lean-4.36.0-linux/bin:$PATH" LEAN_PATH="$PWD/test/scratch/obstruction/build"
   lean -DwarningAsError=true -o "$LEAN_PATH/MagicResearch/Audit/Obstruction.olean" MagicResearch/Audit/Obstruction.lean
   ```

4. Full required acceptance command: the exact command in **Reproduction**,
   preceded by `export TMPDIR="$PWD/test/scratch/obstruction/tmp"` because
   this runtime has no `/tmp`. It rebuilds all six modules with warnings as
   errors, replays `MagicResearch.Audit.Obstruction` with
   `leanchecker --fresh`, and checks the printed axiom lists. Its exit
   status was **0**, including fresh kernel replay and both audit checks;
   it produced no terminal output (the axiom report is redirected to the
   temporary build log). This is also recorded in the delivered result JSON.

5. Source hygiene: `git diff --check` (exit 0), and a search
   `rg -n 'sorry|admit|native_decide|^axiom' MagicResearch/I0Obstruction.lean MagicResearch/Audit/Obstruction.lean`
   (no matches; `rg`'s no-match status is 1). File SHA-256 values are recorded in the delivered result JSON notes;
   exact validation commands appear in this ledger.

Nothing in the assigned obstruction target remains unproved. The open
existence problem and the other index classes remain outside this result.


## Output-shape repair

The result manifest was reduced to the required `status`, `check`, and
`notes` keys. Exact theorem statements, axiom lists and the command ledger
remain above. The Lean sources were preserved. The required acceptance
command was rerun after this repair with the same scratch `TMPDIR` (exit 0).
The board fetch, manifest inspection and repair, SHA-256 generation, and
JSON shape validation each exited 0.
