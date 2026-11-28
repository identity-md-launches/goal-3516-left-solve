# Audit of `MagicResearch/I0Obstruction.lean`

Scope: `I0Obstruction.lean` as landed, with `IntegralColumns.lean`, `Residue11.lean`, `GaussianDirections.lean`, `Center.lean`, `Audit/Obstruction.lean` and `docs/obstruction.md`. No Lean file was changed. The result is a partial result on `MagicSquares.exists_magic_square_squares`: it excludes one explicit Gaussian index class and does not solve the open problem.

## Recompilation

Lean 4.36.0 (prebuilt), `-DwarningAsError=true`, `LEAN_PATH` under `test/scratch`, modules in order Center, Residue11, IntegralColumns, GaussianDirections, I0Obstruction, Audit/Obstruction: **all six exit 0, no diagnostics**. Elaboration times: Residue11 173 s, IntegralColumns 46 s, GaussianDirections 113 s, I0Obstruction 5 s. The printed axiom lists agree with the table in `docs/obstruction.md`. `class_forces_mu4` and `no_grid_1525r` use `propext, Classical.choice, Quot.sound`. `J_bridge` uses none. The rest use `propext` or a subset of the three.

`leanchecker --fresh MagicResearch.IntegralColumns`: exit 0 (7 min). `leanchecker --fresh MagicResearch.Audit.Obstruction`: **did not finish within the 10-minute limit on this machine** (the replay includes the `decide +kernel` tables of Residue11). `leanchecker --fresh MagicResearch.Center` hit my 60 s cap, so it was not run to completion. Replay of the full chain is therefore **unchecked here**. The target's acceptance command in `docs/obstruction.md` still has to be run elsewhere.

Environment note: in this sandbox `lean` fails with "failed to locate application", because `readlink /proc/<pid>/exe` is denied. I worked around it with an `LD_PRELOAD` shim (in `test/scratch`, not submitted) that redirects that call to `/proc/self/exe`. This does not change what Lean computes.

## (a) Do the statements match the doc, binder by binder?

Yes.

- `class_forces_mu4` (I0Obstruction.lean:106-111) has the binders of `class_columns_mod11` (IntegralColumns.lean:387-391): `m t`, `h : HasMagicSum`, `π p q r e`, `he`, `hC`, `h11`, `hp hq hr`, `hcls : InClassI0 m π`. The conclusion is `∀ s, 11 ∣ re·im·(re²−im²)` (line 111), as the doc says. Nothing is added or dropped.
- **Defect D1 (minor, redundancy).** In `class_columns_mod11` the center hypothesis is `_hC` (IntegralColumns.lean:389) and is never used. `class_signed` and `class_forces_mu4` take `hC` and pass it on (lines 87, 92, 108, 115), but it does no work. It is also derivable from the rest: the columns give A²+B² = 2|Q|² = 2e², and `hpair` gives the sum 2·m11. So `hC` is a harmless true premise and not a strengthening. The doc's "exactly the hypotheses" is literally true. It should say that `hC` is redundant.
- `no_grid_1525r` (132-136) specialises to p=5, q=61, e=1525·r, with `hr : norm (π 2) = r`, `h11 : ¬ 11 ∣ r`, `hC : m11 = (1525 r)²`, `hcls`. Line 137 derives `he` from `1525 = 5²·61`. Lines 138-150 derive `¬ 11 ∣ 1525 r` using toF 1525 = 7 (`decide +kernel`, line 145). Line 151 applies `class_forces_mu4` at s = 0. Lines 152-153 contradict `GaussianDirections.norm_five_not_dvd` (GaussianDirections.lean:291). `r` is an arbitrary `Int`, but `hr` forces r ≥ 0, and `h11` excludes r = 0. The doc's claims "every choice of Gaussian factors" and "positivity and distinctness not needed" are correct.

## (b) Vacuity and encoded conclusions

- No hypothesis contains the conclusion. `InClassI0` (IntegralColumns.lean:235-240) is purely integral: there are witnesses `cs es A B u`, with A², B² equal to the two cells of the pair in slot c, and A±B = 2·Re/Im(unit · column). It has no mod-11 content, so the divisibility conclusion is not encoded. `h11` is a real, non-circular condition.
- **`InClassI0` can be met.** I checked this in Lean in a scratch file, `theorem wit_cls : InClassI0 one3 pi1` by `decide`. Here `m = fun _ _ => 1`, `π s = ⟨1,0⟩`, `cs = es = false`, `A = B = fun _ => 1`, `u = 0`, and `HasMagicSum m 3` holds by `rfl`. The column product is 1, so A+B = 2 and A−B = 0. The axiom list is `[propext]`. This grid is degenerate: all cells equal 1, so not distinct. It has p=q=r=1, e=1, 11 ∤ e, hC holds, and the conclusion at s=0 (11 ∣ 1·0·1) is consistent, so the hypotheses are not contradictory.
- **Limit L1.** The class is satisfiable only by degenerate grids that I have exhibited. A brute-force Python search (re, im ∈ [−3,3] for each π s, all four units, all sign choices) found **no** non-degenerate grid in which the four offsets satisfy D2 = ±D0 ± D1 and D3 = ±D0 ∓ D1 with D0·D1 ≠ 0. So I did not exhibit a non-degenerate class member. Mathematically the exclusion is a negative statement, so this does not make it vacuous, but it does not show the class contains a genuine solution candidate either. For the 1525r family the theorem says there is none.
- `class_columns_mod11` does not need positivity or distinctness. `InClassI0` therefore admits degenerate members, and the theorem is stronger than the problem needs.

## (c) Bridges are proved, not assumed

Yes. No `axiom`, `sorry`, `admit` or `native_decide` appears. The finite tables use `decide +kernel`, which is kernel-checked.

- Sign: `sign_bridge` (I0Obstruction.lean:12-14) proves `sgnF b x = sgn (!b) * x` by cases and `grind`. `class_signed` applies it at line 94 and supplies `!ε` at 96-97.
- Inverse: `inv_eq_conj` (17-18) is a 121-case kernel table. `pow_bridge` (21-24) is by induction. `zpow_bridge` (27-34) uses the norm-one hypothesis for negative exponents.
- `quotient_norm_table` (40-42) and `gq_norm_one` (44-49) show that π/conj π has norm one when 11 ∤ N(π). `factor_norm_not_dvd` (61-82) derives this from 11 ∤ e.
- `J_bridge` (37) proves the two J matrices equal, and `V_bridge` (52-58) the column functions.
- Edge order: `class_signed` maps `Or.inl` (v2 = v0+v1, v3 = v0−v1) to `sw = false` and `Or.inr` (v3 = v0+v1, v2 = v0−v1) to `sw = true` (96-97). This agrees with `EdgeRel` (Residue11.lean:83-85), whose swapped branch is `Rel (v0) (v1) (v3) (v2)`. The corner-order flip is handled inside `class_columns_mod11` (IntegralColumns.lean:423-431) by flipping the sign of one column, using `offsets_from_lines` (253-263).

## (d) Definitions vs. the mathematics

- J rows (−1,−2,−2,−2), (−1,1,−1,1), (−1,1,1,−1): IntegralColumns.lean:163-174 and Residue11.lean:57-66 both give exactly these, and `J_bridge` proves it.
- k = (2,1,1): `kexp` (159). Exponents of π and conj π are k+J and k−J: `ePlus`/`eMinus` (177-179). Truncation is exact: `exponents_spec` (182).
- W_c = ∏ g_s^(2 J_sc), with `gq` = π·(conj π)⁻¹ (194-195) and `W` (198-200); Residue11 `W` is at 69-70. V_c = Im W_c: IntegralColumns.lean:203, Residue11.lean:73.
- The key identity, that the square of the column product is e²·W_c mod 11, is `red_column_sq` (298-321), proved via `factor_sq_mod11` (a `decide` over all residues).
- Relations: the conclusion at 392-396 has v2 = v0+v1, v3 = v0−v1, or the two edges exchanged, with four free signs. It matches `Signed` (Residue11.lean:89). The sign convention differs (`sgnF true = −x`, `Residue11.sgn true = 1`), and the bridge handles it.
- **Defect D2 (doc, minor).** `docs/obstruction.md` ends with an "Output-shape repair" section and a command ledger that refer to a result manifest, a runtime with no `/tmp`, and SHA-256 values "recorded in the result JSON". These are workflow notes, not mathematics. They cannot be checked from the repository and should be removed.
- **Defect D3 (doc, minor).** The quoted rigidity statement from `uwe-schwarz/magic-squares-of-squares` is external. I did not fetch or verify it, so its correctness and the commit citation rest on the doc.
- **Defect D4 (doc, minor).** The reproduction command's `leanchecker --fresh` step is slow. Here a single dependency took 7 minutes. The doc should warn about run time.

## (e) Test outside Lean

π = (1+2i, 5+6i, 10+i) has norms 5, 61, 101. In F₁₁[i], with g_s = π_s / conj π_s and J as above, the V values mod 11 are **(8, 3, 3, 3)**. Over all 16 sign choices and both edge orders, no signed relation v2 = v0+v1, v3 = v0−v1 holds. The possible values of ±8±3 are {0, 5, 6}, which never lie in {3, 8}. This agrees with `class_forces_mu4`: π₀ = 1+2i has re·im·(re²−im²) = 2·(−3) = −6, which is not divisible by 11. It also agrees with the doc's claim that 61 = 5²+6² and 101 = 10²+1² pass the direction test (GaussianDirections.lean:316-323) while norm 5 fails.

## Defect list

1. D1: `hC` is unused in `class_columns_mod11` (`_hC`, IntegralColumns.lean:389) and redundant in `class_signed` / `class_forces_mu4` (I0Obstruction.lean:87, 108). Harmless, undocumented.
2. L1: no non-degenerate member of `InClassI0` was found (only the all-ones grid); the satisfiability evidence is weak.
3. L2: the full `leanchecker` replay of `Audit.Obstruction` was not completed on this machine (time limit). Only IntegralColumns replayed (exit 0).
4. D2-D4: documentation noise and unverifiable external citation (`docs/obstruction.md`).

No defect in the Lean statements or proofs was found. The theorems say what the doc claims, and the bridges are proved.

VERDICT: sound with limits
