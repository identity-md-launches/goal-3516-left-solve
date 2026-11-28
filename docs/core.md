# Core Lean 4.36.0 verification

This port preserves every existing definition and theorem statement. In
`IntegralColumns`, the proof scripts use the current names `ite_true` and
`ite_false`. In `Residue11`, two local instance-synthesis options let Lean
construct the `Decidable` instance for `locus_on_normOne`. The proof still
uses `decide +kernel`.

- **Center.** `center_and_opposite_pairs` proves that the magic sum of a
  natural-valued 3 × 3 grid is three times the center and that each opposite
  pair sums to twice the center.
- **Residue11.** `norm_one_iff` classifies the twelve Gaussian pairs of norm
  one modulo 11. `residue_locus` proves that the signed edge relations, with
  either edge order, hold for norm-one generators exactly when each generator
  is in `{(1,0), (10,0), (0,1), (0,10)}`. `residue_locus_pow` expresses the
  same condition using fourth powers. `solutions_eq_mu4Triples` identifies
  the entire filtered list of solutions, and `solutions_length` gives its
  length as 64 of the 1728 norm-one triples.
- **IntegralColumns.** `offsets_from_lines` derives the edge-offset
  relations from the magic sums. For class `I0:0000/0101/0110`,
  `column_offset_mod11` relates an integral offset to the corresponding
  reduced Gaussian column value up to sign and the common factor `e²`.
  Under the class hypotheses and `11 ∤ e`, `class_columns_mod11` cancels
  the common factor and yields the signed sum and difference relations in
  one of the two edge orders.
- **GaussianDirections.** For `11 ∤ a² + b²`, `quotient_criterion` shows
  that the reduced quotient `(a + bi)/(a − bi)` is one of the four unit
  directions exactly when `11 ∣ ab(a² − b²)`.
  `transform_invariant` proves invariance under multiplication by Gaussian
  units and conjugation. Every norm-five representation fails the test,
  while the displayed representations of 61 and 101 pass.
- **Certificate1331.** `conj_inverse` proves that conjugation gives an
  inverse for norm-one pairs modulo 1331. `witness` and
  `exists_certificate` certify the triple
  `((1090, 22), (1090, 22), (122, 1243))`. Its column values are
  `(88, 1111, 1023, 132)` and satisfy the coupled equations with signs
  `(-,+,+,+)`. Each value is divisible by 11, each is nonzero modulo 121,
  and they are pairwise distinct up to sign modulo 1331.
- **Audit.Core.** The audit prints dependencies for every public theorem
  declaration in the five modules. It introduces no theorem or axiom.

Both `Residue11.residue_locus` and `Residue11.solutions_length` are
kernel-checked. The finite proofs use `decide +kernel` and the compiled
declarations replay under `leanchecker --fresh`. These results leave open
`MagicSquares.exists_magic_square_squares`, the existence of a 3 × 3 magic
square of nine distinct positive squares.

## Source hashes and compile times

Times are elapsed seconds from a clean build on Lean 4.36.0.

| Module | SHA-256 of Lean source | Seconds | Exit code |
| --- | --- | ---: | ---: |
| `Center` | `31c94e62c570660dcd4c466e3f18eb42ebf1541af228fe48831d5bac44c79428` | 0.409 | 0 |
| `Residue11` | `99ea63cb84db98845528440d72a351af65a53bd40ca534fff155fc99f0f7a358` | 23.867 | 0 |
| `IntegralColumns` | `f34d04f4c35ce2b6e071eb3f535b0851e67dc201ec1ddc28d1f7e5b62f3bae36` | 5.590 | 0 |
| `GaussianDirections` | `404a29f1b9e28b9100eb1294c0d1740ce647376c88b1d8c32e99041e4225827a` | 13.409 | 0 |
| `Certificate1331` | `9e54d104e268c26d6e6b9412d0542854a9dcf9bcf70c7ad56f3e7c3e9c1aa650` | 0.382 | 0 |
| `Audit/Core` | `ff447751bb16990b8d23aebf7767a3ab58fe46f4ac7dbc9e8cb66418af810143` | 0.271 | 0 |

## Axiom audit

The 74 lines below are the output of compiling `MagicResearch/Audit/Core.lean`.

```text
'MagicResearch.center_and_opposite_pairs' depends on axioms: [propext, Quot.sound]
'MagicResearch.Residue11.norm_one_iff_coords' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.Residue11.norm_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.Residue11.normOne_length' depends on axioms: [propext]
'MagicResearch.Residue11.inMu4_iff_coords' depends on axioms: [propext]
'MagicResearch.Residue11.inMu4_iff' depends on axioms: [propext]
'MagicResearch.Residue11.inMu4_iff_mem_mu4' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.Residue11.locus_on_normOne' depends on axioms: [propext]
'MagicResearch.Residue11.residue_locus' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.Residue11.residue_locus_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.Residue11.solutions_eq_mu4Triples' depends on axioms: [propext]
'MagicResearch.Residue11.mu4Triples_length' depends on axioms: [propext]
'MagicResearch.Residue11.solutions_length' depends on axioms: [propext]
'MagicResearch.IntegralColumns.toF_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.toF_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.toF_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.toF_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.toF_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.fin11_cancel' depends on axioms: [propext]
'MagicResearch.IntegralColumns.fin11_sq_ne_zero' depends on axioms: [propext]
'MagicResearch.IntegralColumns.G11.sq_mul3' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.G11.smul_mul3' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.red_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.red_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.red_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.red_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.red_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.exponents_spec' does not depend on any axioms
'MagicResearch.IntegralColumns.pairHi_slot' depends on axioms: [propext]
'MagicResearch.IntegralColumns.offsets_from_lines' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.offset_eq_im_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.factor_sq_mod11' depends on axioms: [propext]
'MagicResearch.IntegralColumns.red_factor_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.red_column_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.sgnF_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.sgnF_not' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.column_offset_mod11' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.cancel_relations' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.flip_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.IntegralColumns.class_columns_mod11' depends on axioms: [propext, Classical.choice, Quot.sound]
'MagicResearch.GaussianDirections.residue_eq_zero_iff' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.residue_add' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.residue_neg' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.residue_sub' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.residue_mul' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.reduce_conjugate' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.norm_reduce' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.norm_reduce_ne_zero' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.invScalar_spec' depends on axioms: [propext]
'MagicResearch.GaussianDirections.inv_spec' depends on axioms: [propext]
'MagicResearch.GaussianDirections.direction_eq_iff' depends on axioms: [propext]
'MagicResearch.GaussianDirections.direction_four_values' depends on axioms: [propext]
'MagicResearch.GaussianDirections.direction_criterion' depends on axioms: [propext]
'MagicResearch.GaussianDirections.quotient_eq_iff' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.quotient_four_values' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.quotient_criterion' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.equation_criterion' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.exists_unit_equation_iff' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.transform_norm' depends on axioms: [propext]
'MagicResearch.GaussianDirections.associate_polynomial' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.transform_dvd' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.transform_criterion' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.transform_invariant' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.transform_equation_criterion' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.integral_unit_cases' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.unit_mul_criterion' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.norm_five_not_dvd' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.norm_five_fails' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.norm_five_no_unit_equation' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.representation_61_passes' depends on axioms: [propext, Quot.sound]
'MagicResearch.GaussianDirections.representation_101_passes' depends on axioms: [propext, Quot.sound]
'MagicResearch.Certificate1331.conj_inverse' depends on axioms: [propext]
'MagicResearch.Certificate1331.witness' depends on axioms: [propext]
'MagicResearch.Certificate1331.exists_certificate' depends on axioms: [propext]
```

## Reproduction

Run from the repository root. Keep build output under `test/scratch`.

```bash
mkdir -p test/scratch/core-port
export TMPDIR="$PWD/test/scratch/core-port"
P=MagicResearch
B=$(mktemp -d)
mkdir -p "$B/$P/Audit"
export LEAN_PATH="$B"
export PATH="$PWD/.imd/fetch/lean/lean-4.36.0-linux/bin:$PATH"
lean --version
for m in Center Residue11 IntegralColumns GaussianDirections Certificate1331 Audit/Core; do
  time lean -DwarningAsError=true -o "$B/$P/$m.olean" "$P/$m.lean" >>"$B/l" || exit 1
done
leanchecker --fresh "$P.Audit.Core" &&
  grep -q "residue_locus' dep" "$B/l" &&
  ! tr -d '\n' <"$B/l" | grep -oE 'axioms: \[[^]]*\]' |
    grep -vqE '\[(propext|Classical.choice|Quot.sound|,| )+\]'
```

The exact batch check ran from the repository root with `TMPDIR` under
`test/scratch/core-port`. It exited 0 with empty standard output and standard
error. The six timed compiler invocations also exited 0. An independent
source-to-audit comparison exited 0 and matched all 74 public theorem
declarations to their printed axiom lists in both builds. No theorem
statement was added.
