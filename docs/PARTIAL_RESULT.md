# A mod-11 obstruction and an 11-adic tower for one index class of 3 × 3 magic squares of squares

*A partial result. The problem it concerns is open, and this note does not solve it.*

## 1. The problem

`MagicSquares.exists_magic_square_squares` (Google DeepMind *formal-conjectures*,
`FormalConjectures/Wikipedia/MagicSquares.lean`) asks whether there is a 3 × 3
grid of natural numbers, pairwise distinct, each a positive perfect square, whose
three rows, three columns and two diagonals all have the same sum. The problem
is **open**: the [Left to Solve problem page](https://lefttosolve.com/p/MagicSquares.exists_magic_square_squares)
listed it as open when consulted on 2026-11-28 (recorded in `docs/tower.md`),
and Rome and Yamagishi, who prove existence for every order at least four,
describe order three as open
([*On the existence of magic squares of powers*](https://research-explorer.ista.ac.at/download/20423/20463/2025_ResearchNumberTheory_Rome.pdf)).
Bremner studied grids with many square entries via elliptic curves
([*On squares of squares*](https://doi.org/10.4064/aa-88-3-289-297)).

## 2. Setting

All theorems except the two in §3.8–3.9 are in Lean 4 core, without Mathlib.
A grid is `m : Fin 3 → Fin 3 → Nat`; `HasMagicSum m t` (`MagicResearch/Center.lean`)
lists the eight line sums explicitly. The Gaussian results concern one *index
class*, `I0:0000/0101/0110`, with block exponents `(2,1,1)` and index matrix

```
(-1, -2, -2, -2)
(-1,  1, -1,  1)
(-1,  1,  1, -1)
```

The class membership predicate `IntegralColumns.InClassI0 m π` asks for explicit
integral data: Gaussian integers `π 0, π 1, π 2`, and, for each of the four
pairs of cells opposite the center, integers `A, B` whose squares are those two
cells and with `A ± B` equal to twice the real or imaginary part of a unit
times a Gaussian column product. It contains no mod-11 condition. The center is
`e²` with `e = p²qr`, where `p, q, r` are the norms of `π 0, π 1, π 2`. **No
result here shows that a magic square of squares, if one exists, admits such
data**; the results describe what that data would have to satisfy.

## 3. Theorems, exact statements and status

Status keys:

- **(K)** compiled with `-DwarningAsError=true` and kernel-replayed with
  `leanchecker --fresh` on Lean 4.36.0 here (§5);
- **(G)** `GridBridge`: compiled on Lean 4.33.1 with Mathlib
  `0df444a360eaa60ab8c11dca51a86af692955474` and not rechecked here, so the
  corollary on the upstream predicate through `Grid.hasMagicSum` is stated, not
  compiled;
- **(P)** paper only.

Axiom lists are those printed in this run by `MagicResearch/Audit/*.lean`.

### 3.1 `center_and_opposite_pairs` — (K)

`MagicResearch/Center.lean`, namespace `MagicResearch`. Axioms: `[propext, Quot.sound]`.

```lean
theorem center_and_opposite_pairs {m : Fin 3 → Fin 3 → Nat} {t : Nat}
    (h : HasMagicSum m t) :
    t = m 1 1 + m 1 1 + m 1 1 ∧
    m 0 0 + m 2 2 = m 1 1 + m 1 1 ∧
    m 0 1 + m 2 1 = m 1 1 + m 1 1 ∧
    m 0 2 + m 2 0 = m 1 1 + m 1 1 ∧
    m 1 0 + m 1 2 = m 1 1 + m 1 1
```

### 3.2 `residue_locus` — (K)

`MagicResearch/Residue11.lean`, namespace `MagicResearch.Residue11` (`G` is
`Fin 11 × Fin 11` with Gaussian arithmetic). Axioms: `[propext, Classical.choice, Quot.sound]`.

```lean
theorem residue_locus (p q r : G) (hp : norm p = 1) (hq : norm q = 1) (hr : norm r = 1) :
    Signed (V p q r) ↔ (InMu4 p ∧ InMu4 q ∧ InMu4 r)
```

`InMu4 x` means `x ∈ {(1,0),(10,0),(0,1),(0,10)}`. The companion
`solutions_length` shows that 64 of the 1728 norm-one triples satisfy the
relations. Proved by `decide +kernel`.

### 3.3 `class_columns_mod11` — (K)

`MagicResearch/IntegralColumns.lean`, namespace `MagicResearch.IntegralColumns`.
Axioms: `[propext, Classical.choice, Quot.sound]`.

```lean
theorem class_columns_mod11 {m : Fin 3 → Fin 3 → Nat} {t : Nat} (h : HasMagicSum m t)
    (π : Fin 3 → GInt) (p q r e : Int)
    (he : e = p ^ 2 * q * r) (_hC : (m 1 1 : Int) = e ^ 2) (h11 : ¬ (11 : Int) ∣ e)
    (hp : GInt.norm (π 0) = p) (hq : GInt.norm (π 1) = q) (hr : GInt.norm (π 2) = r)
    (hcls : InClassI0 m π) :
    ∃ ε : Fin 4 → Bool,
      (sgnF (ε 2) (V π 2) = sgnF (ε 0) (V π 0) + sgnF (ε 1) (V π 1) ∧
        sgnF (ε 3) (V π 3) = sgnF (ε 0) (V π 0) - sgnF (ε 1) (V π 1)) ∨
      (sgnF (ε 3) (V π 3) = sgnF (ε 0) (V π 0) + sgnF (ε 1) (V π 1) ∧
        sgnF (ε 2) (V π 2) = sgnF (ε 0) (V π 0) - sgnF (ε 1) (V π 1))
```

### 3.4 `class_forces_mu4` — (K)

`MagicResearch/I0Obstruction.lean`, namespace `MagicResearch.I0Obstruction`
(`open IntegralColumns`). Axioms: `[propext, Classical.choice, Quot.sound]`.

```lean
theorem class_forces_mu4 {m : Fin 3 → Fin 3 → Nat} {t : Nat} (h : HasMagicSum m t)
    (π : Fin 3 → GInt) (p q r e : Int)
    (he : e = p ^ 2 * q * r) (hC : (m 1 1 : Int) = e ^ 2) (h11 : ¬ (11 : Int) ∣ e)
    (hp : GInt.norm (π 0) = p) (hq : GInt.norm (π 1) = q) (hr : GInt.norm (π 2) = r)
    (hcls : InClassI0 m π) :
    ∀ s, (11 : Int) ∣ (π s).re * (π s).im * ((π s).re ^ 2 - (π s).im ^ 2)
```

### 3.5 `no_grid_1525r` — (K)

`MagicResearch/I0Obstruction.lean`, same namespace. Axioms: `[propext, Classical.choice, Quot.sound]`.

```lean
theorem no_grid_1525r {m : Fin 3 → Fin 3 → Nat} {t : Nat}
    (π : Fin 3 → GInt) (r : Int) (h : HasMagicSum m t)
    (hp : GInt.norm (π 0) = 5) (hq : GInt.norm (π 1) = 61)
    (hr : GInt.norm (π 2) = r) (h11 : ¬ (11 : Int) ∣ r)
    (hC : (m 1 1 : Int) = (1525 * r) ^ 2) (hcls : InClassI0 m π) : False
```

Here `1525 = 5²·61`; the contradiction comes from `class_forces_mu4` at `s = 0`
and `GaussianDirections.norm_five_not_dvd` (no integral representation of 5
satisfies `11 ∣ ab(a² − b²)`). The statement does not need positivity or
distinctness of the cells.

### 3.6 `exists_i0_tower` — (K)

`MagicResearch/I0Tower.lean`, namespace `MagicResearch.I0Tower`. Axioms: `[propext, Classical.choice, Quot.sound]`.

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

`I0Linear.seed = (1,77,1,22,1,44)`, giving three Gaussian pairs `g x s`;
`V x c` is the imaginary part of `∏ s, g_s^(2 J_{s,c})`, negative powers taken
as conjugate powers. This is one compatible branch (an 11-adic point in the
inverse-limit reading) with column signs `(+,+,−,+)`; the Lean statement
carries integer representatives and does not build a type of 11-adic numbers.
The seed's column values are `(77,66,99,11)` mod 121 at every level.

### 3.7 `Certificate1331.witness` — (K)

`MagicResearch/Certificate1331.lean`, namespace `MagicResearch.Certificate1331`. Axioms: `[propext]`.

```lean
theorem witness : IsCertificate (1090, 22) (1090, 22) (122, 1243)
```

`IsCertificate p q r` states: `p, q, r` have norm 1 mod 1331; the column values
are `(v0,v1,v2,v3) = (88, 1111, 1023, 132)`; the coupled equations with signs
`(-,+,+,+)` and edge order `(2,3)` hold mod 1331; each `v c` is divisible by 11
and nonzero mod 121; and the four values are pairwise distinct up to sign mod 1331.

### 3.8 `Grid.hasMagicSum` — (G)

`MagicResearch/GridBridge.lean` (imports `Mathlib.Algebra.BigOperators.Fin`,
`Mathlib.Algebra.Group.Even`), namespace `MagicResearch`.

```lean
def Grid (m : Fin 3 → Fin 3 → ℕ) (t : ℕ) : Prop :=
  m.Injective2 ∧
  (∀ i j, 0 < (m i j) ∧ IsSquare (m i j)) ∧
  (∀ i, ∑ j, m i j = t) ∧
  (∀ j, ∑ i, m i j = t) ∧
  m 0 0 + m 1 1 + m 2 2 = t ∧
  m 0 2 + m 1 1 + m 2 0 = t

theorem Grid.hasMagicSum {m : Fin 3 → Fin 3 → ℕ} {t : ℕ}
    (h : Grid m t) : HasMagicSum m t
```

### 3.9 `exists_grid_iff_upstream` — (G)

Same file.

```lean
theorem exists_grid_iff_upstream :
    (∃ m : Fin 3 → Fin 3 → ℕ, ∃ t : ℕ, Grid m t) ↔
    (∃ m : Fin 3 → Fin 3 → ℕ, ∃ t : ℕ,
      m.Injective2 ∧
      (∀ i j, 0 < (m i j) ∧ IsSquare (m i j)) ∧
      (∀ i, ∑ j, m i j = t) ∧
      (∀ j, ∑ i, m i j = t) ∧
      m 0 0 + m 1 1 + m 2 2 = t ∧
      m 0 2 + m 1 1 + m 2 0 = t)
```

Proved by `Iff.rfl`. The right side is copied by hand from the upstream
statement; its agreement with the upstream file at a given commit was not
rechecked here. Through §3.8 any upstream witness would satisfy the hypothesis
`HasMagicSum` of §3.1–3.5. That corollary is **stated, not compiled here**.

### 3.10 Paper-only remarks — (P)

- An upstream witness would, by §3.1, give four three-term arithmetic
  progressions of distinct squares with a common middle term (`docs/core.md`).
  Not formalized as a separate theorem.
- The inverse-limit reading of §3.6 as an 11-adic point is an interpretation,
  not a Lean statement.

## 4. Audits

Two audits landed; their verdicts and defects are carried here as written.

**`docs/audit/obstruction.md`** (on `I0Obstruction.lean` and its dependencies) —
**VERDICT: sound with limits.** "No defect in the Lean statements or proofs was
found." Defects and limits listed:

1. **D1**: `hC` is unused in `class_columns_mod11` (`_hC`, IntegralColumns.lean:389)
   and redundant in `class_signed` / `class_forces_mu4` (I0Obstruction.lean:87, 108).
   Harmless, undocumented. (It is derivable from the other hypotheses.)
2. **L1**: no non-degenerate member of `InClassI0` was found (only the all-ones
   grid); the satisfiability evidence is weak. A brute-force search over small
   Gaussian factors found no non-degenerate class member.
3. **L2**: the full `leanchecker` replay of `Audit.Obstruction` was not completed
   on the auditor's machine (time limit). Only IntegralColumns replayed (exit 0).
4. **D2–D4**: documentation noise (workflow ledgers in `docs/obstruction.md`),
   an external citation (the quoted rigidity statement) that the auditor did not
   fetch or verify, and no run-time warning for the slow `leanchecker` step.

On L2: the replay `leanchecker --fresh MagicResearch.Audit.Obstruction` completed
with exit 0 in 174 s in the run recorded in §5. That is this run's own record;
the audit's finding stands as written.

**`docs/audit/tower.md`** (on `exists_i0_tower`) — **VERDICT: sound with limits.**
The statement uses `I0Linear`'s own `g`, `V`, `F`; the tower is one recursively
defined sequence; the valuation and separation clauses hold at every level.
An independent digit computation reproduced the corrections at moduli `11²`,
`11³`, `11⁴` (and `11⁵`). Limits: the result constructs no Gaussian primes, no
integer grid and no global magic square, it relies on `Classical.choice`
(allowed), and it does not solve the problem. No defect in the statement was listed.

## 5. Verification record

Run here from the repository root, Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
with the prebuilt toolchain directory first on `PATH`, `LEAN_PATH` under
`test/scratch`, no Lake and no Mathlib. The README gives the same commands
starting from the pinned release archive
(`lean-4.36.0-linux.tar.zst`, SHA-256 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`);
the download step itself was not repeated in this run.

| Step | Exit | Time |
| --- | ---: | ---: |
| `lean -DwarningAsError=true` on Center, Residue11, IntegralColumns, GaussianDirections, Certificate1331, Audit/Core, I0Obstruction, Audit/Obstruction, DigitTower, Linear/Polynomial, Linear/Gaussian, I0Linear, I0Tower, Audit/Tower | 0 each | ≈ 90 s total |
| `leanchecker --fresh MagicResearch.Audit.Core` | 0 | 164 s |
| `leanchecker --fresh MagicResearch.Audit.Obstruction` | 0 | 174 s |
| `leanchecker --fresh MagicResearch.Audit.Tower` | 0 | 92 s |
| filter for axioms outside `propext, Classical.choice, Quot.sound` over all 110 printed lists | none found | |

A text search of `MagicResearch/` for `sorry`, `admit`, `native_decide` and
`axiom` declarations matched only two comments stating that `native_decide` is
not used.

SHA-256 of the sources checked:

| File | SHA-256 |
| --- | --- |
| `MagicResearch/Center.lean` | `31c94e62c570660dcd4c466e3f18eb42ebf1541af228fe48831d5bac44c79428` |
| `MagicResearch/Residue11.lean` | `99ea63cb84db98845528440d72a351af65a53bd40ca534fff155fc99f0f7a358` |
| `MagicResearch/IntegralColumns.lean` | `f34d04f4c35ce2b6e071eb3f535b0851e67dc201ec1ddc28d1f7e5b62f3bae36` |
| `MagicResearch/GaussianDirections.lean` | `404a29f1b9e28b9100eb1294c0d1740ce647376c88b1d8c32e99041e4225827a` |
| `MagicResearch/Certificate1331.lean` | `9e54d104e268c26d6e6b9412d0542854a9dcf9bcf70c7ad56f3e7c3e9c1aa650` |
| `MagicResearch/I0Obstruction.lean` | `260db88a39e08885ba219a99daffa6084075313f9910b42feade279b4b474ad1` |
| `MagicResearch/DigitTower.lean` | `90220988a0001ff37d853033a9dd1997e54ef9980eea988f91d4ba613104f356` |
| `MagicResearch/Linear/Polynomial.lean` | `9a8b198219eff7e535f87025a3c5f6933b9bf61901585cb03a4181197564bd9b` |
| `MagicResearch/Linear/Gaussian.lean` | `4ecff7eed7c1bb7e82e2622c00b301139e302f2b0a40222dd209534adee73786` |
| `MagicResearch/I0Linear.lean` | `db0f09d8c1b9e98348975240d72a12df5bb91dbb11a98e661ab992625eebddd0` |
| `MagicResearch/I0Tower.lean` | `55d00face4b3c36398bc659c8a02007284ecdbb04f3f9642733fae24ad4a3866` |
| `MagicResearch/Audit/Core.lean` | `ff447751bb16990b8d23aebf7767a3ab58fe46f4ac7dbc9e8cb66418af810143` |
| `MagicResearch/Audit/Obstruction.lean` | `e8c08c765e5ae781db7a678ce45c71c2ce77b0e58ba542293d55dd872433b644` |
| `MagicResearch/Audit/Tower.lean` | `94551521991765b1e1a348ce86d0a758d51d040c2cbd184a8c802a849a83fe8c` |
| `MagicResearch/GridBridge.lean` (not compiled here) | `a8ec4c634f7fb9872f363d29a8c3a436439360fa173e7c6f25d1abf5c35721c5` |

## 6. Prior work and credit

- **Mod-11 rigidity and mod-ℓ² solutions.** uwe-schwarz, *magic-squares-of-squares*,
  [`research/coupled-p2qr-scan/rigidity.md`, commit `9016ffe`](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/9016ffebaf121e29121528dca8f1c205f96a6a45/research/coupled-p2qr-scan/rigidity.md).
  §3 proves that the class `I0:0000/0101/0110` is rigid at 11 (and 13); §4b
  constructs mod-ℓ² solutions with minimum offset valuation one for all sixteen
  classes and all odd primes, and leaves compatible lifting to ℓ³ unresolved.
  §3.2–3.5 here are a Lean formalization of the mod-11 rigidity for this class
  starting from explicit integral data, plus its norm-five specialization; they
  are not a new discovery of the rigidity. §3.6 adds the lift to every level
  `11³, 11⁴, …` along one branch with signs `(+,+,−,+)`. The obstruction audit
  notes (D3) that the quoted rigidity text was not fetched or verified by it.
- **Center identity.** The identity of §3.1 (magic sum `= 3·center`, opposite
  pairs sum to `2·center`) is prior work: Google DeepMind *formal-conjectures*
  PR 8128. §3.1 is a core-Lean restatement, not a new result.
- Bremner and Rome–Yamagishi, cited in §1, for background.

## 7. What is not proved

- **No global realization.** Nothing constructs Gaussian primes, Gaussian
  integers, an integer grid or a magic square realising the tower of §3.6 or the
  certificate of §3.7. A local solution at 11 does not imply a global one.
- **No completeness of the class model.** It is not shown that a magic square of
  squares must admit `InClassI0` data, nor any other index-class data; the
  obstruction (audit L1) has been exhibited only against degenerate members.
- **Every other index class** of the sixteen is untouched, as are factor norms
  divisible by 11 and other norm families than `5, 61, r`.
- **The Mathlib bridge** (§3.8–3.9) was not compiled here.
- **The problem itself**, `MagicSquares.exists_magic_square_squares`, remains open.
