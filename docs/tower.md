# A compatible 11-adic tower for the I0 norm-one system

Partial result toward `MagicSquares.exists_magic_square_squares`, the question whether
there is a 3×3 magic square of nine distinct positive squares. **That problem is still open,
and nothing here solves it.**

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
2. `seed_class`: the seed is congruent to `DigitTower.base = (1,0,1,0,1,0)` (= `I0Linear.identity`)
   mod 11. `seed_vanishes` follows from `I0Linear.seed_F`.
3. `DigitTower.exists_compatible_tower` gives the tower. Its residuals `F (X n) j` vanish mod
   `11^(n+2)`, its levels are compatible, and `X n ≡ seed (mod 121)`.
4. `V_of_congruent`: from `V_congr` and `seed_V`, `V (X n) c ≡ seedValues c = (77, 66, 99, 11)`
   (mod 121). Checking these four values by `decide` gives valuation exactly one, and shows
   that pairwise differences and sums are nonzero mod 121.

## What it gives

It gives **one compatible 11-adic branch** (a coherent sequence of solutions modulo `11^(n+2)`
for every `n`, so in the limit an 11-adic point) of the I0 norm-one system:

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

The *magic-squares-of-squares* project proves mod-11 rigidity of this configuration
in §3 and constructs a mod-ℓ² solution with minimum offset valuation one in §4b.
[uwe-schwarz, rigidity.md at commit `9016ffe`](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/9016ffe/research/coupled-p2qr-scan/rigidity.md)
The new content here is the lift to every level ℓ³, ℓ⁴, … (ℓ = 11) along one compatible
branch, checked in Lean 4 core with no Mathlib. Before this work, levels ℓ³ and beyond
were open in that source.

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
