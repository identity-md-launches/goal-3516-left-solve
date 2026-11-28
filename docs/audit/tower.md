# Audit of the I0 tower

## Findings

**Verdict: sound with limits.** The headline theorem is a valid Lean formalization of one compatible tower for the specific I0 system. It does not construct Gaussian primes or an integer grid, and does not solve `MagicSquares.exists_magic_square_squares`.

### Statement and tower

The theorem is `MagicResearch.I0Tower.exists_i0_tower` ([I0Tower.lean:90](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/I0Tower.lean:90)). Its existential binder is exactly one function `X : Nat → Fin 6 → Int`; its conjuncts say, in order:

1. `X 0 = I0Linear.seed`.
2. For every `n` and `s : Fin 3`, `(11:Int)^(n+2)` divides the norm of the actual `I0Linear.g (X n) s` minus one.
3. The same modulus divides `-I0Linear.V (X n) 2 - I0Linear.V (X n) 0 - I0Linear.V (X n) 1`.
4. It divides `I0Linear.V (X n) 3 - I0Linear.V (X n) 0 + I0Linear.V (X n) 1`.
5. It divides each coordinate of `X (n+1) - X n`.
6. Every one of the four `V` values is divisible by 11 and not by 121.
7. For distinct columns, neither their difference nor their sum is divisible by 121.

Thus (a) yes: the statement uses `I0Linear`'s own `g`, `V`, and `F` through the instantiated proof, with no substitute residual system. The exact type is displayed in [I0Tower.lean:90](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/I0Tower.lean:90). `I0Linear` defines the rows of `J` as `(-1,-2,-2,-2)`, `(-1,1,-1,1)`, and `(-1,1,1,-1)` ([I0Linear.lean:45](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/I0Linear.lean:45)); its `W` multiplies the three signed powers with exponents `2 * J[s,c]`, and `signedPow` implements negative powers as powers of the conjugate ([I0Linear.lean:56](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/I0Linear.lean:56), [Gaussian.lean:22](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/Linear/Gaussian.lean:22)). `F` has exactly the three norm-minus-one coordinates followed by `-V2 - V0 - V1` and `V3 - V0 + V1` ([I0Linear.lean:65](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/I0Linear.lean:65)).

(b) Yes. This is one recursively defined sequence, not unrelated choices at each level: `DigitTower.tower` defines each next point as the deterministic `lift` of the previous point ([DigitTower.lean:99](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/DigitTower.lean:99), [DigitTower.lean:163](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/DigitTower.lean:163)). `tower_spec` proves the `n` to `n+1` step congruent coordinatewise modulo `modulus n = 11^(n+2)` ([DigitTower.lean:148](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/DigitTower.lean:148), [DigitTower.lean:170](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/DigitTower.lean:170)); `exists_compatible_tower` packages this same sequence ([DigitTower.lean:201](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/DigitTower.lean:201)). The headline theorem carries that step property explicitly at [I0Tower.lean:99](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/I0Tower.lean:99).

(c) Yes, the valuation and distinct-up-to-sign properties hold for every `n` in the formal statement, not just the seed ([I0Tower.lean:100](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/I0Tower.lean:100)). The tower preserves the seed coordinates modulo 121 at every level ([DigitTower.lean:174](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/DigitTower.lean:174)); polynomial congruence preserves each `V` modulo 121 ([I0Tower.lean:83](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/I0Tower.lean:83)). The seed values `(77,66,99,11)` have valuation exactly one and are pairwise distinct up to sign modulo 121, verified by finite `decide` proofs ([I0Linear.lean:147](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/I0Linear.lean:147), [I0Tower.lean:73](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/I0Tower.lean:73)). “Valuation exactly one” here means 11 divides the integer and 121 does not.

(d) Yes. The matrix, signed exponent convention, and all five coordinates of `F` match the requested formulas as located above. The theorem's norm clauses use the first three coordinates of that `F`; its last two clauses match its remaining coordinates, with signs unchanged.

The headline theorem's exact Lean type is:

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

### Independent digit calculation

(e) I independently implemented the integer Gaussian multiplication, conjugate-power convention, `F`, and the digit formulas in `DigitTower.correction` ([DigitTower.lean:52](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/DigitTower.lean:52)). Starting from `X₀=(1,77,1,22,1,44)`, the corrections are:

| Stage | Modulus | Correction digits `(a,u,b,v,c,0)` | Point at stage | `F(X)` modulo stage modulus | `V(X)` modulo 121 |
|---|---:|---|---|---|---|
| 0 | 121 | seed | `(1,77,1,22,1,44)` | `(0,0,0,0,0)` | `(77,66,99,11)` |
| 1 | 1331 | `(3,8,9,1,3,0)` | `(364,1045,1090,143,364,44)` | `(0,0,0,0,0)` | `(77,66,99,11)` |
| 2 | 14641 | `(2,3,8,6,10,0)` | `(3026,5038,11738,8129,13674,44)` | `(0,0,0,0,0)` | `(77,66,99,11)` |

These are the requested checks at moduli `11²`, `11³`, and `11⁴`. One additional lift gives correction `(3,3,1,0,0,0)` and stage-3 point `(46949,48961,26379,8129,13674,44)`, with all five residuals zero modulo `11⁵` and `V` unchanged modulo 121.

## Lean verification

No Lean theorem was added by this audit, so there are no new theorem statements or new-theorem axiom lists. The audited theorem is printed by the existing audit module. I compiled the requested seven modules in dependency order with Lean 4.36.0 and `-DwarningAsError=true`, then replayed `MagicResearch.Audit.Tower` with `leanchecker --fresh`. The full command exited 0; all nine I0Tower theorem axiom reports contained only `propext`, `Classical.choice`, and `Quot.sound`. The headline report is:

```text
'MagicResearch.I0Tower.exists_i0_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The full output for the nine existing theorems audited by `Audit/Tower.lean` is:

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

The exact headline Lean type is at [I0Tower.lean:90](/root/.identitymd/work/d75d0eb8-8ec6-4d33-8c52-b96703037ad5/1836eefe-ba09-4143-ae0e-e9777dd90403/MagicResearch/I0Tower.lean:90); no theorem remains unchecked in the requested compilation and replay. The proof does rely on classical choice, within the allowed axiom list. The tower is represented by integer coordinate tuples satisfying successively stronger congruences; it is not a construction of Gaussian primes, an integer grid, or a global magic square.

The required target check `test -s docs/audit/tower.md && grep -q '^VERDICT: ' docs/audit/tower.md` is run after this report is written. Detailed command exit codes and the calculation script output are recorded in the accompanying `result.json` notes.

VERDICT: sound with limits
