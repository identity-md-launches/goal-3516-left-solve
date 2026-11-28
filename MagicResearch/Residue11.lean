/-!
# The exact mod-11 locus for class I0:0000/0101/0110

This module uses only Lean core (no Mathlib). It works in `F₁₁[i] = F₁₁ × F₁₁`, where a pair
`(a, b)` stands for `a + b i` and multiplication uses `i² = -1`. The local-index matrix of the class
has these rows for the generators `p, q, r`:

* `p : (-1, -2, -2, -2)`
* `q : (-1,  1, -1,  1)`
* `r : (-1,  1,  1, -1)`

For column `c` put `V c = Im ∏_s g_s^(2 J s c)`. Negative powers of a norm-one point are powers of
its conjugate, which is its inverse.

Main results:

* `norm_one_iff`: there are exactly 12 norm-one pairs over `Fin 11`, listed in `normOne`.
* `inMu4_iff`: the four points `(1,0), (10,0), (0,1), (0,10)` are exactly the pairs of norm one
  whose fourth power is `1`.
* `residue_locus`: for norm-one `p, q, r`, a choice of four independent signs and an edge order
  with `v_edgeA = v0 + v1` and `v_edgeB = v0 - v1` exists iff each of `p, q, r` is one of those
  four points.
* `solutions_eq_mu4Triples` and `solutions_length`: among all `12³` norm-one triples, the solutions
  are exactly the `4³ = 64` triples drawn from the four points.

The finite checks are kernel-reduced by `decide +kernel`. No `native_decide` is used.
-/

namespace MagicResearch.Residue11

/-- Residues modulo 11. -/
abbrev F := Fin 11

/-- `(a, b)` stands for `a + b i` in `F₁₁[i]`. -/
abbrev G := F × F

/-- The norm `a² + b²`. -/
def norm (x : G) : F := x.1 * x.1 + x.2 * x.2

/-- Gaussian multiplication modulo 11. -/
def mul (x y : G) : G := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Conjugation `a + b i ↦ a - b i`. For norm-one points this is the inverse. -/
def conj (x : G) : G := (x.1, -x.2)

/-- Natural powers. -/
def npow (x : G) : Nat → G
  | 0 => (1, 0)
  | n + 1 => mul (npow x n) x

/-- Integer powers. A negative exponent uses the conjugate, which is the inverse on norm one. -/
def zpow (x : G) : Int → G
  | Int.ofNat k => npow x k
  | Int.negSucc k => npow (conj x) (k + 1)

/-- The local-index matrix `J` (rows `p, q, r`; columns corner₀, corner₁, edge₂, edge₃). -/
def J (s : Fin 3) (c : Fin 4) : Int :=
  match s.val, c.val with
  | 0, 0 => -1
  | 0, _ => -2
  | 1, 0 => -1
  | 1, 2 => -1
  | 1, _ => 1
  | _, 0 => -1
  | _, 3 => -1
  | _, _ => 1

/-- The column product `W c = ∏_s g_s^(2 J s c)` for generators `p, q, r`. -/
def W (p q r : G) (c : Fin 4) : G :=
  mul (mul (zpow p (2 * J 0 c)) (zpow q (2 * J 1 c))) (zpow r (2 * J 2 c))

/-- The column value `V c = Im (W c)`. -/
def V (p q r : G) (c : Fin 4) : F := (W p q r c).2

/-- The sign attached to a Boolean: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : F := if b then 1 else -1

/-- `x = a + b` and `y = a - b`. -/
abbrev Rel (a b x y : F) : Prop := x = a + b ∧ y = a - b

/-- With signs `e0 … e3` applied to the four column values, the edge relations hold in the edge
order selected by `sw` (`false`: edges 2 then 3, `true`: edges 3 then 2). -/
abbrev EdgeRel (v : Fin 4 → F) (e0 e1 e2 e3 sw : Bool) : Prop :=
  (sw = false ∧ Rel (sgn e0 * v 0) (sgn e1 * v 1) (sgn e2 * v 2) (sgn e3 * v 3)) ∨
  (sw = true ∧ Rel (sgn e0 * v 0) (sgn e1 * v 1) (sgn e3 * v 3) (sgn e2 * v 2))

/-- The signed predicate: some four independent signs and some edge order satisfy
`v_edgeA = v0 + v1` and `v_edgeB = v0 - v1`. -/
abbrev Signed (v : Fin 4 → F) : Prop :=
  ∃ e0 e1 e2 e3 sw : Bool, EdgeRel v e0 e1 e2 e3 sw

/-- Membership in the four-point set `{(1,0), (10,0), (0,1), (0,10)}`. -/
abbrev InMu4 (x : G) : Prop :=
  x = (1, 0) ∨ x = (10, 0) ∨ x = (0, 1) ∨ x = (0, 10)

/-- Existentials over `Bool` are decidable. -/
instance decExistsBool (P : Bool → Prop) [DecidablePred P] : Decidable (∃ b, P b) :=
  if h : P false then isTrue ⟨false, h⟩
  else if h' : P true then isTrue ⟨true, h'⟩
  else isFalse (fun ⟨b, hb⟩ =>
    match b, hb with
    | false, hb => h hb
    | true, hb => h' hb)

/-- The twelve norm-one pairs over `Fin 11`. -/
def normOne : List G :=
  [(0, 1), (0, 10), (1, 0), (3, 5), (3, 6), (5, 3), (5, 8), (6, 3), (6, 8), (8, 5), (8, 6),
    (10, 0)]

/-- The four points of fourth power one, in the order they occur in `normOne`. -/
def mu4 : List G := [(0, 1), (0, 10), (1, 0), (10, 0)]

/-- Classification of all 121 pairs: the norm is one exactly on the twelve listed pairs. -/
theorem norm_one_iff_coords : ∀ a b : F, norm (a, b) = 1 ↔ (a, b) ∈ normOne := by
  decide +kernel

/-- Every norm-one pair is one of the twelve listed pairs, and conversely. -/
theorem norm_one_iff (x : G) : norm x = 1 ↔ x ∈ normOne :=
  norm_one_iff_coords x.1 x.2

theorem normOne_length : normOne.length = 12 := by decide +kernel

theorem inMu4_iff_coords :
    ∀ a b : F, InMu4 (a, b) ↔ (norm (a, b) = 1 ∧ npow (a, b) 4 = (1, 0)) := by
  decide +kernel

/-- The four points are exactly the norm-one pairs whose fourth power is one. -/
theorem inMu4_iff (x : G) : InMu4 x ↔ (norm x = 1 ∧ npow x 4 = (1, 0)) :=
  inMu4_iff_coords x.1 x.2

theorem inMu4_iff_mem_mu4 : ∀ a b : F, InMu4 (a, b) ↔ (a, b) ∈ mu4 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
/-- The finite kernel-checked calculation over the `12³` norm-one triples. -/
theorem locus_on_normOne :
    ∀ p ∈ normOne, ∀ q ∈ normOne, ∀ r ∈ normOne,
      (Signed (V p q r) ↔ (InMu4 p ∧ InMu4 q ∧ InMu4 r)) := by
  decide +kernel

/-- **The exact mod-11 locus.** For norm-one generators `p, q, r` over `Fin 11`, the signed edge
relations are solvable iff each generator lies in `{(1,0), (10,0), (0,1), (0,10)}`. -/
theorem residue_locus (p q r : G) (hp : norm p = 1) (hq : norm q = 1) (hr : norm r = 1) :
    Signed (V p q r) ↔ (InMu4 p ∧ InMu4 q ∧ InMu4 r) :=
  locus_on_normOne p ((norm_one_iff p).1 hp) q ((norm_one_iff q).1 hq) r ((norm_one_iff r).1 hr)

/-- The same locus phrased through fourth powers. -/
theorem residue_locus_pow (p q r : G) (hp : norm p = 1) (hq : norm q = 1) (hr : norm r = 1) :
    Signed (V p q r) ↔
      (npow p 4 = (1, 0) ∧ npow q 4 = (1, 0) ∧ npow r 4 = (1, 0)) := by
  rw [residue_locus p q r hp hq hr, inMu4_iff p, inMu4_iff q, inMu4_iff r]
  exact ⟨fun ⟨⟨_, a⟩, ⟨_, b⟩, ⟨_, c⟩⟩ => ⟨a, b, c⟩,
    fun ⟨a, b, c⟩ => ⟨⟨hp, a⟩, ⟨hq, b⟩, ⟨hr, c⟩⟩⟩

/-- All `12³ = 1728` norm-one triples, in lexicographic order. -/
def allTriples : List (G × G × G) :=
  normOne.flatMap fun p => normOne.flatMap fun q => normOne.map fun r => (p, q, r)

/-- The norm-one triples satisfying the signed predicate. -/
def solutions : List (G × G × G) :=
  allTriples.filter fun t => decide (Signed (V t.1 t.2.1 t.2.2))

/-- All triples drawn from the four points. -/
def mu4Triples : List (G × G × G) :=
  mu4.flatMap fun p => mu4.flatMap fun q => mu4.map fun r => (p, q, r)

set_option maxHeartbeats 0 in
/-- The solutions among all norm-one triples are exactly the triples from the four points. -/
theorem solutions_eq_mu4Triples : solutions = mu4Triples := by
  decide +kernel

theorem mu4Triples_length : mu4Triples.length = 64 := by decide +kernel

/-- Exactly 64 of the 1728 norm-one triples satisfy the signed predicate. -/
theorem solutions_length : solutions.length = 64 := by
  rw [solutions_eq_mu4Triples]
  exact mu4Triples_length

end MagicResearch.Residue11
