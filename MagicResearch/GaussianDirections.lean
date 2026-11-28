import MagicResearch.Center

/-!
# Gaussian directions modulo 11

Canonical coordinates for `Z[i]/11` are pairs of `Fin 11`.  This module proves
an integer criterion for `(a + bi)/(a - bi)` to be one of `1, -1, i, -i`.
Only the standard Lean release and the trunk Center module are required.
-/

namespace MagicResearch.GaussianDirections

/-- A canonical residue, including for negative integers. -/
def residue (a : Int) : Fin 11 := ⟨(a % 11).toNat, by omega⟩

/-- Canonical Gaussian coordinates modulo 11. -/
abbrev Gaussian := Fin 11 × Fin 11

/-- Reduction of an arbitrary integral Gaussian number. -/
def reduce (a b : Int) : Gaussian := (residue a, residue b)

/-- Gaussian multiplication, with all coordinate operations modulo 11. -/
def mul (z w : Gaussian) : Gaussian :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Gaussian conjugation. -/
def conj (z : Gaussian) : Gaussian := (z.1, -z.2)

/-- The norm in the scalar residue field. -/
def norm (z : Gaussian) : Fin 11 := z.1 * z.1 + z.2 * z.2

/-- Scalar reciprocal in `Fin 11`, extended by `invScalar 0 = 0`. -/
def invScalar (x : Fin 11) : Fin 11 :=
  match x.val with
  | 1 => 1 | 2 => 6 | 3 => 4 | 4 => 3 | 5 => 9
  | 6 => 2 | 7 => 8 | 8 => 7 | 9 => 5 | 10 => 10 | _ => 0

/-- Gaussian reciprocal, extended by zero at zero. -/
def inv (z : Gaussian) : Gaussian :=
  (z.1 * invScalar (norm z), -z.2 * invScalar (norm z))

/-- The finite-coordinate quotient `z / conjugate z`. -/
def direction (z : Gaussian) : Gaussian := mul z (inv (conj z))

/-- The quotient `(a + bi)/(a - bi)` modulo 11. -/
def quotient (a b : Int) : Gaussian := direction (reduce a b)

/-- The four Gaussian units, as canonical coordinate pairs. -/
def IsUnitDirection (g : Gaussian) : Prop :=
  g = (1, 0) ∨ g = (10, 0) ∨ g = (0, 1) ∨ g = (0, 10)

instance (g : Gaussian) : Decidable (IsUnitDirection g) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

theorem residue_eq_zero_iff (a : Int) : residue a = 0 ↔ (11 : Int) ∣ a := by
  rw [Int.dvd_iff_emod_eq_zero]
  constructor
  · intro h
    have := congrArg Fin.val h
    change (a % 11).toNat = 0 at this
    omega
  · intro h
    apply Fin.ext
    change (a % 11).toNat = 0
    omega

theorem residue_add (a b : Int) : residue (a + b) = residue a + residue b := by
  apply Fin.ext
  change ((a + b) % 11).toNat = ((a % 11).toNat + (b % 11).toNat) % 11
  omega

theorem residue_neg (a : Int) : residue (-a) = -residue a := by
  apply Fin.ext
  change ((-a) % 11).toNat = (11 - (a % 11).toNat) % 11
  omega

theorem residue_sub (a b : Int) : residue (a - b) = residue a - residue b := by
  apply Fin.ext
  change ((a - b) % 11).toNat = ((11 - (b % 11).toNat) + (a % 11).toNat) % 11
  omega

theorem residue_mul (a b : Int) : residue (a * b) = residue a * residue b := by
  apply Fin.ext
  change ((a * b) % 11).toNat = ((a % 11).toNat * (b % 11).toNat) % 11
  rw [Int.mul_emod, Int.toNat_emod (Int.mul_nonneg (Int.emod_nonneg _ (by decide))
    (Int.emod_nonneg _ (by decide))) (by decide),
    Int.toNat_mul (Int.emod_nonneg _ (by decide)) (Int.emod_nonneg _ (by decide))]
  rfl

theorem reduce_conjugate (a b : Int) : reduce a (-b) = conj (reduce a b) := by
  simp [reduce, conj, residue_neg]

theorem norm_reduce (a b : Int) : norm (reduce a b) = residue (a ^ 2 + b ^ 2) := by
  simp [norm, reduce, Int.pow_succ, residue_add, residue_mul]

theorem norm_reduce_ne_zero (a b : Int) (h : ¬ (11 : Int) ∣ a ^ 2 + b ^ 2) :
    norm (reduce a b) ≠ 0 := by
  intro hz
  exact h ((residue_eq_zero_iff _).mp ((norm_reduce a b).symm.trans hz))

theorem invScalar_spec : ∀ x : Fin 11, x ≠ 0 → x * invScalar x = 1 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inv_spec (z : Gaussian) (h : norm z ≠ 0) : mul z (inv z) = (1, 0) := by
  have table : ∀ a b : Fin 11, norm (a, b) ≠ 0 →
      mul (a, b) (inv (a, b)) = (1, 0) := by decide
  exact table z.1 z.2 h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem direction_eq_iff (z g : Gaussian) (h : norm z ≠ 0) :
    direction z = g ↔ mul g (conj z) = z := by
  have table : ∀ a b c d : Fin 11, norm (a, b) ≠ 0 →
      (direction (a, b) = (c, d) ↔ mul (c, d) (conj (a, b)) = (a, b)) := by decide
  exact table z.1 z.2 g.1 g.2 h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem direction_four_values (z : Gaussian) (h : norm z ≠ 0) :
    (direction z = (1, 0) ↔ z.2 = 0) ∧
    (direction z = (10, 0) ↔ z.1 = 0) ∧
    (direction z = (0, 1) ↔ z.1 - z.2 = 0) ∧
    (direction z = (0, 10) ↔ z.1 + z.2 = 0) := by
  have table : ∀ a b : Fin 11, norm (a, b) ≠ 0 →
      (direction (a, b) = (1, 0) ↔ b = 0) ∧
      (direction (a, b) = (10, 0) ↔ a = 0) ∧
      (direction (a, b) = (0, 1) ↔ a - b = 0) ∧
      (direction (a, b) = (0, 10) ↔ a + b = 0) := by decide
  exact table z.1 z.2 h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem direction_criterion (z : Gaussian) (h : norm z ≠ 0) :
    IsUnitDirection (direction z) ↔ z.1 * z.2 * (z.1 * z.1 - z.2 * z.2) = 0 := by
  have table : ∀ a b : Fin 11, norm (a, b) ≠ 0 →
      (IsUnitDirection (direction (a, b)) ↔ a * b * (a * a - b * b) = 0) := by decide
  exact table z.1 z.2 h

/-- The quotient is characterized by the denominator-cleared equation.
In particular this proves existence and uniqueness, for arbitrary integers. -/
theorem quotient_eq_iff (a b : Int) (h : ¬ (11 : Int) ∣ a ^ 2 + b ^ 2)
    (g : Gaussian) : quotient a b = g ↔ mul g (reduce a (-b)) = reduce a b := by
  rw [reduce_conjugate]
  exact direction_eq_iff _ _ (norm_reduce_ne_zero a b h)

/-- Each of the four possible unit directions has its own integer criterion. -/
theorem quotient_four_values (a b : Int) (h : ¬ (11 : Int) ∣ a ^ 2 + b ^ 2) :
    (quotient a b = (1, 0) ↔ (11 : Int) ∣ b) ∧
    (quotient a b = (10, 0) ↔ (11 : Int) ∣ a) ∧
    (quotient a b = (0, 1) ↔ (11 : Int) ∣ a - b) ∧
    (quotient a b = (0, 10) ↔ (11 : Int) ∣ a + b) := by
  have t := direction_four_values (reduce a b) (norm_reduce_ne_zero a b h)
  simpa only [quotient, reduce, ← residue_sub, ← residue_add,
    residue_eq_zero_iff] using t

/-- The Gaussian-coordinate criterion, with no restriction on the integer
representatives other than the invertibility of their norm modulo 11. -/
theorem quotient_criterion (a b : Int) (h : ¬ (11 : Int) ∣ a ^ 2 + b ^ 2) :
    IsUnitDirection (quotient a b) ↔ (11 : Int) ∣ a * b * (a ^ 2 - b ^ 2) := by
  calc
    IsUnitDirection (quotient a b) ↔ residue (a * b * (a ^ 2 - b ^ 2)) = 0 := by
      simpa [quotient, reduce, residue_mul, residue_sub, Int.pow_succ] using
        direction_criterion (reduce a b) (norm_reduce_ne_zero a b h)
    _ ↔ (11 : Int) ∣ a * b * (a ^ 2 - b ^ 2) := residue_eq_zero_iff _

/-- A composition-friendly version: the input is any solution of
`g * (a, -b) = (a, b)` in the canonical residue coordinates. -/
theorem equation_criterion (a b : Int) (g : Gaussian)
    (h : ¬ (11 : Int) ∣ a ^ 2 + b ^ 2)
    (hg : mul g (reduce a (-b)) = reduce a b) :
    IsUnitDirection g ↔ (11 : Int) ∣ a * b * (a ^ 2 - b ^ 2) := by
  rw [← (quotient_eq_iff a b h g).mpr hg]
  exact quotient_criterion a b h

/-- Existence of a unit-direction solution of the denominator-cleared equation. -/
theorem exists_unit_equation_iff (a b : Int) (h : ¬ (11 : Int) ∣ a ^ 2 + b ^ 2) :
    (∃ g : Gaussian, IsUnitDirection g ∧ mul g (reduce a (-b)) = reduce a b) ↔
    (11 : Int) ∣ a * b * (a ^ 2 - b ^ 2) := by
  constructor
  · rintro ⟨g, hu, hg⟩
    exact (equation_criterion a b g h hg).mp hu
  · intro hd
    exact ⟨quotient a b, (quotient_criterion a b h).mpr hd,
      (quotient_eq_iff a b h _).mp rfl⟩

/-- The four units of the integral Gaussian ring. -/
inductive GaussianUnit where
  | one | negOne | i | negI
  deriving DecidableEq

/-- Multiplication of integral coordinates by a Gaussian unit. -/
def associate (u : GaussianUnit) (a b : Int) : Int × Int :=
  match u with
  | .one => (a, b)
  | .negOne => (-a, -b)
  | .i => (-b, a)
  | .negI => (b, -a)

/-- All associates and conjugate associates. `c = true` conjugates first. -/
def transform (u : GaussianUnit) (c : Bool) (a b : Int) : Int × Int :=
  associate u a (if c then -b else b)

/-- None of the eight choices changes the integral norm. -/
theorem transform_norm (u : GaussianUnit) (c : Bool) (a b : Int) :
    (transform u c a b).1 ^ 2 + (transform u c a b).2 ^ 2 = a ^ 2 + b ^ 2 := by
  cases u <;> cases c <;> simp [transform, associate, Int.neg_pow, Int.add_comm]

/-- The obstruction polynomial itself is unchanged by a unit multiple. -/
theorem associate_polynomial (u : GaussianUnit) (a b : Int) :
    (associate u a b).1 * (associate u a b).2 *
      ((associate u a b).1 ^ 2 - (associate u a b).2 ^ 2) =
      a * b * (a ^ 2 - b ^ 2) := by
  cases u <;>
    simp [associate, Int.neg_pow, Int.mul_sub, Int.neg_mul, Int.mul_neg,
      Int.mul_comm, Int.mul_assoc] <;> omega

/-- Conjugation can negate the polynomial, so its divisibility is invariant. -/
theorem transform_dvd (u : GaussianUnit) (c : Bool) (a b : Int) :
    (11 : Int) ∣ (transform u c a b).1 * (transform u c a b).2 *
      ((transform u c a b).1 ^ 2 - (transform u c a b).2 ^ 2) ↔
    (11 : Int) ∣ a * b * (a ^ 2 - b ^ 2) := by
  unfold transform
  rw [associate_polynomial]
  cases c <;> simp [Int.neg_pow, Int.mul_neg, Int.neg_mul, Int.dvd_neg]

/-- The same criterion holds for every associate and conjugate associate. -/
theorem transform_criterion (a b : Int) (h : ¬ (11 : Int) ∣ a ^ 2 + b ^ 2)
    (u : GaussianUnit) (c : Bool) :
    IsUnitDirection (quotient (transform u c a b).1 (transform u c a b).2) ↔
    (11 : Int) ∣ a * b * (a ^ 2 - b ^ 2) := by
  have hn : ¬ (11 : Int) ∣ (transform u c a b).1 ^ 2 +
      (transform u c a b).2 ^ 2 := by simpa only [transform_norm] using h
  exact (quotient_criterion _ _ hn).trans (transform_dvd u c a b)

/-- Passing the direction test is independent of all unit and conjugation choices. -/
theorem transform_invariant (a b : Int) (h : ¬ (11 : Int) ∣ a ^ 2 + b ^ 2)
    (u : GaussianUnit) (c : Bool) :
    IsUnitDirection (quotient (transform u c a b).1 (transform u c a b).2) ↔
    IsUnitDirection (quotient a b) :=
  (transform_criterion a b h u c).trans (quotient_criterion a b h).symm

/-- Choice invariance with an externally supplied denominator-cleared quotient. -/
theorem transform_equation_criterion (a b : Int)
    (h : ¬ (11 : Int) ∣ a ^ 2 + b ^ 2) (u : GaussianUnit) (c : Bool) (g : Gaussian)
    (hg : mul g (reduce (transform u c a b).1 (-(transform u c a b).2)) =
      reduce (transform u c a b).1 (transform u c a b).2) :
    IsUnitDirection g ↔ (11 : Int) ∣ a * b * (a ^ 2 - b ^ 2) := by
  have hn : ¬ (11 : Int) ∣ (transform u c a b).1 ^ 2 +
      (transform u c a b).2 ^ 2 := by simpa only [transform_norm] using h
  exact (equation_criterion _ _ g hn hg).trans (transform_dvd u c a b)

private theorem bounds_of_sq_le_five (a : Int) (h : a ^ 2 ≤ 5) : -2 ≤ a ∧ a ≤ 2 := by
  have hs : a * a ≤ 5 := by simpa [Int.pow_succ] using h
  constructor
  · by_cases ha : -2 ≤ a
    · exact ha
    · have hm := Int.mul_self_le_mul_self (a := 3) (b := -a) (by decide) (by omega)
      simp only [Int.neg_mul_neg] at hm
      omega
  · by_cases ha : a ≤ 2
    · exact ha
    · have hm := Int.mul_self_le_mul_self (a := 3) (b := a) (by decide) (by omega)
      omega

/-- The named four choices exhaust all integral Gaussian units: this version
allows callers to supply arbitrary integer unit coordinates. -/
theorem integral_unit_cases (u v : Int) (h : u ^ 2 + v ^ 2 = 1) :
    (u = 1 ∧ v = 0) ∨ (u = -1 ∧ v = 0) ∨
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = -1) := by
  have hu := bounds_of_sq_le_five u (by have := Int.sq_nonneg v; omega)
  have hv := bounds_of_sq_le_five v (by have := Int.sq_nonneg u; omega)
  have cu : u = -2 ∨ u = -1 ∨ u = 0 ∨ u = 1 ∨ u = 2 := by omega
  have cv : v = -2 ∨ v = -1 ∨ v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases cu with rfl | rfl | rfl | rfl | rfl <;>
    rcases cv with rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide

/-- Invariance for multiplication by any integral Gaussian number of norm one. -/
theorem unit_mul_criterion (a b u v : Int)
    (h : ¬ (11 : Int) ∣ a ^ 2 + b ^ 2) (hu : u ^ 2 + v ^ 2 = 1) :
    IsUnitDirection (quotient (u * a - v * b) (u * b + v * a)) ↔
    (11 : Int) ∣ a * b * (a ^ 2 - b ^ 2) := by
  rcases integral_unit_cases u v hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [transform, associate] using transform_criterion a b h .one false
  · simpa [transform, associate] using transform_criterion a b h .negOne false
  · simpa [transform, associate] using transform_criterion a b h .i false
  · simpa [transform, associate] using transform_criterion a b h .negI false

/-- Every integer representation of 5 fails the divisibility test. -/
theorem norm_five_not_dvd (a b : Int) (h : a ^ 2 + b ^ 2 = 5) :
    ¬ (11 : Int) ∣ a * b * (a ^ 2 - b ^ 2) := by
  have ha := bounds_of_sq_le_five a (by have := Int.sq_nonneg b; omega)
  have hb := bounds_of_sq_le_five b (by have := Int.sq_nonneg a; omega)
  have ca : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have cb : b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ca with rfl | rfl | rfl | rfl | rfl <;>
    rcases cb with rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide

/-- No representation of norm 5 has a unit direction, with all signs and
coordinate orders included in the universal quantifiers. -/
theorem norm_five_fails (a b : Int) (h : a ^ 2 + b ^ 2 = 5) :
    ¬ IsUnitDirection (quotient a b) := by
  have hn : ¬ (11 : Int) ∣ a ^ 2 + b ^ 2 := by rw [h]; decide
  intro hu
  exact norm_five_not_dvd a b h ((quotient_criterion a b hn).mp hu)

/-- The norm-5 obstruction also excludes any unit solution of the equation. -/
theorem norm_five_no_unit_equation (a b : Int) (h : a ^ 2 + b ^ 2 = 5) :
    ¬ ∃ g : Gaussian, IsUnitDirection g ∧ mul g (reduce a (-b)) = reduce a b := by
  have hn : ¬ (11 : Int) ∣ a ^ 2 + b ^ 2 := by rw [h]; decide
  intro hg
  exact norm_five_not_dvd a b h ((exists_unit_equation_iff a b hn).mp hg)

/-- `61 = 5² + 6²` passes; its quotient is `-i`. -/
theorem representation_61_passes :
    (5 : Int) ^ 2 + 6 ^ 2 = 61 ∧ ¬ (11 : Int) ∣ 61 ∧
    IsUnitDirection (quotient 5 6) ∧ quotient 5 6 = (0, 10) := by decide

/-- `101 = 10² + 1²` passes; its quotient is also `-i`. -/
theorem representation_101_passes :
    (10 : Int) ^ 2 + 1 ^ 2 = 101 ∧ ¬ (11 : Int) ∣ 101 ∧
    IsUnitDirection (quotient 10 1) ∧ quotient 10 1 = (0, 10) := by decide

end MagicResearch.GaussianDirections
