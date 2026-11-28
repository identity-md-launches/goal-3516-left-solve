import MagicResearch.Center

/-!
# A compatible 11-adic digit tower for five abstract residuals

This module uses only Lean's standard library. The polynomial-specific work is
encapsulated in `FirstOrder`: a later module can instantiate it for its residual
map without changing the digit induction. Congruences mean divisibility in `Int`.
No assertion about a rational or integral magic square follows from this local
lifting theorem.
-/

namespace MagicResearch.DigitTower

abbrev Point := Fin 6 → Int
abbrev Errors := Fin 5 → Int

/-- Componentwise congruence, with the difference oriented as `x - y`. -/
def Congruent (m : Int) (x y : Point) : Prop :=
  ∀ i, m ∣ x i - y i

/-- All five residuals vanish modulo `m`. -/
def Vanishes (F : Point → Errors) (m : Int) (x : Point) : Prop :=
  ∀ j, m ∣ F x j

/-- The residue class `(1,0,1,0,1,0)` modulo 11. -/
def base : Point := fun i => if i.val % 2 = 0 then 1 else 0

/-- Translate by a multiple of an integer direction. -/
def shift (x : Point) (m : Int) (h : Point) : Point :=
  fun i => x i + m * h i

/-- The five linear increments for `h = (a,u,b,v,c,0)`. -/
def linear (h : Point) : Errors := fun j =>
  match j.val with
  | 0 => 2 * h 0
  | 1 => 2 * h 2
  | 2 => 2 * h 4
  | 3 => 10 * h 1 + 2 * h 3
  | _ => -6 * h 1 + 6 * h 3

/-- The only analytic hypothesis: the componentwise first-order congruence
at every point congruent to the seed modulo 11, for steps divisible by 11.
Only directions whose sixth coordinate is zero are required. -/
def FirstOrder (F : Point → Errors) (seed : Point) : Prop :=
  ∀ (x : Point) (m : Int) (h : Point),
    Congruent 11 x seed → 11 ∣ m → h 5 = 0 →
    ∀ j, 11 * m ∣ F (shift x m h) j - (F x j + m * linear h j)

/-- Canonical digits in `[0,11)` for the real and imaginary corrections.
The coordinate order is `(a,u,b,v,c,0)`. -/
def correction (E : Errors) : Point := fun i =>
  match i.val with
  | 0 => (-6 * E 0) % 11
  | 1 => (2 * (-6 * E 3 + 2 * E 4)) % 11
  | 2 => (-6 * E 1) % 11
  | 3 => (2 * (-6 * E 3 - 10 * E 4)) % 11
  | 4 => (-6 * E 2) % 11
  | _ => 0

/-- These are actual base-11 digits, including a fixed zero sixth digit. -/
theorem correction_digits (E : Errors) :
    (∀ i, 0 ≤ correction E i ∧ correction E i < 11) ∧ correction E 5 = 0 := by
  constructor
  · intro i
    unfold correction
    split <;> omega
  · rfl

/-- The inverse formulas cancel each of the five errors modulo 11.
In particular, the last two coordinates use the inverse of
`[[10,2],[-6,6]]`, whose determinant is 72 and inverse determinant is 2 mod 11. -/
theorem correction_cancels (E : Errors) :
    ∀ j, (11 : Int) ∣ E j + linear (correction E) j := by
  intro j
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
    have bound := j.isLt
    omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · change (11 : Int) ∣ E 0 + 2 * ((-6 * E 0) % 11)
    omega
  · change (11 : Int) ∣ E 1 + 2 * ((-6 * E 1) % 11)
    omega
  · change (11 : Int) ∣ E 2 + 2 * ((-6 * E 2) % 11)
    omega
  · change (11 : Int) ∣ E 3 +
      (10 * ((2 * (-6 * E 3 + 2 * E 4)) % 11) +
       2 * ((2 * (-6 * E 3 - 10 * E 4)) % 11))
    omega
  · change (11 : Int) ∣ E 4 +
      (-6 * ((2 * (-6 * E 3 + 2 * E 4)) % 11) +
       6 * ((2 * (-6 * E 3 - 10 * E 4)) % 11))
    omega

/-- The error vector is exact integer division whenever `Vanishes F m x`. -/
def errors (F : Point → Errors) (m : Int) (x : Point) : Errors :=
  fun j => F x j / m

/-- A deterministic lift; no choice of a new solution is made at each level. -/
def lift (F : Point → Errors) (m : Int) (x : Point) : Point :=
  shift x m (correction (errors F m x))

theorem shift_congruent (x : Point) (m : Int) (h : Point) :
    Congruent m (shift x m h) x := by
  intro i
  have eq : shift x m h i - x i = m * h i := by
    unfold shift
    omega
  rw [eq]
  exact Int.dvd_mul_right m (h i)

theorem congruent_trans {m : Int} {x y z : Point}
    (hxy : Congruent m x y) (hyz : Congruent m y z) : Congruent m x z := by
  intro i
  have h := Int.dvd_add (hxy i) (hyz i)
  have eq : x i - y i + (y i - z i) = x i - z i := by omega
  rwa [eq] at h

theorem congruent_of_dvd {m k : Int} {x y : Point}
    (hm : m ∣ k) (h : Congruent k x y) : Congruent m x y :=
  fun i => Int.dvd_trans hm (h i)

/-- One step improves precision from `m` to `11*m`, and changes the point
only by multiples of `m`. No positivity or nonzero assumption on `m` is needed. -/
theorem lift_spec {F : Point → Errors} {seed x : Point} {m : Int}
    (first : FirstOrder F seed) (hx : Congruent 11 x seed)
    (hm : 11 ∣ m) (zero : Vanishes F m x) :
    Vanishes F (11 * m) (lift F m x) ∧ Congruent m (lift F m x) x := by
  constructor
  · intro j
    have taylor := first x m (correction (errors F m x)) hx hm
      (correction_digits (errors F m x)).2 j
    have cancel := correction_cancels (errors F m x) j
    have scaled : 11 * m ∣ m * (errors F m x j + linear (correction (errors F m x)) j) := by
      have h := Int.mul_dvd_mul_left m cancel
      simpa only [Int.mul_comm m 11] using h
    have exact_error : m * errors F m x j = F x j :=
      Int.mul_ediv_cancel_of_dvd (zero j)
    rw [Int.mul_add, exact_error] at scaled
    have total := Int.dvd_add taylor scaled
    have eq :
        (F (lift F m x) j - (F x j + m * linear (correction (errors F m x)) j)) +
          (F x j + m * linear (correction (errors F m x)) j) = F (lift F m x) j := by
      omega
    exact eq ▸ total
  · exact shift_congruent x m (correction (errors F m x))

/-- Precision at stage `n`, starting at 121 rather than 11. -/
def modulus (n : Nat) : Int := (11 : Int) ^ (n + 2)

theorem modulus_succ (n : Nat) : modulus (n + 1) = 11 * modulus n := by
  exact Int.pow_succ' 11 (n + 2)

theorem seed_modulus_dvd (n : Nat) : (121 : Int) ∣ modulus n := by
  refine ⟨(11 : Int) ^ n, ?_⟩
  rw [modulus, Int.pow_add]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  omega

theorem eleven_dvd_modulus (n : Nat) : (11 : Int) ∣ modulus n :=
  Int.dvd_trans (by omega : (11 : Int) ∣ 121) (seed_modulus_dvd n)

/-- One sequence, defined by recursion using the explicit correction digits. -/
def tower (F : Point → Errors) (seed : Point) : Nat → Point
  | 0 => seed
  | n + 1 => lift F (modulus n) (tower F seed n)

/-- Simultaneous induction establishes solvability, seed preservation, and
compatibility for the same deterministic sequence. -/
theorem tower_spec {F : Point → Errors} {seed : Point}
    (zero : Vanishes F 121 seed) (first : FirstOrder F seed) :
    (tower F seed 0 = seed) ∧
    (∀ n, Vanishes F (modulus n) (tower F seed n)) ∧
    (∀ n, Congruent (modulus n) (tower F seed (n + 1)) (tower F seed n)) ∧
    (∀ n, Congruent 121 (tower F seed n) seed) := by
  have induction : ∀ n, Vanishes F (modulus n) (tower F seed n) ∧
      Congruent 121 (tower F seed n) seed := by
    intro n
    induction n with
    | zero =>
      constructor
      · exact zero
      · intro i
        simpa only [tower, Int.sub_self] using Int.dvd_zero 121
    | succ n ih =>
      have hx := congruent_of_dvd (by omega : (11 : Int) ∣ 121) ih.2
      have step := lift_spec first hx (eleven_dvd_modulus n) ih.1
      constructor
      · rw [modulus_succ]
        exact step.1
      · exact congruent_trans (congruent_of_dvd (seed_modulus_dvd n) step.2) ih.2
  refine ⟨rfl, fun n => (induction n).1, ?_, fun n => (induction n).2⟩
  intro n
  exact (lift_spec first
    (congruent_of_dvd (by omega : (11 : Int) ∣ 121) (induction n).2)
    (eleven_dvd_modulus n) (induction n).1).2

/-- Public interface for a later residual-polynomial module. A seed in the
specified mod-11 class with residuals zero mod 121 and the first-order rule
produces ONE compatible tower, preserving the seed mod 121 at every level. -/
theorem exists_compatible_tower {F : Point → Errors} {seed : Point}
    (seed_class : Congruent 11 seed base)
    (zero : Vanishes F 121 seed) (first : FirstOrder F seed) :
    ∃ X : Nat → Point,
      X 0 = seed ∧
      (∀ n j, (11 : Int) ^ (n + 2) ∣ F (X n) j) ∧
      (∀ n i, (11 : Int) ^ (n + 2) ∣ X (n + 1) i - X n i) ∧
      (∀ n i, (121 : Int) ∣ X n i - seed i) ∧
      (∀ n, Congruent 11 (X n) base) := by
  have spec := tower_spec zero first
  refine ⟨tower F seed, spec.1, spec.2.1, spec.2.2.1, spec.2.2.2, ?_⟩
  intro n
  exact congruent_trans
    (congruent_of_dvd (by omega : (11 : Int) ∣ 121) (spec.2.2.2 n)) seed_class

#print axioms correction_digits
#print axioms correction_cancels
#print axioms correction
#print axioms shift_congruent
#print axioms congruent_trans
#print axioms congruent_of_dvd
#print axioms lift_spec
#print axioms lift
#print axioms modulus_succ
#print axioms seed_modulus_dvd
#print axioms eleven_dvd_modulus
#print axioms tower_spec
#print axioms tower
#print axioms exists_compatible_tower

end MagicResearch.DigitTower
