import MagicResearch.Linear.Gaussian
import Init.Data.Fin.Lemmas

/-!
# First-order rule for the class I0:0000/0101/0110

The coordinates of `x : Fin 6 → Int` are `(xp,yp,xq,yq,xr,yr)`.
Negative exponents use conjugate powers, so all expressions are integer
polynomials.  `Gaussian.conj_inverse` and `Gaussian.pow_conj_inverse` justify
this convention at norm one modulo any integer modulus.

The main interface is `V`, `F`, `V_congr`, `first_order`, `seed_F`, and `seed_V`.
Only Lean's standard release and the merged Center module are imported.
-/

namespace MagicResearch.I0Linear

open Linear
open Linear.Gaussian

def vec4 {R : Type} (a b c d : R) (i : Fin 4) : R :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def vec5 {R : Type} (a b c d e : R) (i : Fin 5) : R :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def vec6 {R : Type} (a b c d e f : R) (i : Fin 6) : R :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

/-- The rows are `p,q,r`; the columns are `0,1,2,3`. -/
def J (s : Fin 3) : Fin 4 → Int :=
  match s.val with
  | 0 => vec4 (-1) (-2) (-2) (-2)
  | 1 => vec4 (-1) 1 (-1) 1
  | _ => vec4 (-1) 1 1 (-1)

/-- Group six coordinates into three Gaussian pairs. -/
def g {R : Type} (x : Fin 6 → R) (s : Fin 3) : Pair R :=
  (x ⟨2 * s.val, by omega⟩, x ⟨2 * s.val + 1, by omega⟩)

/-- The ordered product `∏ s, g_s^(2 J_sc)`, without division. -/
def W {R : Type} [Mul R] [Sub R] [Add R] [Neg R] [OfNat R 0] [OfNat R 1]
    (x : Fin 6 → R) (c : Fin 4) : Pair R :=
  mul (mul (signedPow (g x 0) (2 * J 0 c)) (signedPow (g x 1) (2 * J 1 c)))
    (signedPow (g x 2) (2 * J 2 c))

/-- The four imaginary parts, in the original column order. -/
def V (x : Fin 6 → Int) (c : Fin 4) : Int := (W x c).2

/-- Three norm-minus-one residuals, followed by the two coupled residuals. -/
def F (x : Fin 6 → Int) : Fin 5 → Int :=
  vec5 (norm (g x 0) - 1) (norm (g x 1) - 1) (norm (g x 2) - 1)
    (-V x 2 - V x 0 - V x 1) (V x 3 - V x 0 + V x 1)

/-- Polynomial syntax certifying that `V` preserves every coordinate congruence. -/
def vPolynomial (c : Fin 4) : Polynomial 6 := (W Polynomial.var c).2

/-- Polynomial syntax for the five residuals. -/
def fPolynomial : Fin 5 → Polynomial 6 :=
  vec5 (norm (g Polynomial.var 0) - 1) (norm (g Polynomial.var 1) - 1)
    (norm (g Polynomial.var 2) - 1)
    (-vPolynomial 2 - vPolynomial 0 - vPolynomial 1)
    (vPolynomial 3 - vPolynomial 0 + vPolynomial 1)

@[simp] theorem eval_g (x : Fin 6 → Int) (s : Fin 3) :
    Gaussian.eval x (g Polynomial.var s) = g x s := rfl

@[simp] theorem eval_vPolynomial (x : Fin 6 → Int) (c : Fin 4) :
    Polynomial.eval x (vPolynomial c) = V x c := by
  have h : Gaussian.eval x (W Polynomial.var c) = W x c := by
    simp only [W, Gaussian.eval_mul, Gaussian.eval_signedPow, eval_g]
  exact congrArg Prod.snd h

@[simp] theorem eval_fPolynomial (x : Fin 6 → Int) (i : Fin 5) :
    Polynomial.eval x (fPolynomial i) = F x i := by
  rcases i with ⟨i, hi⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    simp [fPolynomial, F, vec5]

/-- The polynomial `V` preserves coordinate congruences for every modulus. -/
theorem V_congr {q : Int} {x y : Fin 6 → Int}
    (h : ∀ i, Congruent q (x i) (y i)) :
    ∀ c, Congruent q (V x c) (V y c) := by
  intro c
  simpa only [eval_vPolynomial] using (vPolynomial c).eval_congr h

theorem F_congr {q : Int} {x y : Fin 6 → Int}
    (h : ∀ i, Congruent q (x i) (y i)) :
    ∀ j, Congruent q (F x j) (F y j) := by
  intro j
  simpa only [eval_fPolynomial] using (fPolynomial j).eval_congr h

/-- The identity triple `(1,0,1,0,1,0)`. -/
def identity : Fin 6 → Int := vec6 1 0 1 0 1 0

/-- The five free correction coordinates; the last imaginary coordinate is fixed. -/
def correction (a u b v c : Int) : Fin 6 → Int := vec6 a u b v c 0

/-- The directional derivative of `F` at the identity, in the five free directions. -/
def linearTerm (a u b v c : Int) : Fin 5 → Int :=
  vec5 (2 * a) (2 * b) (2 * c) (10 * u + 2 * v) (-6 * u + 6 * v)

/-- The exact Jacobian calculation at the identity, over the integers. -/
theorem differential_F (a u b v c : Int) (j : Fin 5) :
    Polynomial.differential identity (correction a u b v c) (fPolynomial j) =
      linearTerm a u b v c j := by
  rcases j with ⟨j, hj⟩
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    simp [fPolynomial, vPolynomial, W, J, g,
      Gaussian.pow, Gaussian.mul, Gaussian.conj, Gaussian.norm,
      identity, correction, linearTerm, vec4, vec5, vec6,
      show (3 : Fin 6).val = 3 from rfl,
      show (4 : Fin 6).val = 4 from rfl] <;> omega

/-- The requested first-order rule, componentwise modulo `11*m`.
No norm hypothesis on `x` is needed, and `m` need not be positive. -/
theorem first_order {x : Fin 6 → Int} {m : Int}
    (hx : ∀ i, Congruent 11 (x i) (identity i)) (hm : 11 ∣ m)
    (a u b v c : Int) :
    ∀ j, Congruent (11 * m)
      (F (fun i => x i + m * correction a u b v c i) j - F x j)
      (m * linearTerm a u b v c j) := by
  intro j
  simpa only [eval_fPolynomial, differential_F] using
    (fPolynomial j).first_order identity x (correction a u b v c) hm hx

/-- The initial point for the lift at modulus `121`. -/
def seed : Fin 6 → Int := vec6 1 77 1 22 1 44

def seedValues : Fin 4 → Int := vec4 77 66 99 11

theorem seed_identity : ∀ i, Congruent 11 (seed i) (identity i) := by
  decide

theorem seed_F : ∀ j, Congruent 121 (F seed j) 0 := by
  decide

theorem seed_V : ∀ c, Congruent 121 (V seed c) (seedValues c) := by
  decide

end MagicResearch.I0Linear
