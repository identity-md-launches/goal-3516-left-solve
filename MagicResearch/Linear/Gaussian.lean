import MagicResearch.Linear.Polynomial

/-! Gaussian pairs over integers or integer polynomial expressions. -/

namespace MagicResearch.Linear.Gaussian

/-- Real and imaginary coordinates, with `(x,y)` representing `x + yi`. -/
abbrev Pair (R : Type) := R × R

def mul {R : Type} [Mul R] [Sub R] [Add R] (z w : Pair R) : Pair R :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def conj {R : Type} [Neg R] (z : Pair R) : Pair R := (z.1, -z.2)

def norm {R : Type} [Mul R] [Add R] (z : Pair R) : R := z.1 * z.1 + z.2 * z.2

def pow {R : Type} [Mul R] [Sub R] [Add R] [OfNat R 0] [OfNat R 1]
    (z : Pair R) : Nat → Pair R
  | 0 => (1, 0)
  | n + 1 => mul (pow z n) z

/-- A polynomial replacement for integer powers: conjugate for negative exponents.
It represents an inverse power whenever the norm is one modulo the modulus. -/
def signedPow {R : Type} [Mul R] [Sub R] [Add R] [Neg R] [OfNat R 0] [OfNat R 1]
    (z : Pair R) : Int → Pair R
  | .ofNat n => pow z n
  | .negSucc n => pow (conj z) (n + 1)

@[simp] theorem signedPow_neg_two {R : Type}
    [Mul R] [Sub R] [Add R] [Neg R] [OfNat R 0] [OfNat R 1] (z : Pair R) :
    signedPow z (-2) = pow (conj z) 2 := rfl

@[simp] theorem signedPow_neg_four {R : Type}
    [Mul R] [Sub R] [Add R] [Neg R] [OfNat R 0] [OfNat R 1] (z : Pair R) :
    signedPow z (-4) = pow (conj z) 4 := rfl

@[simp] theorem signedPow_two {R : Type}
    [Mul R] [Sub R] [Add R] [Neg R] [OfNat R 0] [OfNat R 1] (z : Pair R) :
    signedPow z 2 = pow z 2 := rfl

def CongruentPair (q : Int) (z w : Pair Int) : Prop :=
  Congruent q z.1 w.1 ∧ Congruent q z.2 w.2

theorem mul_congr {q : Int} {z z' w w' : Pair Int}
    (hz : CongruentPair q z z') (hw : CongruentPair q w w') :
    CongruentPair q (mul z w) (mul z' w') :=
  ⟨(hz.1.mul hw.1).sub (hz.2.mul hw.2), (hz.1.mul hw.2).add (hz.2.mul hw.1)⟩

theorem mul_conj (z : Pair Int) : mul z (conj z) = (norm z, 0) := by
  apply Prod.ext <;> simp only [mul, conj, norm] <;> grind

theorem conj_mul (z : Pair Int) : mul (conj z) z = (norm z, 0) := by
  apply Prod.ext <;> simp only [mul, conj, norm] <;> grind

/-- Conjugation gives both a left and a right inverse modulo `q` at norm one. -/
theorem conj_inverse {q : Int} (z : Pair Int) (hz : Congruent q (norm z) 1) :
    CongruentPair q (mul z (conj z)) (1, 0) ∧
    CongruentPair q (mul (conj z) z) (1, 0) := by
  rw [mul_conj, conj_mul]
  exact ⟨⟨hz, Congruent.refl q 0⟩, ⟨hz, Congruent.refl q 0⟩⟩

private theorem mul_mul_swap (a b c d : Pair Int) :
    mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
  apply Prod.ext <;> simp only [mul] <;> grind

/-- The negative-power convention really supplies the inverse of each
nonnegative power modulo `q` when the norm is one. -/
theorem pow_conj_inverse {q : Int} (z : Pair Int) (hz : Congruent q (norm z) 1)
    (n : Nat) : CongruentPair q (mul (pow z n) (pow (conj z) n)) (1, 0) := by
  induction n with
  | zero => exact ⟨Congruent.refl q 1, Congruent.refl q 0⟩
  | succ n ih =>
    rw [pow, pow, mul_mul_swap]
    have h := mul_congr ih (conj_inverse z hz).1
    simpa only [mul, Int.mul_one, Int.mul_zero, Int.sub_zero, Int.add_zero] using h

def eval (x : Fin n → Int) (z : Pair (Polynomial n)) : Pair Int :=
  (Polynomial.eval x z.1, Polynomial.eval x z.2)

@[simp] theorem eval_mul (x : Fin n → Int) (z w : Pair (Polynomial n)) :
    eval x (mul z w) = mul (eval x z) (eval x w) := rfl

@[simp] theorem eval_conj (x : Fin n → Int) (z : Pair (Polynomial n)) :
    eval x (conj z) = conj (eval x z) := rfl

@[simp] theorem eval_norm (x : Fin n → Int) (z : Pair (Polynomial n)) :
    Polynomial.eval x (norm z) = norm (eval x z) := rfl

@[simp] theorem eval_pow (x : Fin n → Int) (z : Pair (Polynomial n)) (k : Nat) :
    eval x (pow z k) = pow (eval x z) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pow, eval_mul, ih]

@[simp] theorem eval_signedPow (x : Fin n → Int) (z : Pair (Polynomial n)) (k : Int) :
    eval x (signedPow z k) = signedPow (eval x z) k := by
  cases k <;> simp only [signedPow, eval_pow, eval_conj]

end MagicResearch.Linear.Gaussian
