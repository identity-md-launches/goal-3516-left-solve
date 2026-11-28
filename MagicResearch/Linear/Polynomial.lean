import MagicResearch.Center
import Init.Grind
import Init.Data.Int.DivMod.Lemmas

/-!
Integer polynomial congruences and a division-free first-order rule.  The
modulus may be zero or negative; no cancellation or field operations occur.
-/

namespace MagicResearch.Linear

/-- `a ≡ b (mod q)`, expressed by divisibility of the difference. -/
def Congruent (q a b : Int) : Prop := q ∣ a - b

instance (q a b : Int) : Decidable (Congruent q a b) := inferInstanceAs (Decidable (q ∣ a - b))

namespace Congruent

theorem refl (q a : Int) : Congruent q a a := by
  exact ⟨0, by omega⟩

theorem symm {q a b : Int} (h : Congruent q a b) : Congruent q b a := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by grind⟩

theorem trans {q a b c : Int} (h : Congruent q a b) (h' : Congruent q b c) :
    Congruent q a c := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  exact ⟨k + l, by grind⟩

theorem add {q a b c d : Int} (h : Congruent q a b) (h' : Congruent q c d) :
    Congruent q (a + c) (b + d) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  exact ⟨k + l, by grind⟩

theorem neg {q a b : Int} (h : Congruent q a b) : Congruent q (-a) (-b) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by grind⟩

theorem sub {q a b c d : Int} (h : Congruent q a b) (h' : Congruent q c d) :
    Congruent q (a - c) (b - d) := by
  simpa only [Int.sub_eq_add_neg] using h.add h'.neg

theorem mul {q a b c d : Int} (h : Congruent q a b) (h' : Congruent q c d) :
    Congruent q (a * c) (b * d) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  exact ⟨k * c + b * l, by grind⟩

/-- The divisibility convention agrees with equality of integer remainders. -/
theorem iff_emod_eq (q a b : Int) : Congruent q a b ↔ a % q = b % q := by
  exact Int.dvd_iff_emod_eq_zero.trans Int.emod_eq_emod_iff_emod_sub_eq_zero.symm

end Congruent

/-- A small syntax for integer polynomials; it needs no external algebra library. -/
inductive Polynomial (n : Nat) where
  | const : Int → Polynomial n
  | var : Fin n → Polynomial n
  | add : Polynomial n → Polynomial n → Polynomial n
  | neg : Polynomial n → Polynomial n
  | mul : Polynomial n → Polynomial n → Polynomial n
  deriving Repr

namespace Polynomial

instance : Add (Polynomial n) := ⟨.add⟩
instance : Neg (Polynomial n) := ⟨.neg⟩
instance : Sub (Polynomial n) := ⟨fun p q => .add p (.neg q)⟩
instance : Mul (Polynomial n) := ⟨.mul⟩
instance (k : Nat) : OfNat (Polynomial n) k := ⟨.const k⟩

/-- Evaluation as an integer polynomial function. -/
def eval (x : Fin n → Int) : Polynomial n → Int
  | .const a => a
  | .var i => x i
  | .add p q => eval x p + eval x q
  | .neg p => -eval x p
  | .mul p q => eval x p * eval x q

/-- Directional derivative, using only the sum and product rules. -/
def differential (x h : Fin n → Int) : Polynomial n → Int
  | .const _ => 0
  | .var i => h i
  | .add p q => differential x h p + differential x h q
  | .neg p => -differential x h p
  | .mul p q => differential x h p * eval x q + eval x p * differential x h q

@[simp] theorem eval_const (x : Fin n → Int) (a : Int) : eval x (.const a) = a := rfl
@[simp] theorem eval_var (x : Fin n → Int) (i : Fin n) : eval x (.var i) = x i := rfl
@[simp] theorem eval_add (x : Fin n → Int) (p q : Polynomial n) :
    eval x (p + q) = eval x p + eval x q := rfl
@[simp] theorem eval_neg (x : Fin n → Int) (p : Polynomial n) :
    eval x (-p) = -eval x p := rfl
@[simp] theorem eval_sub (x : Fin n → Int) (p q : Polynomial n) :
    eval x (p - q) = eval x p - eval x q := rfl
@[simp] theorem eval_mul (x : Fin n → Int) (p q : Polynomial n) :
    eval x (p * q) = eval x p * eval x q := rfl
@[simp] theorem eval_nat (x : Fin n → Int) (k : Nat) :
    eval x (OfNat.ofNat k) = (k : Int) := rfl

@[simp] theorem eval_zero (x : Fin n → Int) : eval x (0 : Polynomial n) = 0 := rfl
@[simp] theorem eval_one (x : Fin n → Int) : eval x (1 : Polynomial n) = 1 := rfl

@[simp] theorem differential_const (x h : Fin n → Int) (a : Int) :
    differential x h (.const a) = 0 := rfl
@[simp] theorem differential_var (x h : Fin n → Int) (i : Fin n) :
    differential x h (.var i) = h i := rfl
@[simp] theorem differential_add (x h : Fin n → Int) (p q : Polynomial n) :
    differential x h (p + q) = differential x h p + differential x h q := rfl
@[simp] theorem differential_neg (x h : Fin n → Int) (p : Polynomial n) :
    differential x h (-p) = -differential x h p := rfl
@[simp] theorem differential_sub (x h : Fin n → Int) (p q : Polynomial n) :
    differential x h (p - q) = differential x h p - differential x h q := rfl
@[simp] theorem differential_mul (x h : Fin n → Int) (p q : Polynomial n) :
    differential x h (p * q) = differential x h p * eval x q + eval x p * differential x h q := rfl
@[simp] theorem differential_zero (x h : Fin n → Int) :
    differential x h (0 : Polynomial n) = 0 := rfl
@[simp] theorem differential_one (x h : Fin n → Int) :
    differential x h (1 : Polynomial n) = 0 := rfl

theorem eval_congr (p : Polynomial n) {q : Int} {x y : Fin n → Int}
    (h : ∀ i, Congruent q (x i) (y i)) : Congruent q (eval x p) (eval y p) := by
  induction p with
  | const a => exact Congruent.refl q a
  | var i => exact h i
  | add p r hp hr => exact hp.add hr
  | neg p hp => exact hp.neg
  | mul p r hp hr => exact hp.mul hr

private theorem first_order_mul {q m a a₀ a' da b b₀ b' db : Int}
    (hm : q ∣ m) (ha : Congruent q a a₀) (hb : Congruent q b b₀)
    (ha' : Congruent (q * m) (a' - a) (m * da))
    (hb' : Congruent (q * m) (b' - b) (m * db)) :
    Congruent (q * m) (a' * b' - a * b) (m * (da * b₀ + a₀ * db)) := by
  obtain ⟨k, hk⟩ := hm
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  obtain ⟨t, ht⟩ := ha'
  obtain ⟨u, hu⟩ := hb'
  refine ⟨da * s + r * db + t * b + a * u + k * da * db +
    m * da * u + m * t * db + q * m * t * u, ?_⟩
  grind

/-- If `q ∣ m` and `x ≡ e (mod q)`, the error after the linear term
at `e` is divisible by `q*m`.  This also covers `m = 0`. -/
theorem first_order (p : Polynomial n) {q m : Int} (e x h : Fin n → Int)
    (hm : q ∣ m) (hx : ∀ i, Congruent q (x i) (e i)) :
    Congruent (q * m)
      (eval (fun i => x i + m * h i) p - eval x p)
      (m * differential e h p) := by
  induction p with
  | const a => exact ⟨0, by simp [eval, differential]⟩
  | var i => exact ⟨0, by simp only [eval, differential]; omega⟩
  | add p r hp hr =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hr
    exact ⟨a + b, by simp only [eval, differential]; grind⟩
  | neg p hp =>
    obtain ⟨a, ha⟩ := hp
    exact ⟨-a, by simp only [eval, differential]; grind⟩
  | mul p r hp hr =>
    exact first_order_mul hm (p.eval_congr hx) (r.eval_congr hx) hp hr

end Polynomial
end MagicResearch.Linear
