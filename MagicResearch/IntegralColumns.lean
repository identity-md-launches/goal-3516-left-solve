import MagicResearch.Center

/-!
# Class I0:0000/0101/0110: integral columns of a magic grid, reduced mod 11

This module starts from an actual grid `m : Fin 3 → Fin 3 → Nat` with
`HasMagicSum m t`, the premise of the merged `MagicResearch.Center` module. The grid's
center is `C = e²` with `e = p²qr` and `11 ∤ e`, and there are Gaussian integers `π_s`
with `N(π_s) = s` for `s = p, q, r`.

*Membership* in class I0:0000/0101/0110 (`InClassI0`) is defined only by integer
witnesses. For each of the four columns `c` (two corner pairs, then two edge pairs,
in either corner order and either edge order) there are integers `A c`, `B c` whose
squares are the two cells of that opposite pair, in either orientation (that is, up to
conjugating the column). There is also a Gaussian unit `u c` with

  `(A + B) + (A − B) i = 2 u ∏_s π_s^(k_s + J_sc) · conj(π_s)^(k_s − J_sc)`,

where `k = (2,1,1)` and `J` has rows `(−1,−2,−2,−2), (−1,1,−1,1), (−1,1,1,−1)`.
Conjugating a row `π_s` is covered because the theorem quantifies over every
choice of `π` with the stated norms.

Over `ℤ`, put `α = C − m00` and `β = C − m02`. The line sums give
`m01 − C = α + β`, `m10 − C = α − β` and `m12 − C = β − α` (`offsets_from_lines`).

For `g_s = π_s / conj(π_s)` in `Fin 11 × Fin 11` (the field `F₁₂₁ = ℤ[i]/11`), put
`V c = Im ∏_s g_s^(2 J_sc)`. The main theorem `class_columns_mod11` cancels `e²` and
proves that there are signs giving `v₂ = v₀ + v₁` and `v₃ = v₀ − v₁`, or the same
relations with columns 2 and 3 exchanged, where `v_c = ±V c`.

The premise `HasMagicSum m t` is what a Mathlib wrapper `Grid.hasMagicSum` produces
from the upstream statement. It expands each `Fin 3` row and column sum with
`Fin.sum_univ_three`; the diagonals already have the required form.

Only core Lean is used (`grind`, `omega`, `decide`); there is no `native_decide`.
-/

namespace MagicResearch
namespace IntegralColumns

/-! ## Reduction of integers mod 11 -/

/-- The ring map `ℤ → ℤ/11 = Fin 11`. -/
def toF (z : Int) : Fin 11 := @Int.cast (Fin 11) Lean.Grind.Ring.intCast z

theorem toF_add (x y : Int) : toF (x + y) = toF x + toF y := by unfold toF; grind
theorem toF_sub (x y : Int) : toF (x - y) = toF x - toF y := by unfold toF; grind
theorem toF_mul (x y : Int) : toF (x * y) = toF x * toF y := by unfold toF; grind
theorem toF_neg (x : Int) : toF (-x) = -toF x := by unfold toF; grind

theorem toF_ne_zero {x : Int} (h : ¬ (11 : Int) ∣ x) : toF x ≠ 0 := by
  unfold toF
  intro h0
  rw [Lean.Grind.IsCharP.intCast_eq_zero_iff 11] at h0
  omega

/-- Cancellation of a nonzero factor in the field `Fin 11`. -/
theorem fin11_cancel : ∀ a b c : Fin 11, a ≠ 0 → a * b = a * c → b = c := by decide

theorem fin11_sq_ne_zero : ∀ a : Fin 11, a ≠ 0 → a * a ≠ 0 := by decide

/-! ## Gaussian integers -/

/-- Gaussian integers `re + im·i`. -/
structure GInt where
  re : Int
  im : Int

namespace GInt

def mul (x y : GInt) : GInt := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : GInt) : GInt := ⟨x.re, -x.im⟩
def norm (x : GInt) : Int := x.re * x.re + x.im * x.im
def one : GInt := ⟨1, 0⟩
def sq (x : GInt) : GInt := mul x x

def pow (x : GInt) : Nat → GInt
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- The Gaussian units `1, i, −1, −i`. -/
def unit (u : Fin 4) : GInt :=
  match u.val with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

end GInt

/-! ## The residue field `ℤ[i]/11 = F₁₂₁` as `Fin 11 × Fin 11` -/

abbrev G11 := Fin 11 × Fin 11

namespace G11

def mul (x y : G11) : G11 := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def conj (x : G11) : G11 := (x.1, -x.2)
def norm (x : G11) : Fin 11 := x.1 * x.1 + x.2 * x.2
def smul (a : Fin 11) (x : G11) : G11 := (a * x.1, a * x.2)
def one : G11 := (1, 0)
def sq (x : G11) : G11 := mul x x

def pow (x : G11) : Nat → G11
  | 0 => one
  | n + 1 => mul (pow x n) x

def fpow (a : Fin 11) : Nat → Fin 11
  | 0 => 1
  | n + 1 => fpow a n * a

/-- Inverse in `F₁₂₁`: `x⁻¹ = N(x)⁹ · conj x`, because `N(x)¹⁰ = 1` when `N(x) ≠ 0`. -/
def inv (x : G11) : G11 := smul (fpow (norm x) 9) (conj x)

/-- Integer powers; negative exponents go through `inv`. -/
def zpow (x : G11) (j : Int) : G11 :=
  if 0 ≤ j then pow x j.toNat else pow (inv x) (-j).toNat

theorem sq_mul3 (x y z : G11) :
    sq (mul (mul x y) z) = mul (mul (sq x) (sq y)) (sq z) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  obtain ⟨z1, z2⟩ := z
  simp only [sq, mul, Prod.mk.injEq]
  constructor <;> grind

theorem smul_mul3 (a b c : Fin 11) (x y z : G11) :
    mul (mul (smul a x) (smul b y)) (smul c z) = smul (a * b * c) (mul (mul x y) z) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  obtain ⟨z1, z2⟩ := z
  simp only [smul, mul, Prod.mk.injEq]
  constructor <;> grind

end G11

/-- Reduction `ℤ[i] → F₁₂₁`. -/
def red (z : GInt) : G11 := (toF z.re, toF z.im)

theorem red_mul (x y : GInt) : red (GInt.mul x y) = G11.mul (red x) (red y) := by
  simp only [red, GInt.mul, G11.mul, toF_sub, toF_add, toF_mul]

theorem red_conj (x : GInt) : red (GInt.conj x) = G11.conj (red x) := by
  simp only [red, GInt.conj, G11.conj, toF_neg]

theorem red_pow (x : GInt) (n : Nat) : red (GInt.pow x n) = G11.pow (red x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [GInt.pow, G11.pow, red_mul, ih]

theorem red_sq (x : GInt) : red (GInt.sq x) = G11.sq (red x) := red_mul x x

theorem red_norm (x : GInt) : toF (GInt.norm x) = G11.norm (red x) := by
  simp only [GInt.norm, G11.norm, red, toF_add, toF_mul]

/-! ## The class data -/

/-- `k = (2, 1, 1)` for `e = p²qr`. -/
def kexp (s : Fin 3) : Nat := if s.val = 0 then 2 else 1

/-- The local-index matrix `J` of class I0:0000/0101/0110
(rows `p, q, r`; columns corner₀, corner₁, edge₂, edge₃). -/
def J (s : Fin 3) (c : Fin 4) : Int :=
  match s.val, c.val with
  | 0, 0 => -1
  | 0, _ => -2
  | 1, 0 => -1
  | 1, 1 => 1
  | 1, 2 => -1
  | 1, _ => 1
  | _, 0 => -1
  | _, 1 => 1
  | _, 2 => 1
  | _, _ => -1

/-- Exponent of `π_s`: `k_s + J_sc`. -/
def ePlus (s : Fin 3) (c : Fin 4) : Nat := ((kexp s : Int) + J s c).toNat
/-- Exponent of `conj π_s`: `k_s − J_sc`. -/
def eMinus (s : Fin 3) (c : Fin 4) : Nat := ((kexp s : Int) - J s c).toNat

/-- The truncations in `ePlus` and `eMinus` are exact, since `|J_sc| ≤ k_s`. -/
theorem exponents_spec : ∀ s c,
    (ePlus s c : Int) = kexp s + J s c ∧ (eMinus s c : Int) = kexp s - J s c := by decide

/-- `π_s^(k_s+J_sc) · conj(π_s)^(k_s−J_sc)`. -/
def factor (π : Fin 3 → GInt) (s : Fin 3) (c : Fin 4) : GInt :=
  GInt.mul (GInt.pow (π s) (ePlus s c)) (GInt.pow (GInt.conj (π s)) (eMinus s c))

/-- The column product `∏_s π_s^(k_s+J_sc) conj(π_s)^(k_s−J_sc)`. -/
def column (π : Fin 3 → GInt) (c : Fin 4) : GInt :=
  GInt.mul (GInt.mul (factor π 0 c) (factor π 1 c)) (factor π 2 c)

/-- `g_s = π_s / conj(π_s)` in `F₁₂₁`. -/
def gq (π : Fin 3 → GInt) (s : Fin 3) : G11 :=
  G11.mul (red (π s)) (G11.inv (G11.conj (red (π s))))

/-- `W_c = ∏_s g_s^(2 J_sc)`. -/
def W (π : Fin 3 → GInt) (c : Fin 4) : G11 :=
  G11.mul (G11.mul (G11.zpow (gq π 0) (2 * J 0 c)) (G11.zpow (gq π 1) (2 * J 1 c)))
    (G11.zpow (gq π 2) (2 * J 2 c))

/-- `V_c = Im W_c ∈ Fin 11`. -/
def V (π : Fin 3 → GInt) (c : Fin 4) : Fin 11 := (W π c).2

/-- Sign: `sgnF true x = −x`, `sgnF false x = x`. -/
def sgnF (b : Bool) (x : Fin 11) : Fin 11 := if b then -x else x

/-- High cell of each opposite pair in the reference order:
corners `(m22, m00)`, `(m20, m02)`, edges `(m01, m21)`, `(m10, m12)`. -/
def pairHi (m : Fin 3 → Fin 3 → Nat) (j : Fin 4) : Nat :=
  match j.val with
  | 0 => m 2 2
  | 1 => m 2 0
  | 2 => m 0 1
  | _ => m 1 0

/-- Low cell of each opposite pair in the reference order. -/
def pairLo (m : Fin 3 → Fin 3 → Nat) (j : Fin 4) : Nat :=
  match j.val with
  | 0 => m 0 0
  | 1 => m 0 2
  | 2 => m 2 1
  | _ => m 1 2

/-- Which opposite pair sits in column `c`, given the corner order `cs` and edge order `es`. -/
def slot (cs es : Bool) (c : Fin 4) : Fin 4 :=
  match c.val with
  | 0 => if cs then 1 else 0
  | 1 => if cs then 0 else 1
  | 2 => if es then 3 else 2
  | _ => if es then 2 else 3

/-- Membership of a grid in class I0:0000/0101/0110 for the Gaussian integers `π`,
defined solely by integer witnesses `A c, B c` for the four opposite root pairs. -/
def InClassI0 (m : Fin 3 → Fin 3 → Nat) (π : Fin 3 → GInt) : Prop :=
  ∃ (cs es : Bool) (A B : Fin 4 → Int) (u : Fin 4 → Fin 4), ∀ c : Fin 4,
    ((A c ^ 2 = (pairHi m (slot cs es c) : Int) ∧ B c ^ 2 = (pairLo m (slot cs es c) : Int)) ∨
     (A c ^ 2 = (pairLo m (slot cs es c) : Int) ∧ B c ^ 2 = (pairHi m (slot cs es c) : Int))) ∧
    A c + B c = 2 * (GInt.mul (GInt.unit (u c)) (column π c)).re ∧
    A c - B c = 2 * (GInt.mul (GInt.unit (u c)) (column π c)).im

/-- The high cell placed in each column, for each corner order `cs` and edge order `es`. -/
theorem pairHi_slot (m : Fin 3 → Fin 3 → Nat) (cs es : Bool) :
    pairHi m (slot cs es 0) = (if cs then m 2 0 else m 2 2) ∧
    pairHi m (slot cs es 1) = (if cs then m 2 2 else m 2 0) ∧
    pairHi m (slot cs es 2) = (if es then m 1 0 else m 0 1) ∧
    pairHi m (slot cs es 3) = (if es then m 0 1 else m 1 0) := by
  cases cs <;> cases es <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Integer part -/

/-- The line sums express all offsets through `α = C − m00` and `β = C − m02`. -/
theorem offsets_from_lines {m : Fin 3 → Fin 3 → Nat} {t : Nat} (h : HasMagicSum m t) :
    (m 0 1 : Int) - m 1 1 = ((m 1 1 : Int) - m 0 0) + ((m 1 1 : Int) - m 0 2) ∧
    (m 1 0 : Int) - m 1 1 = ((m 1 1 : Int) - m 0 0) - ((m 1 1 : Int) - m 0 2) ∧
    (m 1 2 : Int) - m 1 1 = ((m 1 1 : Int) - m 0 2) - ((m 1 1 : Int) - m 0 0) ∧
    (m 2 2 : Int) - m 1 1 = (m 1 1 : Int) - m 0 0 ∧
    (m 2 0 : Int) - m 1 1 = (m 1 1 : Int) - m 0 2 ∧
    (m 2 1 : Int) - m 1 1 = -(((m 1 1 : Int) - m 0 0) + ((m 1 1 : Int) - m 0 2)) := by
  have := center_and_opposite_pairs h
  have := h.row0
  have := h.col0
  omega

/-- Integer column identity: if `A² = C + D`, `B² = C − D` and
`(A+B) + (A−B)i = 2uQ`, then `D = ±Im(Q²)`. -/
theorem offset_eq_im_sq (A B C D : Int) (Q : GInt) (u : Fin 4)
    (hA : A ^ 2 = C + D) (hB : B ^ 2 = C - D)
    (h1 : A + B = 2 * (GInt.mul (GInt.unit u) Q).re)
    (h2 : A - B = 2 * (GInt.mul (GInt.unit u) Q).im) :
    D = (GInt.sq Q).im ∨ D = -(GInt.sq Q).im := by
  have key : 2 * D = (A + B) * (A - B) := by grind
  obtain ⟨u, hu⟩ := u
  have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  rcases hu' with rfl | rfl | rfl | rfl <;>
    simp only [GInt.unit, GInt.mul, GInt.sq] at h1 h2 ⊢ <;> grind

/-! ## Finite part: the factor identity in `F₁₂₁` -/

/-- For every `x ∈ F₁₂₁` with `N(x) ≠ 0` and every entry of the class,
`(x^(k+J) conj(x)^(k−J))² = N(x)^(2k) · (x / conj x)^(2J)`. -/
theorem factor_sq_mod11 : ∀ (s : Fin 3) (c : Fin 4) (a b : Fin 11), G11.norm (a, b) ≠ 0 →
    G11.sq (G11.mul (G11.pow (a, b) (ePlus s c)) (G11.pow (G11.conj (a, b)) (eMinus s c))) =
    G11.smul (G11.fpow (G11.norm (a, b)) (2 * kexp s))
      (G11.zpow (G11.mul (a, b) (G11.inv (G11.conj (a, b)))) (2 * J s c)) := by
  decide

theorem red_factor_sq (π : Fin 3 → GInt) (s : Fin 3) (c : Fin 4)
    (hn : toF (GInt.norm (π s)) ≠ 0) :
    G11.sq (red (factor π s c)) =
      G11.smul (G11.fpow (toF (GInt.norm (π s))) (2 * kexp s))
        (G11.zpow (gq π s) (2 * J s c)) := by
  rw [red_norm] at hn ⊢
  simp only [factor, red_mul, red_pow, red_conj, gq]
  exact factor_sq_mod11 s c (red (π s)).1 (red (π s)).2 hn

/-- Mod 11, the square of a column product is `e² · W_c`. -/
theorem red_column_sq (π : Fin 3 → GInt) (p q r e : Int) (c : Fin 4)
    (he : e = p ^ 2 * q * r) (h11 : ¬ (11 : Int) ∣ e)
    (hp : GInt.norm (π 0) = p) (hq : GInt.norm (π 1) = q) (hr : GInt.norm (π 2) = r) :
    G11.sq (red (column π c)) = G11.smul (toF e * toF e) (W π c) := by
  have hE := toF_ne_zero h11
  have hEe : toF e = toF p * toF p * toF q * toF r := by
    rw [he, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, toF_mul, toF_mul, toF_mul]
  have hp0 : toF p ≠ 0 := by intro h0; apply hE; rw [hEe, h0]; grind
  have hq0 : toF q ≠ 0 := by intro h0; apply hE; rw [hEe, h0]; grind
  have hr0 : toF r ≠ 0 := by intro h0; apply hE; rw [hEe, h0]; grind
  simp only [column, red_mul]
  rw [G11.sq_mul3, red_factor_sq π 0 c (by rw [hp]; exact hp0),
    red_factor_sq π 1 c (by rw [hq]; exact hq0), red_factor_sq π 2 c (by rw [hr]; exact hr0),
    G11.smul_mul3, hp, hq, hr, hEe]
  have k0 : ∀ x : Fin 11, G11.fpow x (2 * kexp 0) = x * x * x * x := fun x => by
    show 1 * x * x * x * x = x * x * x * x; grind
  have k1 : ∀ x : Fin 11, G11.fpow x (2 * kexp 1) = x * x := fun x => by
    show 1 * x * x = x * x; grind
  have k2 : ∀ x : Fin 11, G11.fpow x (2 * kexp 2) = x * x := fun x => by
    show 1 * x * x = x * x; grind
  rw [k0, k1, k2]
  simp only [W]
  congr 1
  grind

/-! ## Main theorem -/

theorem sgnF_mul (b : Bool) (E x : Fin 11) : sgnF b (E * x) = E * sgnF b x := by
  cases b <;> simp only [sgnF] <;> grind

theorem sgnF_not (b : Bool) (x : Fin 11) : sgnF (!b) x = -sgnF b x := by
  cases b <;> simp only [sgnF, Bool.not_true, Bool.not_false] <;> grind

/-- Each column offset is `±e² V_c` mod 11. -/
theorem column_offset_mod11 {m : Fin 3 → Fin 3 → Nat} {t : Nat} (h : HasMagicSum m t)
    (π : Fin 3 → GInt) (p q r e : Int)
    (he : e = p ^ 2 * q * r) (h11 : ¬ (11 : Int) ∣ e)
    (hp : GInt.norm (π 0) = p) (hq : GInt.norm (π 1) = q) (hr : GInt.norm (π 2) = r)
    (j c : Fin 4) (A B : Int) (u : Fin 4)
    (hcell : (A ^ 2 = (pairHi m j : Int) ∧ B ^ 2 = (pairLo m j : Int)) ∨
             (A ^ 2 = (pairLo m j : Int) ∧ B ^ 2 = (pairHi m j : Int)))
    (h1 : A + B = 2 * (GInt.mul (GInt.unit u) (column π c)).re)
    (h2 : A - B = 2 * (GInt.mul (GInt.unit u) (column π c)).im) :
    ∃ σ : Bool, toF ((pairHi m j : Int) - m 1 1) = toF e * toF e * sgnF σ (V π c) := by
  have hpair : (pairHi m j : Int) + pairLo m j = 2 * (m 1 1 : Int) := by
    have := center_and_opposite_pairs h
    obtain ⟨j, hj⟩ := j
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl | rfl | rfl <;> simp only [pairHi, pairLo] <;> omega
  have hV : toF (GInt.sq (column π c)).im = toF e * toF e * V π c := by
    have := congrArg Prod.snd (red_column_sq π p q r e c he h11 hp hq hr)
    rw [← red_sq] at this
    exact this
  have pos : (pairHi m j : Int) - m 1 1 = (GInt.sq (column π c)).im →
      toF ((pairHi m j : Int) - m 1 1) = toF e * toF e * sgnF false (V π c) := by
    intro hD; rw [hD, hV]; rfl
  have neg : (pairHi m j : Int) - m 1 1 = -(GInt.sq (column π c)).im →
      toF ((pairHi m j : Int) - m 1 1) = toF e * toF e * sgnF true (V π c) := by
    intro hD; rw [hD, toF_neg, hV]; simp only [sgnF, ite_true]; grind
  rcases hcell with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · rcases offset_eq_im_sq A B (m 1 1) ((pairHi m j : Int) - m 1 1) (column π c) u
        (by omega) (by omega) h1 h2 with hD | hD
    · exact ⟨false, pos hD⟩
    · exact ⟨true, neg hD⟩
  · rcases offset_eq_im_sq A B (m 1 1) (-((pairHi m j : Int) - m 1 1)) (column π c) u
        (by omega) (by omega) h1 h2 with hD | hD
    · exact ⟨true, neg (by omega)⟩
    · exact ⟨false, pos (by omega)⟩

/-- Final cancellation of `E = e² ≠ 0` from two linear integer relations. -/
theorem cancel_relations (E x0 x1 x2 x3 : Fin 11) (o0 o1 o2 o3 : Int) (hE : E ≠ 0)
    (h0 : toF o0 = E * x0) (h1 : toF o1 = E * x1) (h2 : toF o2 = E * x2)
    (h3 : toF o3 = E * x3) (hs : o2 = o0 + o1) (hd : o3 = o0 - o1) :
    x2 = x0 + x1 ∧ x3 = x0 - x1 := by
  constructor
  · apply fin11_cancel E _ _ hE
    rw [← h2, hs, toF_add, h0, h1]; grind
  · apply fin11_cancel E _ _ hE
    rw [← h3, hd, toF_sub, h0, h1]; grind

theorem flip_relation (E x : Fin 11) (o : Int) (σ : Bool) (h : toF o = E * sgnF σ x) :
    toF (-o) = E * sgnF (!σ) x := by
  rw [toF_neg, h, sgnF_not]; grind

/-- **Class I0:0000/0101/0110 modulo 11.** Take an actual magic grid with center `e²`,
`e = p²qr`, `11 ∤ e` and `N(π_s) = s`, lying in the class: integer roots witness the
four opposite pairs, in any corner/edge order, any orientation and with any units.
Then there are signs `ε` such that `v_c = ±V_c` satisfy `v₂ = v₀ + v₁, v₃ = v₀ − v₁`,
or the same relations with columns 2 and 3 exchanged. -/
theorem class_columns_mod11 {m : Fin 3 → Fin 3 → Nat} {t : Nat} (h : HasMagicSum m t)
    (π : Fin 3 → GInt) (p q r e : Int)
    (he : e = p ^ 2 * q * r) (_hC : (m 1 1 : Int) = e ^ 2) (h11 : ¬ (11 : Int) ∣ e)
    (hp : GInt.norm (π 0) = p) (hq : GInt.norm (π 1) = q) (hr : GInt.norm (π 2) = r)
    (hcls : InClassI0 m π) :
    ∃ ε : Fin 4 → Bool,
      (sgnF (ε 2) (V π 2) = sgnF (ε 0) (V π 0) + sgnF (ε 1) (V π 1) ∧
        sgnF (ε 3) (V π 3) = sgnF (ε 0) (V π 0) - sgnF (ε 1) (V π 1)) ∨
      (sgnF (ε 3) (V π 3) = sgnF (ε 0) (V π 0) + sgnF (ε 1) (V π 1) ∧
        sgnF (ε 2) (V π 2) = sgnF (ε 0) (V π 0) - sgnF (ε 1) (V π 1)) := by
  obtain ⟨cs, es, A, B, u, hw⟩ := hcls
  have col := fun c : Fin 4 =>
    column_offset_mod11 h π p q r e he h11 hp hq hr (slot cs es c) c (A c) (B c) (u c)
      (hw c).1 (hw c).2.1 (hw c).2.2
  obtain ⟨σ0, h0⟩ := col 0
  obtain ⟨σ1, h1⟩ := col 1
  obtain ⟨σ2, h2⟩ := col 2
  obtain ⟨σ3, h3⟩ := col 3
  have hE : toF e * toF e ≠ 0 := fin11_sq_ne_zero _ (toF_ne_zero h11)
  have L := offsets_from_lines h
  obtain ⟨a0, a1, a2, a3⟩ := pairHi_slot m cs es
  rw [a0] at h0
  rw [a1] at h1
  rw [a2] at h2
  rw [a3] at h3
  cases cs <;> cases es <;>
    simp only [Bool.false_eq_true, ite_true, ite_false] at h0 h1 h2 h3
  · -- reference order: v₂ = v₀ + v₁, v₃ = v₀ − v₁
    refine ⟨fun c => if c.val = 0 then σ0 else if c.val = 1 then σ1
      else if c.val = 2 then σ2 else σ3, Or.inl ?_⟩
    exact cancel_relations _ _ _ _ _ _ _ _ _ hE h0 h1 h2 h3 (by omega) (by omega)
  · -- edges exchanged: v₃ = v₀ + v₁, v₂ = v₀ − v₁
    refine ⟨fun c => if c.val = 0 then σ0 else if c.val = 1 then σ1
      else if c.val = 2 then σ2 else σ3, Or.inr ?_⟩
    exact cancel_relations _ _ _ _ _ _ _ _ _ hE h0 h1 h3 h2 (by omega) (by omega)
  · -- corners exchanged: flip the sign of column 3
    refine ⟨fun c => if c.val = 0 then σ0 else if c.val = 1 then σ1
      else if c.val = 2 then σ2 else !σ3, Or.inl ?_⟩
    exact cancel_relations _ _ _ _ _ _ _ _ _ hE h0 h1 h2
      (flip_relation _ _ _ _ h3) (by omega) (by omega)
  · -- both exchanged: flip the sign of column 2
    refine ⟨fun c => if c.val = 0 then σ0 else if c.val = 1 then σ1
      else if c.val = 2 then !σ2 else σ3, Or.inr ?_⟩
    exact cancel_relations _ _ _ _ _ _ _ _ _ hE h0 h1 h3
      (flip_relation _ _ _ _ h2) (by omega) (by omega)

end IntegralColumns
end MagicResearch
