import MagicResearch.DigitTower
import MagicResearch.I0Linear

/-!
# The digit tower instantiated with the I0 residuals

`DigitTower` lifts an abstract residual map along one deterministic 11-adic
branch, given a seed at modulus 121 and a first-order rule. `I0Linear` supplies
the actual residual map `F` (three norm-minus-one residuals and the two coupled
imaginary-part residuals), the seed `(1,77,1,22,1,44)` and the first-order rule
at the identity `(1,0,1,0,1,0)`. This module joins them.

The headline theorem `exists_i0_tower` gives one compatible 11-adic branch of the
norm-one system with signs `(+,+,−,+)`. It does not give Gaussian primes, an
integer grid, or a magic square of squares; the problem stays open.
-/

namespace MagicResearch.I0Tower

/-- `I0Linear.correction` with the coordinates of `h` is the DigitTower shift
direction `h`, as soon as the sixth coordinate of `h` is zero. -/
theorem shift_eq (x : Fin 6 → Int) (m : Int) (h : Fin 6 → Int) (h5 : h 5 = 0) :
    (fun i => x i + m * I0Linear.correction (h 0) (h 1) (h 2) (h 3) (h 4) i) =
      DigitTower.shift x m h := by
  funext i
  rcases i with ⟨k, hk⟩
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · show x 5 + m * 0 = x 5 + m * h 5
    rw [h5]

/-- `I0Linear.linearTerm` is `DigitTower.linear` in the coordinates `(a,u,b,v,c)`. -/
theorem linearTerm_eq (h : Fin 6 → Int) (j : Fin 5) :
    I0Linear.linearTerm (h 0) (h 1) (h 2) (h 3) (h 4) j = DigitTower.linear h j := by
  rcases j with ⟨k, hk⟩
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The I0 residual map satisfies the abstract first-order hypothesis at the seed. -/
theorem first_order_tower : DigitTower.FirstOrder I0Linear.F I0Linear.seed := by
  intro x m h hx hm h5 j
  have hx' : ∀ i, Linear.Congruent 11 (x i) (I0Linear.identity i) :=
    fun i => Linear.Congruent.trans (hx i) (I0Linear.seed_identity i)
  have step := I0Linear.first_order hx' hm (h 0) (h 1) (h 2) (h 3) (h 4) j
  rw [shift_eq x m h h5, linearTerm_eq h j] at step
  have eq : I0Linear.F (DigitTower.shift x m h) j -
        (I0Linear.F x j + m * DigitTower.linear h j) =
      I0Linear.F (DigitTower.shift x m h) j - I0Linear.F x j - m * DigitTower.linear h j := by
    omega
  rw [eq]
  exact step

/-- The seed lies in the DigitTower base class `(1,0,1,0,1,0)` modulo 11. -/
theorem seed_class : DigitTower.Congruent 11 I0Linear.seed DigitTower.base := by
  have identity_base : ∀ i : Fin 6, I0Linear.identity i = DigitTower.base i := by
    decide
  intro i
  rw [← identity_base i]
  exact I0Linear.seed_identity i

/-- All five I0 residuals vanish at the seed modulo 121. -/
theorem seed_vanishes : DigitTower.Vanishes I0Linear.F 121 I0Linear.seed := by
  intro j
  have h := I0Linear.seed_F j
  unfold Linear.Congruent at h
  rwa [Int.sub_zero] at h

theorem seedValues_valuation_one :
    ∀ c : Fin 4, (11 : Int) ∣ I0Linear.seedValues c ∧ ¬ (121 : Int) ∣ I0Linear.seedValues c := by
  decide

theorem seedValues_separated :
    ∀ c d : Fin 4, c ≠ d →
      ¬ (121 : Int) ∣ I0Linear.seedValues c - I0Linear.seedValues d ∧
      ¬ (121 : Int) ∣ I0Linear.seedValues c + I0Linear.seedValues d := by
  decide

/-- Any point congruent to the seed modulo 121 has the seed's imaginary parts
modulo 121. -/
theorem V_of_congruent {x : Fin 6 → Int} (hx : ∀ i, (121 : Int) ∣ x i - I0Linear.seed i)
    (c : Fin 4) : (121 : Int) ∣ I0Linear.V x c - I0Linear.seedValues c :=
  Linear.Congruent.trans (I0Linear.V_congr hx c) (I0Linear.seed_V c)

/-- One compatible 11-adic branch of the I0 norm-one system, starting at the seed. -/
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
        ¬ (121 : Int) ∣ I0Linear.V (X n) c + I0Linear.V (X n) d) := by
  obtain ⟨X, h0, hF, hstep, hseed, _⟩ :=
    DigitTower.exists_compatible_tower seed_class seed_vanishes first_order_tower
  refine ⟨X, h0, ?_, fun n => hF n 3, fun n => hF n 4, hstep, ?_, ?_⟩
  · intro n s
    rcases s with ⟨k, hk⟩
    have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact hF n 0
    · exact hF n 1
    · exact hF n 2
  · intro n c
    have hv := V_of_congruent (hseed n) c
    have hs := seedValues_valuation_one c
    generalize I0Linear.V (X n) c = a at hv ⊢
    generalize I0Linear.seedValues c = s at hv hs
    omega
  · intro n c d hcd
    have hc := V_of_congruent (hseed n) c
    have hd := V_of_congruent (hseed n) d
    have hs := seedValues_separated c d hcd
    generalize I0Linear.V (X n) c = a at hc ⊢
    generalize I0Linear.V (X n) d = b at hd ⊢
    generalize I0Linear.seedValues c = s at hc hs
    generalize I0Linear.seedValues d = t at hd hs
    omega

end MagicResearch.I0Tower
