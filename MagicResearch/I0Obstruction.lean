import MagicResearch.IntegralColumns
import MagicResearch.Residue11
import MagicResearch.GaussianDirections

/-! Composition of the integer column reduction with the exact mod-11 locus.
This excludes one specified Gaussian index class, not the open magic-square problem. -/
namespace MagicResearch.I0Obstruction

open IntegralColumns

/-- The two Boolean sign conventions are opposite. -/
theorem sign_bridge (b : Bool) (x : Fin 11) :
    sgnF b x = Residue11.sgn (!b) * x := by
  cases b <;> simp [sgnF, Residue11.sgn] <;> grind

/-- On norm one, the field inverse is conjugation. -/
theorem inv_eq_conj : ∀ a b : Fin 11, Residue11.norm (a, b) = 1 →
    G11.inv (a, b) = Residue11.conj (a, b) := by decide +kernel

/-- Natural powers agree in the two presentations. -/
theorem pow_bridge (x : G11) (n : Nat) : G11.pow x n = Residue11.npow x n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun y => G11.mul y x) ih

/-- Negative powers agree when the norm is one. -/
theorem zpow_bridge (x : G11) (j : Int) (hx : Residue11.norm x = 1) :
    G11.zpow x j = Residue11.zpow x j := by
  have hi := inv_eq_conj x.1 x.2 hx
  cases j with
  | ofNat n => simpa [G11.zpow, Residue11.zpow] using pow_bridge x n
  | negSucc n =>
    simp only [G11.zpow, Int.negSucc_not_nonneg, ite_false, hi]
    exact pow_bridge (Residue11.conj x) (n + 1)

/-- The two definitions encode the same local-index matrix. -/
theorem J_bridge : ∀ s c, IntegralColumns.J s c = Residue11.J s c := by decide +kernel

/-- The quotient by the conjugate has norm one whenever the norm is invertible. -/
theorem quotient_norm_table : ∀ a b : Fin 11, G11.norm (a, b) ≠ 0 →
    Residue11.norm (G11.mul (a, b) (G11.inv (G11.conj (a, b)))) = 1 := by
  decide +kernel

theorem gq_norm_one (π : Fin 3 → GInt) (s : Fin 3)
    (hn : ¬ (11 : Int) ∣ GInt.norm (π s)) : Residue11.norm (gq π s) = 1 := by
  apply quotient_norm_table
  change G11.norm (red (π s)) ≠ 0
  rw [← red_norm]
  exact toF_ne_zero hn

/-- Equality of column functions, conditional on the three norm-one quotients. -/
theorem V_bridge (π : Fin 3 → GInt)
    (hn : ∀ s, Residue11.norm (gq π s) = 1) :
    IntegralColumns.V π = Residue11.V (gq π 0) (gq π 1) (gq π 2) := by
  funext c
  simp only [IntegralColumns.V, IntegralColumns.W, Residue11.V, Residue11.W,
    J_bridge, zpow_bridge _ _ (hn 0), zpow_bridge _ _ (hn 1), zpow_bridge _ _ (hn 2)]
  rfl

/-- Nondivisibility of the center root implies invertibility of all factor norms. -/
theorem factor_norm_not_dvd (π : Fin 3 → GInt) (p q r e : Int)
    (he : e = p ^ 2 * q * r) (h11 : ¬ (11 : Int) ∣ e)
    (hp : GInt.norm (π 0) = p) (hq : GInt.norm (π 1) = q)
    (hr : GInt.norm (π 2) = r) : ∀ s, ¬ (11 : Int) ∣ GInt.norm (π s) := by
  have hE := toF_ne_zero h11
  have hEe : toF e = toF p * toF p * toF q * toF r := by
    simp only [he, Int.pow_succ, Int.pow_zero, Int.one_mul, toF_mul]
  have hp0 : toF p ≠ 0 := by intro h0; apply hE; rw [hEe, h0]; grind
  have hq0 : toF q ≠ 0 := by intro h0; apply hE; rw [hEe, h0]; grind
  have hr0 : toF r ≠ 0 := by intro h0; apply hE; rw [hEe, h0]; grind
  intro s
  have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  have nz : toF (GInt.norm (π s)) ≠ 0 := by
    rcases hs with rfl | rfl | rfl
    · simpa only [hp] using hp0
    · simpa only [hq] using hq0
    · simpa only [hr] using hr0
  intro hd
  apply nz
  unfold toF
  rw [Lean.Grind.IsCharP.intCast_eq_zero_iff 11]
  exact Int.emod_eq_zero_of_dvd hd

/-- The integer class theorem, transported to the residue-locus sign convention. -/
theorem class_signed {m : Fin 3 → Fin 3 → Nat} {t : Nat} (h : HasMagicSum m t)
    (π : Fin 3 → GInt) (p q r e : Int)
    (he : e = p ^ 2 * q * r) (hC : (m 1 1 : Int) = e ^ 2) (h11 : ¬ (11 : Int) ∣ e)
    (hp : GInt.norm (π 0) = p) (hq : GInt.norm (π 1) = q) (hr : GInt.norm (π 2) = r)
    (hcls : InClassI0 m π) :
    Residue11.Signed (Residue11.V (gq π 0) (gq π 1) (gq π 2)) := by
  have hn := factor_norm_not_dvd π p q r e he h11 hp hq hr
  obtain ⟨ε, hε⟩ := class_columns_mod11 h π p q r e he hC h11 hp hq hr hcls
  rw [V_bridge π (fun s => gq_norm_one π s (hn s))] at hε
  simp only [sign_bridge] at hε
  rcases hε with hε | hε
  · exact ⟨!(ε 0), !(ε 1), !(ε 2), !(ε 3), false, Or.inl ⟨rfl, hε⟩⟩
  · exact ⟨!(ε 0), !(ε 1), !(ε 2), !(ε 3), true, Or.inr ⟨rfl, hε⟩⟩

/-- Finite denominator-cleared direction test, using IntegralColumns' inverse. -/
theorem mu4_polynomial_table : ∀ a b : Fin 11,
    Residue11.InMu4 (G11.mul (a, b) (G11.inv (G11.conj (a, b)))) →
    a * b * (a * a - b * b) = 0 := by decide +kernel

/-- Exactly the hypotheses of `class_columns_mod11` force the divisibility
criterion on every Gaussian factor. -/
theorem class_forces_mu4 {m : Fin 3 → Fin 3 → Nat} {t : Nat} (h : HasMagicSum m t)
    (π : Fin 3 → GInt) (p q r e : Int)
    (he : e = p ^ 2 * q * r) (hC : (m 1 1 : Int) = e ^ 2) (h11 : ¬ (11 : Int) ∣ e)
    (hp : GInt.norm (π 0) = p) (hq : GInt.norm (π 1) = q) (hr : GInt.norm (π 2) = r)
    (hcls : InClassI0 m π) :
    ∀ s, (11 : Int) ∣ (π s).re * (π s).im * ((π s).re ^ 2 - (π s).im ^ 2) := by
  have hn := factor_norm_not_dvd π p q r e he h11 hp hq hr
  have hu := (Residue11.residue_locus (gq π 0) (gq π 1) (gq π 2)
    (gq_norm_one π 0 (hn 0)) (gq_norm_one π 1 (hn 1))
    (gq_norm_one π 2 (hn 2))).mp (class_signed h π p q r e he hC h11 hp hq hr hcls)
  intro s
  have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  have hsU : Residue11.InMu4 (gq π s) := by
    rcases hs with rfl | rfl | rfl
    · exact hu.1
    · exact hu.2.1
    · exact hu.2.2
  have hz := mu4_polynomial_table (toF (π s).re) (toF (π s).im) hsU
  have hz' : toF ((π s).re * (π s).im * ((π s).re ^ 2 - (π s).im ^ 2)) = 0 := by
    simpa only [toF_mul, toF_sub, Int.pow_succ, Int.pow_zero, Int.one_mul] using hz
  apply Classical.byContradiction
  intro hd
  exact toF_ne_zero hd hz'

/-- No grid in this explicit Gaussian index class has center `(1525*r)^2`
with factor norms `5,61,r` and `11 ∤ r`. -/
theorem no_grid_1525r {m : Fin 3 → Fin 3 → Nat} {t : Nat}
    (π : Fin 3 → GInt) (r : Int) (h : HasMagicSum m t)
    (hp : GInt.norm (π 0) = 5) (hq : GInt.norm (π 1) = 61)
    (hr : GInt.norm (π 2) = r) (h11 : ¬ (11 : Int) ∣ r)
    (hC : (m 1 1 : Int) = (1525 * r) ^ 2) (hcls : InClassI0 m π) : False := by
  have he : 1525 * r = (5 : Int) ^ 2 * 61 * r := by grind
  have hE : ¬ (11 : Int) ∣ 1525 * r := by
    intro hd
    apply h11
    have hz : toF (1525 * r) = 0 := by
      unfold toF
      rw [Lean.Grind.IsCharP.intCast_eq_zero_iff 11]
      exact Int.emod_eq_zero_of_dvd hd
    have ht : toF (1525 : Int) = 7 := by decide +kernel
    rw [toF_mul, ht] at hz
    have hzR : toF r = 0 := by grind
    apply Classical.byContradiction
    intro hn
    exact toF_ne_zero hn hzR
  have hd := class_forces_mu4 h π 5 61 r (1525 * r) he hC hE hp hq hr hcls 0
  apply GaussianDirections.norm_five_not_dvd (π 0).re (π 0).im _ hd
  simpa only [GInt.norm, Int.pow_succ, Int.pow_zero, Int.one_mul] using hp

end MagicResearch.I0Obstruction
