import MagicResearch.Center
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Even

open scoped BigOperators

namespace MagicResearch

/-- The complete conjunction following the two upstream existential binders. -/
def Grid (m : Fin 3 → Fin 3 → ℕ) (t : ℕ) : Prop :=
  m.Injective2 ∧
  (∀ i j, 0 < (m i j) ∧ IsSquare (m i j)) ∧
  (∀ i, ∑ j, m i j = t) ∧
  (∀ j, ∑ i, m i j = t) ∧
  m 0 0 + m 1 1 + m 2 2 = t ∧
  m 0 2 + m 1 1 + m 2 0 = t

theorem Grid.hasMagicSum {m : Fin 3 → Fin 3 → ℕ} {t : ℕ}
    (h : Grid m t) : HasMagicSum m t := by
  have row (i : Fin 3) : m i 0 + m i 1 + m i 2 = t :=
    (Fin.sum_univ_three (m i)).symm.trans (h.2.2.1 i)
  have col (j : Fin 3) : m 0 j + m 1 j + m 2 j = t :=
    (Fin.sum_univ_three (fun i => m i j)).symm.trans (h.2.2.2.1 j)
  exact ⟨row 0, row 1, row 2, col 0, col 1, col 2,
    h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem Grid.center_and_opposite_pairs {m : Fin 3 → Fin 3 → ℕ} {t : ℕ}
    (h : Grid m t) :
    t = m 1 1 + m 1 1 + m 1 1 ∧
    m 0 0 + m 2 2 = m 1 1 + m 1 1 ∧
    m 0 1 + m 2 1 = m 1 1 + m 1 1 ∧
    m 0 2 + m 2 0 = m 1 1 + m 1 1 ∧
    m 1 0 + m 1 2 = m 1 1 + m 1 1 :=
  MagicResearch.center_and_opposite_pairs h.hasMagicSum

theorem exists_grid_iff_upstream :
    (∃ m : Fin 3 → Fin 3 → ℕ, ∃ t : ℕ, Grid m t) ↔
    (∃ m : Fin 3 → Fin 3 → ℕ, ∃ t : ℕ,
      m.Injective2 ∧
      (∀ i j, 0 < (m i j) ∧ IsSquare (m i j)) ∧
      (∀ i, ∑ j, m i j = t) ∧
      (∀ j, ∑ i, m i j = t) ∧
      m 0 0 + m 1 1 + m 2 2 = t ∧
      m 0 2 + m 1 1 + m 2 0 = t) := Iff.rfl

#print axioms Grid.hasMagicSum
#print axioms Grid.center_and_opposite_pairs
#print axioms exists_grid_iff_upstream
#print axioms MagicResearch.center_and_opposite_pairs

end MagicResearch
