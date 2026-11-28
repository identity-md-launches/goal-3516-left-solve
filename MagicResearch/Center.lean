import Init.Omega

namespace MagicResearch

/-- All eight line sums of a natural-valued 3 × 3 grid, in zero-based coordinates. -/
structure HasMagicSum (m : Fin 3 → Fin 3 → Nat) (t : Nat) : Prop where
  row0 : m 0 0 + m 0 1 + m 0 2 = t
  row1 : m 1 0 + m 1 1 + m 1 2 = t
  row2 : m 2 0 + m 2 1 + m 2 2 = t
  col0 : m 0 0 + m 1 0 + m 2 0 = t
  col1 : m 0 1 + m 1 1 + m 2 1 = t
  col2 : m 0 2 + m 1 2 + m 2 2 = t
  mainDiag : m 0 0 + m 1 1 + m 2 2 = t
  antiDiag : m 0 2 + m 1 1 + m 2 0 = t

/-- The magic sum is three times the center, and each pair of cells opposite
across the center sums to twice the center. -/
theorem center_and_opposite_pairs {m : Fin 3 → Fin 3 → Nat} {t : Nat}
    (h : HasMagicSum m t) :
    t = m 1 1 + m 1 1 + m 1 1 ∧
    m 0 0 + m 2 2 = m 1 1 + m 1 1 ∧
    m 0 1 + m 2 1 = m 1 1 + m 1 1 ∧
    m 0 2 + m 2 0 = m 1 1 + m 1 1 ∧
    m 1 0 + m 1 2 = m 1 1 + m 1 1 := by
  have center : t = m 1 1 + m 1 1 + m 1 1 := by
    -- The middle column and diagonals cover both outer rows and count the center thrice.
    have top := h.row0
    have bottom := h.row2
    have middle := h.col1
    have main := h.mainDiag
    have anti := h.antiDiag
    omega
  refine ⟨center, ?_, ?_, ?_, ?_⟩
  · have line := h.mainDiag
    omega
  · have line := h.col1
    omega
  · have line := h.antiDiag
    omega
  · have line := h.row1
    omega

end MagicResearch
