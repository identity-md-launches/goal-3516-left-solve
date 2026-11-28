import MagicResearch.Center

namespace MagicResearch.Certificate1331

abbrev GaussianPair := Int × Int

def modulus : Int := 1331

/-- Complex multiplication with each coordinate reduced modulo 1331. -/
def mul (g h : GaussianPair) : GaussianPair :=
  ((g.1 * h.1 - g.2 * h.2) % modulus, (g.1 * h.2 + g.2 * h.1) % modulus)

def conj (g : GaussianPair) : GaussianPair :=
  (g.1, -g.2)

def norm (g : GaussianPair) : Int :=
  (g.1 * g.1 + g.2 * g.2) % modulus

/-- A norm-one pair has its conjugate as a two-sided inverse modulo 1331. -/
theorem conj_inverse {g : GaussianPair} (h : norm g = 1) :
    mul g (conj g) = (1, 0) ∧ mul (conj g) g = (1, 0) := by
  have cancel : g.1 * g.2 = g.2 * g.1 := Int.mul_comm _ _
  have left : mul g (conj g) = (norm g, 0) := by
    simp [mul, conj, norm, Int.mul_neg, cancel, Int.add_left_neg]
  have right : mul (conj g) g = (norm g, 0) := by
    simp [mul, conj, norm, Int.neg_mul, cancel, Int.add_right_neg]
  exact ⟨h ▸ left, h ▸ right⟩

private def powNat (g : GaussianPair) : Nat → GaussianPair
  | 0 => (1, 0)
  | n + 1 => mul (powNat g n) g

/-- Negative exponents use powers of the conjugate. -/
def pow (g : GaussianPair) : Int → GaussianPair
  | .ofNat n => powNat g n
  | .negSucc n => powNat (conj g) (n + 1)

/-- Column of the index matrix for `I0:0000/0101/0110`, in row order `p,q,r`. -/
def column : Fin 4 → Int × Int × Int
  | 0 => (-1, -1, -1)
  | 1 => (-2, 1, 1)
  | 2 => (-2, -1, 1)
  | 3 => (-2, 1, -1)

/-- The imaginary coordinate of the column product with doubled exponents. -/
def imag (p q r : GaussianPair) (c : Fin 4) : Int :=
  let (jp, jq, jr) := column c
  (mul (mul (pow p (2 * jp)) (pow q (2 * jq))) (pow r (2 * jr))).2

/-- The coupled equations with signs `(-,+,+,+)` and edge order `(2,3)`,
together with the computed imaginary coordinates and their residue conditions. -/
def IsCertificate (p q r : GaussianPair) : Prop :=
  let v0 := imag p q r 0
  let v1 := imag p q r 1
  let v2 := imag p q r 2
  let v3 := imag p q r 3
  let s0 := -v0
  norm p = 1 ∧ norm q = 1 ∧ norm r = 1 ∧
  (v0, v1, v2, v3) = (88, 1111, 1023, 132) ∧
  (v2 - (s0 + v1)) % modulus = 0 ∧ (v3 - (s0 - v1)) % modulus = 0 ∧
  11 ∣ v0 ∧ 11 ∣ v1 ∧ 11 ∣ v2 ∧ 11 ∣ v3 ∧
  v0 % 121 ≠ 0 ∧ v1 % 121 ≠ 0 ∧ v2 % 121 ≠ 0 ∧ v3 % 121 ≠ 0 ∧
  [v0, v1, v2, v3].Pairwise (fun a b => (a - b) % modulus ≠ 0 ∧ (a + b) % modulus ≠ 0)

theorem witness : IsCertificate (1090, 22) (1090, 22) (122, 1243) := by
  unfold IsCertificate
  decide

theorem exists_certificate : ∃ p q r : GaussianPair, IsCertificate p q r :=
  ⟨(1090, 22), (1090, 22), (122, 1243), witness⟩

end MagicResearch.Certificate1331
