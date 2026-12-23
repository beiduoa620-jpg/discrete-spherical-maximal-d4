module

public import Odd4.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The polynomial recovery assertion

All coordinates have already been translated by the lower corner of the
box. Inequalities for cardinalities and coefficients are stated after
clearing denominators. The single exponent `C` controls both the threshold
on `R` and the losses in the conclusion.
-/

@[expose] public section

namespace Odd4.Recovery

/-- Integer coordinates in the half-open box `[0,R)^4`. -/
def InBox (R : ℕ) (x : Point) : Prop := ∀ i, 0 ≤ x i ∧ x i < (R : ℤ)

/-- Admissible steps from `x` in direction `u`. -/
def steps (R H : ℕ) (X : Finset Point) (n : Point → ℕ) (x u : Point) : Finset ℕ :=
  (Finset.range (R + 1)).filter fun L =>
    R < H * L ∧ x + L • u ∈ X ∧ (L : ℤ) ∣ (n (x + L • u) : ℤ) - n x

@[simp] theorem mem_steps {R H : ℕ} {X : Finset Point} {n : Point → ℕ} {x u : Point} {L : ℕ} :
    L ∈ steps R H X n x u ↔
      L ≤ R ∧ R < H * L ∧ x + L • u ∈ X ∧ (L : ℤ) ∣ (n (x + L • u) : ℤ) - n x := by
  simp [steps]

/-- A short, nonzero direction with at least `R/H^12` admissible steps. -/
def Good (R H : ℕ) (X : Finset Point) (n : Point → ℕ) (x u : Point) : Prop :=
  u ≠ 0 ∧ u ∈ cube H ∧ R ≤ H ^ 12 * (steps R H X n x u).card

/-- Four good directions that are linearly independent over the rationals.
The directions are the rows of the matrix whose determinant is tested. -/
def FullAt (R H : ℕ) (X : Finset Point) (n : Point → ℕ) (x : Point) : Prop :=
  ∃ u : Fin 4 → Point, Matrix.det (Matrix.of u) ≠ 0 ∧ ∀ i, Good R H X n x (u i)

/-- A quadratic polynomial with integral coefficients after clearing a common denominator. -/
def quad (A : Fin 4 → Point) (l : Point) (c : ℤ) (x : Point) : ℤ :=
  (∑ i, ∑ j, A i j * x i * x j) + (∑ i, l i * x i) + c

/-- A common quadratic on `E`, with symmetric quadratic part and bounded height. -/
def Fits (R B : ℕ) (E : Finset Point) (n : Point → ℕ) : Prop :=
  ∃ (A : Fin 4 → Point) (l : Point) (c : ℤ) (d : ℕ),
    0 < d ∧ d ≤ B ∧ (∀ i j, A i j = A j i) ∧
    (∀ i j, |A i j| ≤ (B : ℤ)) ∧ (∀ i, |l i| ≤ (R : ℤ) * B) ∧
    |c| ≤ (R : ℤ) ^ 2 * B ∧ ∀ x ∈ E, (d : ℤ) * n x = quad A l c x

/-- Proposition 9.1, allowing all integral scales with `R ≥ H^C`. -/
def Statement : Prop :=
  ∃ C : ℕ, ∀ (R H : ℕ), 2 ≤ H → H ^ C ≤ R →
    ∀ (X : Finset Point) (n : Point → ℕ), X.Nonempty →
      (∀ x ∈ X, InBox R x) → (∀ x ∈ X, n x ≤ 4 * R ^ 2) →
      (∀ x ∈ X, FullAt R H X n x) →
      ∃ E : Finset Point, E ⊆ X ∧ R ^ 4 ≤ H ^ C * E.card ∧ Fits R (H ^ C) E n

end Odd4.Recovery
