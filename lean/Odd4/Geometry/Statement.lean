module

public import Odd4.Large.Local
public import Odd4.Recovery.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometric estimates for nonconstant quadratic choices of radius

One threshold exponent simultaneously controls integer levels of the
quadratic on the input box and incidences of the selected spheres with
large input values. The incidence estimate omits one fixed point.
-/

@[expose] public section

namespace Odd4.Geometry

open Odd4.Large Odd4.Recovery Finset

/-- All integer levels satisfy the bound needed for the small values. -/
def LevelBound (R : ℕ) (A : Fin 4 → Point) (l : Point) (c : ℤ) (a : ℝ) : Prop :=
  ∀ s : ℤ, (#{y ∈ pad R | quad A l c y = s} : ℝ) ≤
    (R : ℝ) ^ (4 - 2*a - 1/8 : ℝ)

/-- The incidence sum is unnormalized. The omitted point is independent
of the nonnegative input and both of its norm bounds. -/
def SphereBound (R : ℕ) (E : Finset Point) (n : Point → ℕ) (a : ℝ) : Prop :=
  ∃ z : Point, ∀ (g : Point → ℝ) (M : ℝ), 0 ≤ M → (∀ y, 0 ≤ g y) → g z = 0 →
    (∑ y ∈ pad R, (g y)^2) ≤ M^2 →
    (∑ y ∈ pad R, g y) ≤ (R : ℝ)^(2-a) * M →
    (∑ x ∈ E, ∑ v ∈ sphere (n x), g (x-v)) ≤ (R : ℝ)^(19/5 : ℝ) * M

/-- The simultaneous geometric bounds used for nonconstant pieces. -/
def Statement : Prop :=
  ∃ C R₀ : ℕ, ∀ R B : ℕ, R₀ ≤ R → 1 ≤ B → B^C ≤ R →
    ∀ (E : Finset Point) (n : Point → ℕ),
      (∀ x ∈ E, InBox R x) → (∀ x ∈ E, R^2 ≤ n x ∧ n x ≤ 4 * R^2) →
      ∀ (A : Fin 4 → Point) (l : Point) (c : ℤ) (d : ℕ),
        0 < d → d ≤ B → (∀ i j, A i j = A j i) →
        (∀ i j, |A i j| ≤ (B : ℤ)) → (∀ i, |l i| ≤ (R : ℤ) * B) →
        |c| ≤ (R : ℤ)^2 * B → (∀ x ∈ E, (d : ℤ) * n x = quad A l c x) →
        A ≠ 0 ∨ l ≠ 0 →
        ∃ a : ℝ, (a = 9/10 ∨ a = 1/4) ∧ LevelBound R A l c a ∧ SphereBound R E n a

end Odd4.Geometry
