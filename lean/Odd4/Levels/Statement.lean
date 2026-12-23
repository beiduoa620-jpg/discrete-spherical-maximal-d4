module

public import Odd4.Large.Local
public import Odd4.Recovery.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Large denominators for a polynomial choice of squared radius

Only the energy inside the padded input box is relevant. The extra condition
on the mass of integer levels is needed only in the nonconstant case.
-/

@[expose] public section

noncomputable section

namespace Odd4.Levels

open Finset Odd4.Large Odd4.Recovery

def Statement : Prop :=
  ∀ {W : Low.Weights} {A₀ : ℝ}, Low.WeightLaws W A₀ →
    ∃ C R₀ : ℕ, ∀ R B : ℕ, R₀ ≤ R → 1 ≤ B → B^C ≤ R →
    ∀ (E : Finset Point) (n : Point → ℕ),
      (∀ x ∈ E, InBox R x) →
      (∀ x ∈ E, Admissible (n x) ∧ R^2 ≤ n x ∧ n x ≤ 4 * R^2) →
      ∀ (A : Fin 4 → Point) (l : Point) (c : ℤ) (d : ℕ),
        0 < d → d ≤ B → (∀ i j, A i j = A j i) →
        (∀ i j, |A i j| ≤ (B : ℤ)) → (∀ i, |l i| ≤ (R : ℤ) * B) →
        |c| ≤ (R : ℤ)^2 * B → (∀ x ∈ E, (d : ℤ) * n x = quad A l c x) →
        ∀ (f : Point → ℂ) (M : ℝ), 0 ≤ M → (∑ y ∈ pad R, ‖f y‖ ^ 2) ≤ M ^ 2 →
          (A ≠ 0 ∨ l ≠ 0 → ∀ s : ℤ,
            (∑ y ∈ pad R with quad A l c y = s, ‖f y‖ ^ 2) ≤ M ^ 2 / (R : ℝ) ^ (1/8 : ℝ)) →
          (∑ x ∈ E, ‖Low.T W R (n x) f x‖ ^ 2) ≤ M ^ 2 / (R : ℝ) ^ (1/3000 : ℝ)

end Odd4.Levels
