module

public import Odd4.Low.Weights
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The two small-denominator estimates of Proposition 2.1

Both estimates are linearised over a finite set of output points. The
constant `K` is a bound for the norm, so it is squared in the conclusions.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

/-- The scale and the squared radius can both depend on the centre. -/
def GlobalEstimate (W : Weights) (K : ℝ) : Prop :=
  ∀ (E : Finset Point) (k n : Point → ℕ),
    (∀ x ∈ E, 64 ≤ 2 ^ k x ∧ Admissible (n x) ∧
      (2 ^ k x) ^ 2 ≤ n x ∧ n x < 4 * (2 ^ k x) ^ 2) →
    ∀ f : Point → ℂ, Summable (fun y => ‖f y‖ ^ 2) →
      (∑ x ∈ E, ‖L W (2 ^ k x) (n x) f x‖ ^ 2) ≤ K ^ 2 * ∑' y, ‖f y‖ ^ 2

/-- The input may vary with the scale. Its first moment controls the
short part, and its second moment controls the error. -/
def HighInputEstimate (W : Weights) (K : ℝ) : Prop :=
  ∀ R : ℕ, 64 ≤ R → ∀ (E : Finset Point) (n : Point → ℕ),
    (∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x < 4 * R ^ 2) →
    ∀ (f : Point → ℂ) (M : ℝ), 0 ≤ M →
      Summable (fun y => ‖f y‖ ^ 2) → Summable (fun y => ‖f y‖) →
      (∑' y, ‖f y‖ ^ 2) ≤ M ^ 2 →
      (∑' y, ‖f y‖) ≤ (R : ℝ) ^ (7 / 4 : ℝ) * M →
      (∑ x ∈ E, ‖L W R (n x) f x‖ ^ 2) ≤ (K / (J R : ℝ)) ^ 2 * M ^ 2

end Odd4.Low
