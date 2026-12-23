module

public import Odd4.Finite.CRT

/-!
# Interface for polynomial selectors modulo a composite modulus

The level-set condition is imposed on the original input in all four
coordinates modulo q, with no separation over the prime factors.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset

/-- A polynomial of degree at most two, with symmetric quadratic coefficients. -/
def IsQuadratic {p : ℕ} (P : Vec p → ZMod p) : Prop :=
  ∃ (A : Fin 4 → Vec p) (l : Vec p) (c : ZMod p),
    (∀ i j, A i j = A j i) ∧
    ∀ x, P x = (∑ i, ∑ j, A i j * x i * x j) + (∑ i, l i * x i) + c

/-- Finite-group form of (12.8), with the complete product d of the good
prime factors in the mass condition and the 162nd powers of both norms. -/
def PolynomialStatement : Prop :=
  ∃ (p₀ : ℕ) (C : ℝ), 1 ≤ C ∧
    ∀ {q d L : ℕ} [NeZero q] (S : Finset ℕ) (E : Finset (Vec q)) (r : Vec q → ZMod q)
      (P : ∀ p : ℕ, Vec p → ZMod p),
    d = (∏ p ∈ S, p) → q = d * L →
    (∀ p ∈ S, p.Prime ∧ p₀ < p ∧ p.Coprime L) →
    (∀ p ∈ S, IsQuadratic (P p)) →
    (∀ p ∈ S, ∀ x ∈ E, (ZMod.cast (r x) : ZMod p) = P p (red p x)) →
    ∀ (F : Vec q → ℂ) (M : ℝ), 0 ≤ M →
    (∀ x₀ : Vec q, (∑ y with ∀ p ∈ S, P p (red p y) = P p (red p x₀), ‖F y‖ ^ 2) ≤ M ^ 2) →
    (∑ x ∈ E, ‖V F x (r x)‖ ^ 2) ^ 81 ≤ 16 ^ 81 * C ^ S.card *
      ((∑ y, ‖F y‖ ^ 2) ^ 80 * Real.sqrt (∑ y, ‖F y‖ ^ 2) * M)

end Odd4.Finite
