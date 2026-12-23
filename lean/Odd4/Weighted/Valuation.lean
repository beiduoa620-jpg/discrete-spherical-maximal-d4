module

public import Odd4.Weighted.Valuation.Two

/-!
# Uniform valuation estimates and the weighted endpoint upper bounds
-/

@[expose] public section

namespace Odd4.Weighted

theorem valuation {C : ℝ} (hC : 0 ≤ C) (h : LinearizedTrim C) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ, Weak22 (Val j) K) ∧ WeakUpperTwo ∧ StrongUpper true 2 :=
  ⟨⟨4*C + 81/16, by positivity, Coset.weak22 hC h⟩,
    Coset.weak_two hC h, Coset.strong_trim_two hC h⟩

end Odd4.Weighted
