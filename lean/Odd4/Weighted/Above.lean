module

public import Odd4.Weighted.Above.Weak

/-!
# Upper bounds of Theorem 17.1 at real p greater than two

The only analytic hypothesis is a uniform weak (2,2) bound for one valuation
at a time. The finite tests place no support restriction on the weights.
-/

@[expose] public section

namespace Odd4.Weighted

theorem above {C : ℝ} (hC : 0 ≤ C) (h : ∀ j : ℕ, Weak22 (Val j) C) :
    ∀ p : ℝ, 2 < p → (∀ b : Bool, StrongUpper b p) ∧ WeakUpper p :=
  fun _ hp ↦ ⟨Above.strong_upper hC h hp, Above.weak_upper hC h hp⟩

end Odd4.Weighted
