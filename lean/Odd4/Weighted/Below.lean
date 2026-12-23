module

public import Odd4.Weighted.Below.Strong
public import Odd4.Weighted.Below.Weak
public import Odd4.Weighted.Below.Subcritical

/-!
# Lower bounds for the norms of valuation weights

The weak endpoint in `weakLowerTwo` uses the full square sum of the
weights. The other lower bounds follow from disjoint finite tests.
-/

@[expose] public section

namespace Odd4.Weighted

theorem lowerBounds (p : ℝ) (hp : 2 ≤ p) :
    WeakLower p ∧ ∀ b : Bool, StrongLower b p := by
  have hp₀ : 0 < p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hp
  exact ⟨weakLower p hp₀,fun b => strongLower b p hp₀⟩

end Odd4.Weighted
