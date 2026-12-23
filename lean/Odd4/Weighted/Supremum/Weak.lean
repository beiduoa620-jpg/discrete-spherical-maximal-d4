module

public import Odd4.Weighted.Supremum.Definitions
public import Odd4.Atom

/-!
# Strict level sets and weak finite tests

Every point strictly above the threshold has an actual witnessing radius.
On any finite subset we select these radii independently. A uniform bound
for the cardinalities of all those subsets proves finiteness of the whole
level set before its natural-number cardinality is used in the estimate.
-/

@[expose] public section

namespace Odd4.Weighted

open Finset
open scoped ENNReal

variable {w : ℕ → ℝ} {p C : ℝ}

theorem weakActual_iff_finite : WeakActual w p C ↔ WeakBound w p C := by
  classical
  constructor
  · intro h f hf t ht E j a ha hval
    let S := {x | ENNReal.ofReal t < maximal false w f x}
    obtain ⟨hs,hcard⟩ := h f hf t ht
    have hsub : (E : Set Point) ⊆ S := by
      intro x hx
      exact (lt_maximal_iff false w f x ht.le).mpr ⟨j x,a x,ha x hx,hval x hx⟩
    have hle : E.card ≤ S.ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub hs
    exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hle)
      (Real.rpow_pos_of_pos ht p).le) hcard
  · intro h f hf t ht S
    have hpos := Real.rpow_pos_of_pos ht p
    have hfinite (E : Finset Point) (he : (E : Set Point) ⊆ S) :
        (E.card : ℝ) ≤ (C * ∑' y, ‖f y‖^p) / t^p := by
      have hwit (x : Point) (hx : x ∈ E) :
          ∃ j a : ℕ, Odd a ∧ t < w j * value false (2^j*a) f x :=
        (lt_maximal_iff false w f x ht.le).mp (he hx)
      choose! j a ha hval using hwit
      exact (le_div_iff₀' hpos).mpr (h f hf t ht E j a ha hval)
    obtain ⟨hs,hb⟩ := finite_ncard_of_finset_bound S hfinite
    exact ⟨hs,(le_div_iff₀' hpos).mp hb⟩

/-- Version with the same assumptions as the strong equivalence. -/
theorem weakActual_iff (_hw : ∀ j, 0 ≤ w j) (_hp : 0 < p) (_hC : 0 ≤ C) :
    WeakActual w p C ↔ WeakBound w p C := weakActual_iff_finite

end Odd4.Weighted
