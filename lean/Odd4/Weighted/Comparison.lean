module

public import Odd4.Weighted.Valuation
public import Odd4.Weighted.Above
public import Odd4.Weighted.Below

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Weighted

/-!
# Comparing the five weighted constants

We first combine the upper and lower bounds for finite tests. Positivity
of the constants lets us choose a single comparison factor for the two
directions. The statements quantify over all nonnegative weights.
-/

variable {w : ℕ → ℝ} {p C D : ℝ} {b : Bool}

theorem StrongBound.mono (h : StrongBound b w p C) (hCD : C ≤ D) :
    StrongBound b w p D :=
  fun f hf E j a ha => (h f hf E j a ha).trans
    (mul_le_mul_of_nonneg_right hCD
      (tsum_nonneg (fun y => Real.rpow_nonneg (norm_nonneg (f y)) _)))

theorem WeakBound.mono (h : WeakBound w p C) (hCD : C ≤ D) : WeakBound w p D :=
  fun f hf t ht E j a ha he => (h f hf t ht E j a ha he).trans
    (mul_le_mul_of_nonneg_right hCD
      (tsum_nonneg (fun y => Real.rpow_nonneg (norm_nonneg (f y)) _)))

theorem SeqStrong.mono (h : SeqStrong w p C) (hCD : C ≤ D) : SeqStrong w p D :=
  fun S => (h S).trans hCD

theorem SeqWeak.mono (h : SeqWeak w p C) (hCD : C ≤ D) : SeqWeak w p D :=
  fun t ht I hi => (h t ht I hi).trans hCD

theorem compare_of_bounds {A B : (ℕ → ℝ) → ℝ → Prop}
    (hA : ∀ {w C D}, A w C → C ≤ D → A w D)
    (hB : ∀ {w C D}, B w C → C ≤ D → B w D)
    (hu : ∃ K : ℝ, 0 < K ∧ ∀ w : ℕ → ℝ, (∀ j, 0 ≤ w j) → ∀ D : ℝ, 0 ≤ D →
      B w D → A w (K * D))
    (hl : ∃ K : ℝ, 0 < K ∧ ∀ w : ℕ → ℝ, (∀ j, 0 ≤ w j) → ∀ D : ℝ, 0 ≤ D →
      A w D → B w (K * D)) : Comparable A B := by
  obtain ⟨U,hu',hu⟩ := hu
  obtain ⟨L,hl',hl⟩ := hl
  refine ⟨U + L,add_pos hu' hl',?_⟩
  intro w hw D hD
  exact ⟨fun h => hA (hu w hw D hD h)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hl'.le) hD),
    fun h => hB (hl w hw D hD h)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hu'.le) hD)⟩

theorem compare_strong (hu : StrongUpper b p) (hl : StrongLower b p) :
    Comparable (fun w => StrongBound b w p) (fun w => SeqStrong w p) :=
  compare_of_bounds StrongBound.mono SeqStrong.mono hu hl

theorem compare_weak (hu : WeakUpper p) (hl : WeakLower p) :
    Comparable (fun w => WeakBound w p) (fun w => SeqWeak w p) :=
  compare_of_bounds WeakBound.mono SeqWeak.mono hu hl

theorem compare_two (hu : WeakUpperTwo) (hl : WeakLowerTwo) :
    Comparable (fun w => WeakBound w 2) (fun w => SeqStrong w 2) :=
  compare_of_bounds WeakBound.mono SeqStrong.mono hu hl

theorem of_finite (hC : 0 ≤ C) (h : LinearizedTrim C) : Statement := by
  obtain ⟨⟨D,hD,hclass⟩,hw,hs⟩ := valuation hC h
  refine ⟨compare_two hw weakLowerTwo,
    compare_strong hs ((lowerBounds 2 le_rfl).2 true),?_⟩
  intro p hp
  obtain ⟨hs',hw'⟩ := above hD hclass p hp
  obtain ⟨hl,hl'⟩ := lowerBounds p hp.le
  exact ⟨compare_strong (hs' false) (hl' false),
    compare_strong (hs' true) (hl' true),compare_weak hw' hl⟩


end Odd4.Weighted

