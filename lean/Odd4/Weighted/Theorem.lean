module

public import Odd4.Main
public import Odd4.Weighted.Supremum

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Weighted

/-!
# Theorem 17.1 for the actual weighted maximal functions

All radii are allowed. The norms may be infinite. Each comparison
says that a finite bound on one side yields a bound on the other side,
with a fixed constant independent of the weights. Thus no boundedness or
summability is presumed in the statement.
-/

variable {w : ℕ → ℝ} {p C : ℝ}

/-- Bound for the actual p-th power sum, including convergence. -/
def SequenceSum (w : ℕ → ℝ) (p C : ℝ) : Prop :=
  Summable (fun j => w j ^ p) ∧ ∑' j, w j ^ p ≤ C

/-- Bound for the p-th powers of the weak sequence quasi-norm. -/
def SequenceWeak (w : ℕ → ℝ) (p C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    let S := {j | t < w j}
    S.Finite ∧ t ^ p * S.ncard ≤ C

theorem sequenceSum_iff (hw : ∀ j, 0 ≤ w j) :
    SequenceSum w p C ↔ SeqStrong w p C := by
  have h0 : ∀ j, 0 ≤ w j ^ p := fun j => Real.rpow_nonneg (hw j) p
  constructor
  · rintro ⟨hs,hb⟩ I
    exact (hs.sum_le_tsum I (fun _ _ => h0 _)).trans hb
  · intro h
    exact ⟨summable_of_sum_le h0 h, Real.tsum_le_of_sum_le h0 h⟩

theorem sequenceWeak_iff : SequenceWeak w p C ↔ SeqWeak w p C := by
  constructor
  · intro h t ht I hi
    obtain ⟨hs,hb⟩ := h t ht
    have hle : I.card ≤ {j | t < w j}.ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (show (↑I : Set ℕ) ⊆ {j | t < w j}
        from fun j hj => hi j hj) hs
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hle)
      (Real.rpow_pos_of_pos ht p).le).trans hb
  · intro h t ht S
    have hp := Real.rpow_pos_of_pos ht p
    obtain ⟨hs,hb⟩ := finite_ncard_of_finset_bound S
      (B := C / t ^ p) (fun I hi => (le_div_iff₀' hp).mpr (h t ht I (fun _ hj => hi hj)))
    exact ⟨hs,(le_div_iff₀' hp).mp hb⟩

theorem Comparable.congr {A B A' B' : (ℕ → ℝ) → ℝ → Prop} (h : Comparable A B)
    (ha : ∀ {w C}, (∀ j, 0 ≤ w j) → 0 ≤ C → (A' w C ↔ A w C))
    (hb : ∀ {w C}, (∀ j, 0 ≤ w j) → 0 ≤ C → (B' w C ↔ B w C)) :
    Comparable A' B' := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,?_⟩
  intro w hw D hd
  obtain ⟨hu,hl⟩ := h w hw D hd
  have hp := mul_nonneg hK.le hd
  exact ⟨fun h => (ha hw hp).mpr (hu ((hb hw hd).mp h)),
    fun h => (hb hw hp).mpr (hl ((ha hw hd).mp h))⟩

/-- The strong and weak estimates in (17.1)–(17.3), with the constants
taken on the p-th powers. -/
theorem theorem_17_1 :
    Comparable (fun w => WeakActual w 2) (fun w => SequenceSum w 2) ∧
    Comparable (fun w => StrongActual true w 2) (fun w => SequenceSum w 2) ∧
    ∀ p : ℝ, 2 < p →
      Comparable (fun w => StrongActual false w p) (fun w => SequenceSum w p) ∧
      Comparable (fun w => StrongActual true w p) (fun w => SequenceSum w p) ∧
      Comparable (fun w => WeakActual w p) (fun w => SequenceWeak w p) := by
  obtain ⟨hw,hs,hp⟩ := valuation_weights
  refine ⟨hw.congr (fun _ _ => weakActual_iff_finite) (fun h _ => sequenceSum_iff h),
    hs.congr (fun h => strongActual_iff h (by norm_num)) (fun h _ => sequenceSum_iff h),?_⟩
  intro p hp'
  have hpos : 0 < p := by linarith
  obtain ⟨hm,hb,hw⟩ := hp p hp'
  exact ⟨hm.congr (fun h => strongActual_iff h hpos) (fun h _ => sequenceSum_iff h),
    hb.congr (fun h => strongActual_iff h hpos) (fun h _ => sequenceSum_iff h),
    hw.congr (fun _ _ => weakActual_iff_finite) (fun _ _ => sequenceWeak_iff)⟩


end Odd4.Weighted

