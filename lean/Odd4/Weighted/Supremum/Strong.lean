module

public import Odd4.Weighted.Supremum.Definitions

/-!
# Equivalence of the strong finite tests and the full operator bound

For a finite set of centers the sum of the pointwise suprema is the
supremum over choices made independently at each center. The induction
uses addition in the extended nonnegative reals, so it applies even
when a value is infinite. The infinite sum is the supremum over all
finite sets of centers.
-/

@[expose] public section

noncomputable section

namespace Odd4.Weighted

open Finset
open scoped ENNReal

/-- Select a possibly different index at each point of a finite set. -/
private lemma sum_choices {ι : Type} [Nonempty ι] (E : Finset Point) (F : Point → ι → ℝ≥0∞) :
    (∑ x ∈ E, ⨆ i, F x i) = ⨆ k : Point → ι, ∑ x ∈ E, F x (k x) := by
  classical
  apply le_antisymm
  · induction E using Finset.induction_on with
    | empty => simp
    | @insert x E hx ih =>
      rw [sum_insert hx]
      refine le_trans (add_le_add_right ih _) ?_
      apply ENNReal.iSup_add_iSup_le
      intro i k
      refine le_iSup_of_le (Function.update k x i) ?_
      rw [sum_insert hx,Function.update_self]
      refine add_le_add le_rfl (sum_le_sum fun y hy => ?_)
      have hyx : y ≠ x := fun he => hx (he ▸ hy)
      rw [Function.update_of_ne hyx]
  · exact iSup_le fun k => sum_le_sum fun x _ => le_iSup (F x) (k x)

/-- An index specifies a valuation and a positive odd part. -/
abbrev Index := ℕ × {a : ℕ // Odd a}

variable {b : Bool} {w : ℕ → ℝ} {p C : ℝ}

private lemma maximal_pow (hw : ∀ j, 0 ≤ w j) (hp : 0 < p) (f : Point → ℂ) (x : Point) :
    (maximal b w f x)^p =
      ⨆ q : Index, ENNReal.ofReal ((w q.1 * value b (2^q.1*q.2.val) f x)^p) := by
  rw [maximal,ENNReal.iSup_rpow_of_pos hp,iSup_prod]
  apply iSup_congr
  intro j
  rw [ENNReal.iSup_rpow_of_pos hp]
  apply iSup_congr
  intro a
  exact ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hw _) (value_nonneg _ _ _ _)) hp.le

theorem sum_maximal_pow (hw : ∀ j, 0 ≤ w j) (hp : 0 < p) (f : Point → ℂ) (E : Finset Point) :
    (∑ x ∈ E, (maximal b w f x)^p) =
      ⨆ q : Point → Index, ENNReal.ofReal
        (∑ x ∈ E, (w (q x).1 * value b (2^(q x).1*(q x).2.val) f x)^p) := by
  have : Nonempty Index := ⟨(0,⟨1,odd_one⟩)⟩
  simp_rw [maximal_pow hw hp]
  rw [sum_choices]
  apply iSup_congr
  intro q
  exact (ENNReal.ofReal_sum_of_nonneg (fun x _ =>
    Real.rpow_nonneg (mul_nonneg (hw _) (value_nonneg _ _ _ _)) _)).symm

theorem strongActual_iff (hw : ∀ j, 0 ≤ w j) (hp : 0 < p) (hC : 0 ≤ C) :
    StrongActual b w p C ↔ StrongBound b w p C := by
  constructor
  · intro h f hf E j a ha
    have hC' : 0 ≤ C * ∑' y, ‖f y‖^p :=
      mul_nonneg hC (tsum_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _)
    have hsum (x : Point) (_ : x ∈ E) : 0 ≤ (w (j x) * value b (2^j x*a x) f x)^p :=
      Real.rpow_nonneg (mul_nonneg (hw _) (value_nonneg _ _ _ _)) _
    rw [← ENNReal.ofReal_le_ofReal_iff hC',ENNReal.ofReal_sum_of_nonneg hsum]
    have h' := h f hf
    rw [tsum_eq_iSup_sum] at h'
    refine le_trans ?_ ((le_iSup _ E).trans h')
    refine sum_le_sum fun x hx => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hw _) (value_nonneg _ _ _ _)) hp.le]
    exact ENNReal.rpow_le_rpow (le_maximal b w f x (j x) (ha x hx)) hp.le
  · intro h f hf
    rw [tsum_eq_iSup_sum]
    apply iSup_le
    intro E
    rw [sum_maximal_pow hw hp]
    apply iSup_le
    intro q
    exact ENNReal.ofReal_le_ofReal (h f hf E (fun x => (q x).1) (fun x => (q x).2.val)
      (fun x _ => (q x).2.property))

end Odd4.Weighted
