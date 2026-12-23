module

public import Odd4.Low.WeightedCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Gaussian sum over primitive fractions

The estimate is uniform over all finite subsets, and hence gives both
summability and the claimed bound for the full nonnegative series.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset

def gridDistSq (ξ : Fin 4 → ℝ) (p : GridPoint) : ℝ :=
  ∑ i, ((p.2 i : ℝ) / p.1 - ξ i) ^ 2

theorem gridDistSq_nonneg (ξ : Fin 4 → ℝ) (p : GridPoint) :
    0 ≤ gridDistSq ξ p := sum_nonneg fun _ _ => sq_nonneg _

theorem near_gridDistSq (ξ : Fin 4 → ℝ) (p : GridPoint) (hp : 0 < p.1) :
    Near ξ (Real.sqrt (gridDistSq ξ p)) p := by
  intro i
  have h : |(p.2 i : ℝ) / p.1 - ξ i| ≤ Real.sqrt (gridDistSq ξ p) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact single_le_sum (f := fun j => ((p.2 j : ℝ) / p.1 - ξ j) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  have hp' : (0 : ℝ) < p.1 := by exact_mod_cast hp
  have h' := mul_le_mul_of_nonneg_left h hp'.le
  rw [← abs_of_pos hp', ← abs_mul, mul_sub, abs_of_pos hp', mul_div_cancel₀ _ hp'.ne'] at h'
  exact h'

theorem exp_neg_sq_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    Real.exp (-(c * x ^ 2)) ≤ (2 + 6 / c) ^ 6 / (1 + x) ^ 6 := by
  have hlin : 1 + x ≤ (2 + 6 / c) * Real.exp (c * x ^ 2 / 6) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    calc
      _ ≤ 2 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
      _ = 2 * 1 + 6 / c * (c * x ^ 2 / 6) := by field_simp
      _ ≤ _ := by
        rw [add_mul, mul_add, mul_add]
        linarith [show 0 ≤ 6 / c by positivity, show 0 ≤ c * x ^ 2 / 6 by positivity]
  have hpow := pow_le_pow_left₀ (by positivity) hlin 6
  rw [mul_pow, ← Real.exp_nat_mul, show (↑(6 : ℕ) : ℝ) * (c * x ^ 2 / 6) = c * x ^ 2 by
    push_cast; ring] at hpow
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  exact hpow

/-- All integer representatives are retained in the indexing type. -/
abbrev PrimitiveBand (S : ℕ) :=
  {p : GridPoint // S ≤ p.1 ∧ p.1 < 2 * S ∧ Primitive p}

theorem count_gaussian {S : ℕ} {c L : ℝ} (ξ : Fin 4 → ℝ)
    (hS : 0 < S) (hc : 0 < c) (hSL : (S : ℝ) ≤ 2 * L) :
    Summable (fun p : PrimitiveBand S =>
        Real.exp (-(c * L ^ 2 * gridDistSq ξ p.val))) ∧
      (∑' p : PrimitiveBand S, Real.exp (-(c * L ^ 2 * gridDistSq ξ p.val))) ≤
        2 * (1 + 556875 * (S : ℝ) ^ 2 / L) * (2 + 6 / c) ^ 6 := by
  have hL : 0 < L := by linarith [show (0 : ℝ) < S by exact_mod_cast hS]
  let d (p : PrimitiveBand S) := L * Real.sqrt (gridDistSq ξ p.val)
  let w (p : PrimitiveBand S) := Real.exp (-(c * L ^ 2 * gridDistSq ξ p.val))
  have hdn (p : PrimitiveBand S) : 0 ≤ d p := mul_nonneg hL.le (Real.sqrt_nonneg _)
  have hnear (p : PrimitiveBand S) : Near ξ (d p / L) p.val := by
    dsimp only [d]
    rw [mul_div_cancel_left₀ _ hL.ne']
    exact near_gridDistSq ξ p.val (hS.trans_le p.property.1)
  have hw (p : PrimitiveBand S) : w p ≤ (2 + 6 / c) ^ 6 / (1 + d p) ^ 6 := by
    refine le_trans (le_of_eq ?_) (exp_neg_sq_le hc (hdn p))
    dsimp only [d, w]
    rw [mul_pow, Real.sq_sqrt (gridDistSq_nonneg _ _), mul_assoc]
  have hfinite (P : Finset (PrimitiveBand S)) :
      ∑ p ∈ P, w p ≤ 2 * (1 + 556875 * (S : ℝ) ^ 2 / L) * (2 + 6 / c) ^ 6 :=
    sum_primitive_weight (ξ := ξ) Subtype.val d w hS hL hSL (by positivity)
      Subtype.val_injective.injOn
      (fun p _ => ⟨p.property.1, p.property.2.1, hnear p⟩) (fun p _ => p.property.2.2)
      (fun p _ => hdn p) (fun p _ => hw p)
  have hw0 : 0 ≤ w := fun _ => Real.exp_nonneg _
  exact ⟨summable_of_sum_le hw0 hfinite, Real.tsum_le_of_sum_le hw0 hfinite⟩

end Odd4.Low
