module

public import Odd4.Strong.Dyadic

/-!
# Strong type above the endpoint

The finite-set estimates are uniform over both the set and the range of
dyadic heights used to cover it. Summability and the full-series inequality
follow by taking the supremum over finite sets of centres.
-/

@[expose] public section

noncomputable section

namespace Odd4

open Finset

namespace Strong

variable {A : ℕ → Prop} {f : Point → ℂ} {p t C : ℝ}

theorem one_level (h : Weak22 A C) (hA : ∃ n, A n) (hp : 2 < p)
    (hf : Summable (fun y ↦ ‖f y‖ ^ p)) (ht : 0 < t) (E : Finset Point) :
    (∑ x ∈ E, if 2*t < maximal A f x then (4*t)^p else 0) ≤
      4^p * C * (t^(p-2) * ∑' y, ‖high f t y‖ ^ 2) := by
  let S := E.filter fun x ↦ 2*t < maximal A f x
  have hh := level_test h hA hp hf ht S (fun _ hx ↦ (mem_filter.mp hx).2)
  rw [← sum_filter, sum_const, nsmul_eq_mul, Real.mul_rpow (by norm_num) ht.le,
    rpow_split hp ht.le]
  calc
    _ = (4^p * t^(p-2)) * (t^2 * S.card) := by unfold S; ring
    _ ≤ (4^p * t^(p-2)) * (C * ∑' y, ‖high f t y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

theorem finite_bound (h : Weak22 A C) (hA : ∃ n, A n) (hC : 0 ≤ C)
    (hp : 2 < p) (hf : Summable (fun y ↦ ‖f y‖ ^ p)) (E : Finset Point) :
    (∑ x ∈ E, maximal A f x ^ p) ≤ cost C p * ∑' y, ‖f y‖ ^ p := by
  have hg := maximal_nonneg hA hp hf
  obtain ⟨t,ht,N,hN⟩ := choose_levels E (maximal A f) hg
  refine (sum_le_sum fun x hx ↦ cover hp ht (hg x) (hN x hx).1 N (hN x hx).2).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun i _ ↦ one_level h hA hp hf (level_pos ht i) E).trans ?_
  rw [← mul_sum, cost, mul_assoc (4^p * C)]
  exact mul_le_mul_of_nonneg_left (input_tsum hp ht hf N) (by positivity)

end Strong

/-- Interpolation for any nonempty set of squared radii. -/
theorem Weak22.strongP {A : ℕ → Prop} {C : ℝ} (h : Weak22 A C) (hA : ∃ n, A n)
    (hC : 0 ≤ C) (p : ℝ) (hp : 2 < p) : StrongP A p (Strong.cost C p) := by
  intro f hf
  have hg : 0 ≤ (fun x ↦ maximal A f x ^ p) :=
    fun x ↦ Real.rpow_nonneg (Strong.maximal_nonneg hA hp hf x) _
  have bound := Strong.finite_bound h hA hC hp hf
  exact ⟨summable_of_sum_le hg bound, Real.tsum_le_of_sum_le hg bound⟩

/-- Corollary 1.2 for finite real p greater than two. The constant bounds
the p-th powers, and both series are explicitly summable. -/
theorem strong_above_two {C : ℝ} (hC : 0 ≤ C) (h : Weak22 Admissible C) :
    ∀ p : ℝ, 2 < p → ∃ Cp : ℝ, 0 ≤ Cp ∧
      ∀ f : Point → ℂ, Summable (fun y ↦ ‖f y‖ ^ p) →
        Summable (fun x ↦ maximal Odd f x ^ p) ∧
        Summable (fun x ↦ maximal Admissible f x ^ p) ∧
        (∑' x, maximal Odd f x ^ p) ≤ (∑' x, maximal Admissible f x ^ p) ∧
        (∑' x, maximal Admissible f x ^ p) ≤ Cp * ∑' y, ‖f y‖ ^ p := by
  intro p hp
  refine ⟨Strong.cost C p, Strong.cost_nonneg hC hp, fun f hf ↦ ?_⟩
  have ho : ∃ n : ℕ, Odd n := ⟨1,odd_one⟩
  obtain ⟨hs,he⟩ := h.strongP ⟨1,admissible_one⟩ hC p hp f hf
  have hcomp (x : Point) : maximal Odd f x ^ p ≤ maximal Admissible f x ^ p :=
    Real.rpow_le_rpow (Strong.maximal_nonneg ho hp hf x)
      (Strong.maximal_mono ho (fun _ hn ↦ admissible_of_odd hn) hp hf x) (by linarith)
  have hfinite (E : Finset Point) :
      (∑ x ∈ E, maximal Odd f x ^ p) ≤ ∑' x, maximal Admissible f x ^ p :=
    (sum_le_sum fun x _ ↦ hcomp x).trans (hs.sum_le_tsum E fun x _ ↦
      Real.rpow_nonneg (Strong.maximal_nonneg ⟨1,admissible_one⟩ hp hf x) _)
  have hn : 0 ≤ (fun x ↦ maximal Odd f x ^ p) :=
    fun x ↦ Real.rpow_nonneg (Strong.maximal_nonneg ho hp hf x) _
  exact ⟨summable_of_sum_le hn hfinite, hs, Real.tsum_le_of_sum_le hn hfinite, he⟩

/-- The norm formulation of Corollary 1.2, taking the p-th root of the
summable series in the preceding estimate. -/
theorem strong_above_two_norm {C : ℝ} (hC : 0 ≤ C) (h : Weak22 Admissible C) :
    ∀ p : ℝ, 2 < p → ∃ Cp : ℝ, 0 ≤ Cp ∧
      ∀ f : Point → ℂ, Summable (fun y ↦ ‖f y‖ ^ p) →
        Summable (fun x ↦ maximal Odd f x ^ p) ∧
        Summable (fun x ↦ maximal Admissible f x ^ p) ∧
        (∑' x, maximal Odd f x ^ p) ^ (1/p) ≤
          (∑' x, maximal Admissible f x ^ p) ^ (1/p) ∧
        (∑' x, maximal Admissible f x ^ p) ^ (1/p) ≤
          Cp * (∑' y, ‖f y‖ ^ p) ^ (1/p) := by
  intro p hp
  have hp₀ : 0 < p := by linarith
  obtain ⟨B,hB,hpower⟩ := strong_above_two hC h p hp
  refine ⟨B ^ (1/p), Real.rpow_nonneg hB _, fun f hf ↦ ?_⟩
  obtain ⟨ho,ha,h₁,h₂⟩ := hpower f hf
  have h₀ : 0 ≤ ∑' x, maximal Odd f x ^ p := tsum_nonneg fun x ↦
    Real.rpow_nonneg (Strong.maximal_nonneg ⟨1,odd_one⟩ hp hf x) _
  have hf₀ : 0 ≤ ∑' y, ‖f y‖ ^ p := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨ho,ha,Real.rpow_le_rpow h₀ h₁ (by positivity),?_⟩
  rw [← Real.mul_rpow hB hf₀]
  exact Real.rpow_le_rpow (h₀.trans h₁) h₂ (by positivity)

end Odd4
