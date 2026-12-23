module

public import Odd4.Assembly.Summation
public import Odd4.Low.Global
public import Odd4.Weighted.Comparison
public import Odd4.Strong.Above
public import Odd4.Endpoint

@[expose] public section

noncomputable section
open Finset

namespace Odd4

/-!
# The four-dimensional maximal theorem

Here the analytic, arithmetic and combinatorial estimates are combined.
All the statements below are unconditional. As in the paper n denotes
the squared radius. In particular "odd" means that Q(v) is odd.
-/

/-- Equation (2.1), uniformly in the finite set and the chosen radii. -/
theorem linearized_trim : ∃ C : ℝ, 0 ≤ C ∧ LinearizedTrim C := by
  obtain ⟨_,hW⟩ := Delta.weight_laws
  obtain ⟨_,_,hg⟩ := Low.global_estimate hW
  exact Assembly.finite_of_global hg

/-- Theorem 1.1 in squared norm. -/
theorem trimmed_strong : ∃ C : ℝ, 0 ≤ C ∧ TrimmedStrong C := by
  obtain ⟨C,hC,h⟩ := linearized_trim
  exact ⟨C,hC,(linearizedTrim_iff_trimmedStrong C).mp h⟩

/-- Theorem 1.1, with the ordinary square-root norm. -/
theorem theorem_1_1 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ F : Point → ℝ, (∀ y, 0 ≤ F y) → Summable (fun y => F y ^ 2) →
      Summable (fun x => trimmedMax F x ^ 2) ∧
      Real.sqrt (∑' x, trimmedMax F x ^ 2) ≤ C * Real.sqrt (∑' y, F y ^ 2) := by
  obtain ⟨C,hC,h⟩ := trimmed_strong
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,fun F hF hf => ?_⟩
  obtain ⟨hs,hb⟩ := h F hF hf
  exact ⟨hs, (Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_mul hC _)⟩

/-- The original odd squared-radius question, in the form of a weak (2,2) bound. -/
theorem oddEndpoint : OddEndpoint := by
  obtain ⟨_,hC,h⟩ := linearized_trim
  exact oddEndpoint_of_finite hC h

theorem admissibleEndpoint : ∃ C : ℝ, 0 < C ∧ Weak22 Admissible C := by
  obtain ⟨C,hC,h⟩ := linearized_trim
  exact ⟨4*C + 81/16,by positivity,weak22_admissible_of_linearized h⟩

/-- Corollary 1.2 at the endpoint. Both strict level sets are finite.
The same real constant works for every complex input and threshold. -/
theorem corollary_1_2_weak :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Point → ℂ, Summable (fun y => ‖f y‖ ^ 2) →
      ∀ t : ℝ, 0 < t →
        let E := {x | t < maximal Odd f x}
        let U := {x | t < maximal Admissible f x}
        E.Finite ∧ U.Finite ∧ E.ncard ≤ U.ncard ∧
          (U.ncard : ℝ) ≤ C * (t ^ 2)⁻¹ * ∑' y, ‖f y‖ ^ 2 := by
  obtain ⟨C,hC,h⟩ := admissibleEndpoint
  refine ⟨C,hC,fun f hf t ht => ?_⟩
  obtain ⟨hu,hb⟩ := h f hf t ht
  have he : {x | t < maximal Odd f x} ⊆ {x | t < maximal Admissible f x} := by
    intro x hx
    obtain ⟨m,hm,hx'⟩ := (lt_maximal_iff ⟨1,odd_one⟩ hf x t).mp hx
    exact (lt_maximal_iff ⟨1,admissible_one⟩ hf x t).mpr ⟨m,admissible_of_odd hm,hx'⟩
  exact ⟨hu.subset he,hu,Set.ncard_le_ncard he hu,hb⟩

/-- Corollary 1.2 above the endpoint, for every finite real p > 2. -/
theorem corollary_1_2_strong :
    ∀ p : ℝ, 2 < p → ∃ Cp : ℝ, 0 ≤ Cp ∧
      ∀ f : Point → ℂ, Summable (fun y => ‖f y‖ ^ p) →
        Summable (fun x => maximal Odd f x ^ p) ∧
        Summable (fun x => maximal Admissible f x ^ p) ∧
        (∑' x, maximal Odd f x ^ p) ^ (1/p) ≤
          (∑' x, maximal Admissible f x ^ p) ^ (1/p) ∧
        (∑' x, maximal Admissible f x ^ p) ^ (1/p) ≤
          Cp * (∑' y, ‖f y‖ ^ p) ^ (1/p) := by
  obtain ⟨C,hC,h⟩ := admissibleEndpoint
  exact strong_above_two_norm hC.le h

/-- Theorem 17.1 in finite-test form. -/
theorem valuation_weights : Weighted.Statement := by
  obtain ⟨_,hC,h⟩ := linearized_trim
  exact Weighted.of_finite hC h


end Odd4

