module

public import Odd4.Finite.Energy

/-!
# Fourier estimates for maps of bounded multiplicity

We group the original frequencies in each fibre before applying Plancherel.
The same argument applies to the one-dimensional quadratic arising from
translation along a normal to a hyperplane.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset ZMod

section Cauchy

variable {I J : Type*}

theorem norm_sum_sq_le (S : Finset I) (F : I → ℂ) :
    ‖∑ i ∈ S, F i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖F i‖ ^ 2 := by
  refine ((sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr
    (norm_sum_le S F)).trans ?_
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖F i‖)

theorem norm_sum_mul_sq_le (S : Finset I) (F G : I → ℂ) :
    ‖∑ i ∈ S, F i * G i‖ ^ 2 ≤ (∑ i ∈ S, ‖F i‖ ^ 2) * ∑ i ∈ S, ‖G i‖ ^ 2 := by
  refine ((sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr
    (norm_sum_le S (fun i ↦ F i * G i))).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq S _ _

variable [Fintype J] [DecidableEq J]

theorem sum_fibre (S : Finset I) (g : I → J) (F : I → ℂ) (K : J → ℂ) :
    (∑ i ∈ S, K (g i) * F i) = ∑ t, K t * ∑ i ∈ S with g i = t, F i := by
  rw [← sum_fiberwise S g (fun i ↦ K (g i) * F i)]
  refine Fintype.sum_congr _ _ fun t ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ hi ↦ by rw [(mem_filter.mp hi).2]

theorem fibre_energy_le (S : Finset I) (g : I → J) {C : ℝ}
    (hg : ∀ t, ((S.filter fun i ↦ g i = t).card : ℝ) ≤ C) (F : I → ℂ) :
    (∑ t, ‖∑ i ∈ S with g i = t, F i‖ ^ 2) ≤ C * ∑ i ∈ S, ‖F i‖ ^ 2 := by
  rw [← sum_fiberwise S g (fun i ↦ ‖F i‖ ^ 2), mul_sum]
  refine sum_le_sum fun t _ ↦ (norm_sum_sq_le _ F).trans ?_
  exact mul_le_mul_of_nonneg_right (hg t) (sum_nonneg fun _ _ ↦ sq_nonneg _)

end Cauchy

section Quadratic

variable {p : ℕ} [Fact p.Prime]

/-- Fibres of a genuine quadratic over a prime field have cardinality at most two. -/
theorem quadratic_fibre (a b : ZMod p) (ha : a ≠ 0) (t : ZMod p) :
    (univ.filter (fun s : ZMod p ↦ a * s ^ 2 + b * s = t)).card ≤ 2 := by
  let S := univ.filter (fun s : ZMod p ↦ a * s ^ 2 + b * s = t)
  change S.card ≤ 2
  by_cases h : S.Nonempty
  · obtain ⟨x, hx⟩ := h
    have hsub : S ⊆ {x, -(a * x + b) / a} := by
      intro y hy
      have he : a * y ^ 2 + b * y = a * x ^ 2 + b * x :=
        (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
      have hz : (y - x) * (a * y + (a * x + b)) = 0 := by
        convert sub_eq_zero.mpr he using 1
        ring
      rw [mem_insert, mem_singleton]
      rcases mul_eq_zero.mp hz with hxy | hxy
      · exact Or.inl (sub_eq_zero.mp hxy)
      · right
        rw [eq_div_iff ha, mul_comm]
        exact eq_neg_of_add_eq_zero_left hxy
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

theorem quadratic_energy (a b : ZMod p) (ha : a ≠ 0) (f : ZMod p → ℂ) :
    (∑ u, ‖∑ s, stdAddChar (u * (a * s ^ 2 + b * s)) * f s‖ ^ 2) ≤
      p * (2 * ∑ s, ‖f s‖ ^ 2 : ℝ) := by
  let g (s : ZMod p) := a * s ^ 2 + b * s
  have hg (t : ZMod p) : ((univ.filter fun i ↦ g i = t).card : ℝ) ≤ 2 := by
    exact_mod_cast quadratic_fibre a b ha t
  have he (u : ZMod p) := sum_fibre univ g f (fun t ↦ stdAddChar (u * t))
  calc
    _ = ∑ u, ‖∑ t, stdAddChar (u * t) * ∑ i with g i = t, f i‖ ^ 2 :=
      Fintype.sum_congr _ _ fun u ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (he u)
    _ = (p : ℝ) * ∑ t, ‖∑ i with g i = t, f i‖ ^ 2 :=
      char_energy id Function.injective_id _
    _ ≤ _ := mul_le_mul_of_nonneg_left (fibre_energy_le _ _ hg _) (Nat.cast_nonneg _)

end Quadratic

end Odd4.Finite
