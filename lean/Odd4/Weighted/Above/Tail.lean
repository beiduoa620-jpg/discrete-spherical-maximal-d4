module

public import Odd4.Weighted.Above.Strong

/-!
# The square tail of a weak ℓᵖ sequence

The term with t < wⱼ ≤ 2t contributes at most 4D after multiplication by
t^(p−2). Passing to the next interval multiplies the remaining bound by
2^(2−p). The finite induction uses the geometric identity already used
for the unweighted strong estimate.
-/

@[expose] public section

noncomputable section

namespace Odd4.Weighted.Above

open Finset

variable {p t D : ℝ} {w : ℕ → ℝ} {I : Finset ℕ}

theorem tail_step (hp : 2 < p) (hs : SeqWeak w p D) (I : Finset ℕ) (ht : 0 < t) :
    t ^ (p-2) * (∑ j ∈ I with t < w j, w j ^ 2) ≤
      4 * D + t ^ (p-2) * ∑ j ∈ I with 2*t < w j, w j ^ 2 := by
  let J := I.filter fun j ↦ t < w j
  have hc := hs t ht J (fun _ hj ↦ (mem_filter.mp hj).2)
  have h : (∑ j ∈ I with t < w j, w j ^ 2) ≤
      (J.card : ℝ) * (2*t)^2 + ∑ j ∈ I with 2*t < w j, w j ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    unfold J
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    by_cases h₀ : 2*t < w j
    · simp only [ite_eq_left h₀, ite_eq_left (show t < w j by linarith)]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [ite_eq_right h₀, add_zero]
      by_cases h₁ : t < w j
      · rw [ite_eq_left h₁, ite_eq_left h₁]
        exact pow_le_pow_left₀ (ht.trans h₁).le (le_of_not_gt h₀) _
      · rw [ite_eq_right h₁, ite_eq_right h₁]
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht.le (p-2))).trans ?_
  rw [mul_add]
  apply add_le_add_left
  rw [Strong.rpow_split hp ht.le] at hc
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))

theorem tail_finite (hp : 2 < p) (hD : 0 ≤ D) (hs : SeqWeak w p D) (ht : 0 < t)
    (N : ℕ) (hN : ∀ j ∈ I, w j ≤ 2 ^ N * t) :
    t ^ (p-2) * (∑ j ∈ I with t < w j, w j ^ 2) ≤ 4 * Strong.factor p * D := by
  induction N generalizing t with
  | zero =>
    have he : (I.filter fun j ↦ t < w j) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_
      obtain ⟨hj,htj⟩ := mem_filter.mp hj
      exact (not_lt_of_ge (by simpa using hN j hj)) htj
    rw [he, sum_empty, mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Strong.factor_pos hp).le) hD
  | succ N ih =>
    have hN' (j : ℕ) (hj : j ∈ I) : w j ≤ 2^N * (2*t) := by
      rw [← mul_assoc, ← pow_succ]
      exact hN j hj
    have hsum := ih (by positivity : 0 < 2*t) hN'
    rw [Real.mul_rpow (by norm_num) ht.le, mul_assoc] at hsum
    refine (tail_step hp hs I ht).trans ?_
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (p-2))
    rw [mul_add]
    refine (add_le_add_right hsum _).trans_eq ?_
    calc
      _ = 4 * (Strong.factor p + (2 : ℝ) ^ (p-2)) * D := by ring
      _ = _ := by rw [Strong.factor_step hp]; ring

theorem tail_bound (hp : 2 < p) (hD : 0 ≤ D) (hs : SeqWeak w p D)
    (I : Finset ℕ) (ht : 0 < t) :
    t ^ (p-2) * (∑ j ∈ I with t < w j, w j ^ 2) ≤ 4 * Strong.factor p * D := by
  by_cases h : I.Nonempty
  · obtain ⟨j,_,hj⟩ := exists_max_image I w h
    obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (w j / t) (show 1 < (2 : ℝ) by norm_num)
    exact tail_finite hp hD hs ht N
      (fun i hi ↦ (hj i hi).trans ((div_lt_iff₀ ht).mp hN).le)
  · exact tail_finite hp hD hs ht 0 fun j hj ↦ (h ⟨j,hj⟩).elim

theorem input_point (hp : 2 < p) (hD : 0 ≤ D) (hs : SeqWeak w p D)
    (I : Finset ℕ) (hw : ∀ j ∈ I, 0 < w j) (ht : 0 < t) (f : Point → ℂ) (y : Point) :
    (∑ j ∈ I, t ^ (p-2) * (w j ^ 2 * ‖Strong.high f (t / (2*w j)) y‖ ^ 2)) ≤
      (2^(p-2) * (4 * Strong.factor p * D)) * ‖f y‖ ^ p := by
  by_cases hy : ‖f y‖ = 0
  · have h₀ (j : ℕ) (hj : j ∈ I) : ¬ t / (2*w j) < ‖f y‖ := by
      rw [hy]
      exact not_lt_of_ge (div_nonneg ht.le (mul_nonneg (by norm_num) (hw j hj).le))
    rw [hy, Real.zero_rpow (by linarith : p ≠ 0), mul_zero]
    exact le_of_eq (sum_eq_zero fun j hj ↦ by rw [Strong.high_sq, ite_eq_right (h₀ j hj),
      mul_zero, mul_zero])
  have hpos : 0 < ‖f y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
  let s := t / (2*‖f y‖)
  have hs₀ : 0 < s := by unfold s; positivity
  have he (j : ℕ) (hj : j ∈ I) : t / (2*w j) < ‖f y‖ ↔ s < w j := by
    have hj' := hw j hj
    unfold s
    rw [div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    ring_nf
  calc
    _ = t ^ (p-2) * ((∑ j ∈ I with s < w j, w j ^ 2) * ‖f y‖ ^ 2) := by
      rw [sum_filter, sum_mul, mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      simp only [Strong.high_sq, he j hj, ite_mul, mul_ite, mul_zero, zero_mul]
    _ = ((2 * ‖f y‖) ^ (p-2) * ‖f y‖ ^ 2) *
        (s ^ (p-2) * ∑ j ∈ I with s < w j, w j ^ 2) := by
      have ht' : t ^ (p-2) = (2 * ‖f y‖) ^ (p-2) * s ^ (p-2) := by
        rw [← Real.mul_rpow (by positivity) hs₀.le]
        unfold s
        rw [mul_div_cancel₀ _ (by positivity)]
      rw [ht']
      ring
    _ ≤ ((2 * ‖f y‖) ^ (p-2) * ‖f y‖ ^ 2) * (4 * Strong.factor p * D) :=
      mul_le_mul_of_nonneg_left (tail_bound hp hD hs I hs₀) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) hpos.le, Strong.rpow_split hp hpos.le]
      ring

end Odd4.Weighted.Above
