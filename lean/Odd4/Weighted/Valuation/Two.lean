module

public import Odd4.Weighted.Valuation.Single

/-!
# Weighted upper estimates at exponent two

The finite set of centres uses only finitely many valuation classes, even
for an unrestricted weight sequence. Summing the selected weak or trimmed
bound over these classes gives exactly the sum of their squared weights.
-/

@[expose] public section

noncomputable section

namespace Odd4.Weighted.Coset

open Finset

variable {C t : ℝ} {f : Point → ℂ} {w : ℕ → ℝ}

theorem group_trim (hC : 0 ≤ C) (h : LinearizedTrim C)
    (hf : Summable (fun y ↦ ‖f y‖ ^ 2)) (E : Finset Point)
    (j a : Point → ℕ) (ha : ∀ x ∈ E, Odd (a x)) (i : ℕ) :
    (∑ x ∈ E with j x = i, (w (j x) * value true (2 ^ j x * a x) f x) ^ 2) ≤
      w i ^ 2 * (C * ∑' y, ‖f y‖ ^ 2) := by
  let T := E.filter fun x ↦ j x = i
  have ht := selected_trim hC h i hf T a (fun _ hx ↦ ha _ (mem_filter.mp hx).1)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht (sq_nonneg (w i)))
  rw [mul_sum]
  exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2, value_true, mul_pow]

theorem strong_trim_two (hC : 0 ≤ C) (h : LinearizedTrim C) : StrongUpper true 2 := by
  refine ⟨C+1,by positivity,?_⟩
  intro w _ D hD hw f hf E j a ha
  let I := E.image j
  have hm : ∀ x ∈ E, j x ∈ I := fun _ hx ↦ mem_image_of_mem _ hx
  have hsum := hw I
  simp only [Real.rpow_two] at hsum hf ⊢
  have hn : 0 ≤ ∑' y, ‖f y‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum fun i _ ↦ group_trim (w := w) hC h hf E j a ha i).trans ?_
  rw [← sum_mul]
  calc
    _ ≤ D * (C * ∑' y, ‖f y‖ ^ 2) := mul_le_mul_of_nonneg_right hsum (mul_nonneg hC hn)
    _ = C * D * ∑' y, ‖f y‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hD) hn

theorem group_weak_two (hC : 0 ≤ C) (h : LinearizedTrim C)
    (hf : Summable (fun y ↦ ‖f y‖ ^ 2)) (ht : 0 < t)
    (E : Finset Point) (j a : Point → ℕ) (ha : ∀ x ∈ E, Odd (a x))
    (he : ∀ x ∈ E, t < w (j x) * ‖avg (2 ^ j x * a x) f x‖)
    (i : ℕ) (hw : 0 < w i) :
    t ^ 2 * ((E.filter fun x ↦ j x = i).card : ℝ) ≤
      w i ^ 2 * ((4*C + 81/16) * ∑' y, ‖f y‖ ^ 2) := by
  let T := E.filter fun x ↦ j x = i
  have h₀ (x : Point) (hx : x ∈ T) : t / w i < ‖avg (2^i * a x) f x‖ := by
    have h₁ := he x (mem_filter.mp hx).1
    rw [(mem_filter.mp hx).2] at h₁
    exact (div_lt_iff₀' hw).mpr h₁
  have hb := selected_weak hC h i hf (div_pos ht hw) T a
    (fun x hx ↦ ha x (mem_filter.mp hx).1) h₀
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (sq_nonneg (w i)))
  unfold T
  field_simp

theorem weak_two (hC : 0 ≤ C) (h : LinearizedTrim C) : WeakUpperTwo := by
  refine ⟨4*C+81/16,by positivity,?_⟩
  intro w hw D _ hs f hf t ht E j a ha he
  let I := E.image j
  have hm : ∀ x ∈ E, j x ∈ I := fun _ hx ↦ mem_image_of_mem _ hx
  have hpos (i : ℕ) (hi : i ∈ I) : 0 < w i := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    refine (hw _).lt_of_ne ?_
    intro hz
    have h₀ := he x hx
    rw [← hz, zero_mul] at h₀
    exact lt_asymm ht h₀
  have hsum := hs I
  simp only [Real.rpow_two] at hsum hf ⊢
  have hc : (E.card : ℝ) = ∑ i ∈ I, ((E.filter fun x ↦ j x = i).card : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      (sum_fiberwise_of_maps_to hm (fun _ ↦ (1 : ℝ))).symm
  have hn : 0 ≤ ∑' y, ‖f y‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  rw [hc, mul_sum]
  refine (sum_le_sum fun i hi ↦ group_weak_two hC h hf ht E j a ha he i (hpos i hi)).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq (by ring)

end Odd4.Weighted.Coset
