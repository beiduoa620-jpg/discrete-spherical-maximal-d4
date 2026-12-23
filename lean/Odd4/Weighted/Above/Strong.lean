module

public import Odd4.Strong.Above
public import Odd4.Weighted.Statement

/-!
# Weighted strong estimates above two

For each valuation group, both the full and the trimmed quantities are
bounded by the maximal average of the nonnegative modulus of the input.
The groups are disjoint subsets of the original finite set of centres.
-/

@[expose] public section

noncomputable section

namespace Odd4.Weighted.Above

open Finset

variable {p C D : ℝ} {w : ℕ → ℝ} {f : Point → ℂ}

theorem val_nonempty (j : ℕ) : ∃ n, Val j n := ⟨2^j * 1, 1, odd_one, rfl⟩

def modulusInput (f : Point → ℂ) (y : Point) : ℂ := (‖f y‖ : ℂ)

@[simp] theorem modulusInput_norm (f : Point → ℂ) (y : Point) : ‖modulusInput f y‖ = ‖f y‖ := by
  rw [modulusInput, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

theorem modulusInput_summable (hf : Summable (fun y ↦ ‖f y‖ ^ p)) :
    Summable (fun y ↦ ‖modulusInput f y‖ ^ p) := by simpa only [modulusInput_norm] using hf

theorem value_le_modulus (b : Bool) (n : ℕ) (f : Point → ℂ) (x : Point) :
    value b n f x ≤ ‖avg n (modulusInput f) x‖ := by
  have he : avg n (modulusInput f) x = (avgR n (fun y ↦ ‖f y‖) x : ℂ) := by
    simp only [avg, avgR, modulusInput, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans (b := avgR n (fun y ↦ ‖f y‖) x) ?_ (le_abs_self _)
  cases b
  · exact norm_avg_le n f x
  · exact trim_le_avgR n (fun y ↦ norm_nonneg (f y)) x

theorem group_strong (hC : 0 ≤ C) (h : ∀ j, Weak22 (Val j) C)
    (hp : 2 < p) (b : Bool) (hw : ∀ i, 0 ≤ w i)
    (hf : Summable (fun y ↦ ‖f y‖ ^ p)) (E : Finset Point) (j a : Point → ℕ)
    (ha : ∀ x ∈ E, Odd (a x)) (i : ℕ) :
    (∑ x ∈ E with j x = i, (w (j x) * value b (2 ^ j x * a x) f x) ^ p) ≤
      w i ^ p * (Strong.cost C p * ∑' y, ‖f y‖ ^ p) := by
  have hs := modulusInput_summable hf
  obtain ⟨hsum, hbound⟩ := (h i).strongP (val_nonempty i) hC p hp (modulusInput f) hs
  simp only [modulusInput_norm] at hbound
  have h₀ (x : Point) := Strong.maximal_nonneg (val_nonempty i) hp hs x
  have hg : (∑ x ∈ E with j x = i, maximal (Val i) (modulusInput f) x ^ p) ≤
      Strong.cost C p * ∑' y, ‖f y‖ ^ p := by
    exact (hsum.sum_le_tsum _ (fun x _ ↦ Real.rpow_nonneg (h₀ x) _)).trans hbound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg (hw i) p))
  rw [mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hxE,hxi⟩ := mem_filter.mp hx
  rw [hxi, Real.mul_rpow (hw i) (value_nonneg _ _ _ _)]
  have hv : Val i (2 ^ i * a x) := ⟨a x,ha x hxE,rfl⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (value_nonneg _ _ _ _)
    ((value_le_modulus _ _ _ _).trans (Strong.avg_le_maximal hp hs hv x)) (by linarith))
    (Real.rpow_nonneg (hw _) _)

theorem strong_upper (hC : 0 ≤ C) (h : ∀ j, Weak22 (Val j) C)
    (hp : 2 < p) (b : Bool) : StrongUpper b p := by
  have hc := Strong.cost_nonneg hC hp
  refine ⟨Strong.cost C p + 1, by positivity, ?_⟩
  intro w hw D hD hs f hf E j a ha
  let I := E.image j
  have hI : ∀ x ∈ E, j x ∈ I := fun _ hx ↦ mem_image_of_mem _ hx
  have hn : 0 ≤ ∑' y, ‖f y‖ ^ p := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← sum_fiberwise_of_maps_to hI]
  refine (sum_le_sum fun i _ ↦ group_strong hC h hp b hw hf E j a ha i).trans ?_
  rw [← sum_mul]
  calc
    _ ≤ D * (Strong.cost C p * ∑' y, ‖f y‖ ^ p) :=
      mul_le_mul_of_nonneg_right (hs I) (mul_nonneg hc hn)
    _ = (Strong.cost C p * D) * ∑' y, ‖f y‖ ^ p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hD) hn

end Odd4.Weighted.Above
