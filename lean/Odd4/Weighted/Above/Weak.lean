module

public import Odd4.Weighted.Above.Tail

/-!
# The weighted weak bound for real exponents greater than two

For each occurring valuation i the strict level condition forces wᵢ>0.
Truncate at t/(2wᵢ) before applying the common weak (2,2) estimate.
The sum over valuations is finite, allowing its interchange with the input
series before applying the scalar tail bound.
-/

@[expose] public section

noncomputable section

namespace Odd4.Weighted.Above

open Finset

variable {p t C D : ℝ} {w : ℕ → ℝ} {f : Point → ℂ}

theorem group_weak (h : ∀ i, Weak22 (Val i) C) (hp : 2 < p)
    (hf : Summable (fun y ↦ ‖f y‖ ^ p)) (ht : 0 < t)
    (E : Finset Point) (j a : Point → ℕ) (ha : ∀ x ∈ E, Odd (a x))
    (he : ∀ x ∈ E, t < w (j x) * ‖avg (2 ^ j x * a x) f x‖)
    (i : ℕ) (hw : 0 < w i) :
    t ^ p * ((E.filter fun x ↦ j x = i).card : ℝ) ≤
      (4*C) * (t^(p-2) * (w i ^ 2 * ∑' y, ‖Strong.high f (t / (2*w i)) y‖ ^ 2)) := by
  let F := E.filter fun x ↦ j x = i
  let s := t / (2 * w i)
  have hs : 0 < s := by unfold s; positivity
  have hlevel (x : Point) (hx : x ∈ F) : 2*s < maximal (Val i) f x := by
    obtain ⟨hxE,hxi⟩ := mem_filter.mp hx
    have h₁ := he x hxE
    rw [hxi] at h₁
    have hv : Val i (2 ^ i * a x) := ⟨a x,ha x hxE,rfl⟩
    refine lt_of_lt_of_le ?_ (Strong.avg_le_maximal hp hf hv x)
    rw [show 2*s = t / w i by unfold s; field_simp, div_lt_iff₀' hw]
    exact h₁
  have htest := Strong.level_test (h i) (val_nonempty i) hp hf hs F hlevel
  rw [Strong.rpow_split hp ht.le]
  calc
    _ = (4 * t^(p-2) * w i ^ 2) * (s ^ 2 * F.card) := by
      unfold s F
      field_simp
      ring
    _ ≤ (4 * t^(p-2) * w i ^ 2) * (C * ∑' y, ‖Strong.high f s y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left htest (by positivity)
    _ = _ := by unfold s; ring

theorem input_bound (hp : 2 < p) (hD : 0 ≤ D) (hs : SeqWeak w p D)
    (I : Finset ℕ) (hw : ∀ i ∈ I, 0 < w i) (ht : 0 < t)
    (hf : Summable (fun y ↦ ‖f y‖ ^ p)) :
    (∑ i ∈ I, t ^ (p-2) * (w i ^ 2 * ∑' y, ‖Strong.high f (t / (2*w i)) y‖ ^ 2)) ≤
      (2^(p-2) * (4 * Strong.factor p * D)) * ∑' y, ‖f y‖ ^ p := by
  have hh (i : ℕ) (hi : i ∈ I) : Summable (fun y ↦ t^(p-2) *
      (w i ^ 2 * ‖Strong.high f (t / (2*w i)) y‖ ^ 2)) := by
    have hw' := hw i hi
    exact ((Strong.high_summable hp (by positivity : 0 < t / (2*w i)) hf).mul_left _).mul_left _
  have hfac := Strong.factor_pos hp
  simpa only [tsum_mul_left] using
    Strong.sum_tsum_le I
      (fun i y ↦ t^(p-2) * (w i ^ 2 * ‖Strong.high f (t / (2*w i)) y‖ ^ 2))
      hh (fun _ _ _ ↦ by positivity)
      (fun y ↦ (2^(p-2) * (4 * Strong.factor p * D)) * ‖f y‖ ^ p)
      (hf.mul_left _) (fun _ ↦ by positivity)
      (input_point hp hD hs I hw ht f)

theorem weak_upper (hC : 0 ≤ C) (h : ∀ i, Weak22 (Val i) C)
    (hp : 2 < p) : WeakUpper p := by
  have hfac := Strong.factor_pos hp
  let K := 4*C * (2^(p-2) * (4 * Strong.factor p))
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K + 1, by positivity, ?_⟩
  intro w hw D hD hs f hf t ht E j a ha he
  let I := E.image j
  have hi (i : ℕ) (hI : i ∈ I) : 0 < w i := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hI
    refine (hw _).lt_of_ne ?_
    intro hz
    have h₀ := he x hx
    rw [← hz, zero_mul] at h₀
    exact lt_asymm ht h₀
  have hm : ∀ x ∈ E, j x ∈ I := fun _ hx ↦ mem_image_of_mem _ hx
  have hc : (E.card : ℝ) = ∑ i ∈ I, ((E.filter fun x ↦ j x = i).card : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      (sum_fiberwise_of_maps_to hm (fun _ ↦ (1 : ℝ))).symm
  rw [hc, mul_sum]
  refine (sum_le_sum (fun i hI ↦ group_weak h hp hf ht E j a ha he i (hi i hI))).trans ?_
  rw [← mul_sum]
  have hsum : 0 ≤ ∑' y, ‖f y‖ ^ p := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  refine (mul_le_mul_of_nonneg_left (input_bound hp hD hs I hi ht hf)
    (show 0 ≤ 4*C by positivity)).trans ?_
  refine le_trans (b := K * D * ∑' y, ‖f y‖ ^ p) (le_of_eq ?_) ?_
  · unfold K
    ring
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hD) hsum

end Odd4.Weighted.Above
