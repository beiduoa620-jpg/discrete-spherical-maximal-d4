module

public import Odd4.Delta.Near

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Delta

/-!
# Large frequencies and uniform decay

The unscaled frequency `t` lies in the interval of length `256 R²`.
At every fine mesh the transform argument lies within half the dual period.
Thus we can sum the sixth-power decay over all rows, without any loss in R.
-/

open Odd4.Low

theorem fine_band {R d : ℕ} (hR : 0 < R) (hd : 0 < d)
    {t : ℤ} (ht : t ∈ freq R) :
    mesh R d * |ratio R d * scaledFreq t| ≤ 1 / 2 := by
  have hn := freq_size ht
  rw [abs_mul, abs_of_pos (ratio_pos hR hd), scaledFreq, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 256)]
  unfold mesh ratio
  field_simp
  linarith

theorem profile_decay {C : ℝ} (hφ : SampleBounds φ C) (hw : SampleBounds w C)
    {u τ b : ℝ} (hb : 0 < b) (ha : b * |u * τ| ≤ 1/2) :
    |u * τ| ^ 6 * ‖profile u b τ‖ ≤ 2 * C := by
  have h1 := hφ.decay hb ha
  have h2 := hw.decay hb ha
  have hh : ‖profile u b τ‖ ≤ ‖sample φ b (u * τ)‖ + ‖sample w b (u * τ)‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (norm_w _))
      (mul_le_of_le_one_left (norm_nonneg _) (norm_φ _))
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ |u * τ| ^ 6)).trans
  rw [mul_add, two_mul]
  exact add_le_add h1 h2

theorem row_decay {R q l : ℕ} (hR : 0 < R) (hq : 0 < q) (hl : 0 < l)
    {C : ℝ} (hφ : SampleBounds φ C) (hw : SampleBounds w C)
    {t : ℤ} (ht : t ∈ freq R) :
    (ratio R q * |(t : ℝ)|) ^ 6 *
        ‖profile (ratio R q * l) (mesh R (q * l)) (scaledFreq t)‖ ≤
      256 ^ 6 * (2 * C) * (1 / (l : ℝ) ^ 6) := by
  have hd := Nat.mul_pos hq hl
  have hband := fine_band hR hd ht
  rw [ratio_mul] at hband
  have h := profile_decay hφ hw (mesh_pos hR hd) hband
  have he :
      |ratio R q * l * scaledFreq t| = ratio R q * |(t : ℝ)| * l / 256 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (ratio_pos hR hq).le (Nat.cast_nonneg _)),
      scaledFreq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256)]
    ring
  rw [he, div_pow, mul_pow (ratio R q * _), div_mul_eq_mul_div] at h
  rw [div_le_iff₀ (by positivity)] at h
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  exact (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h)

def highConst (C : ℝ) : ℝ := (256 : ℝ) ^ 6 * (2 * C) * ∑' l : ℕ, 1 / (l : ℝ) ^ 6

theorem highConst_nonneg {C : ℝ} (h : 0 ≤ C) : 0 ≤ highConst C :=
  mul_nonneg (by positivity) (tsum_nonneg (fun _ => by positivity))

theorem dft_raw_high {R q : ℕ} (hR : 64 ≤ R) (hq : 0 < q)
    {C : ℝ} (hφ : SampleBounds φ C) (hw : SampleBounds w C)
    {t : ℤ} (ht : t ∈ freq R) :
    (ratio R q * |(t : ℝ)|) ^ 6 * ‖dft R (raw R q) t‖ ≤ highConst C := by
  have hr : 0 < R := by omega
  have hc := hφ.nonneg
  have hn : 0 ≤ (ratio R q * |(t : ℝ)|) ^ 6 := by positivity
  rw [dft_raw hr hq, norm_mul]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (norm_prefactor hR)) hn).trans
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hn).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ l ∈ Icc 1 (R / q), (256 : ℝ) ^ 6 * (2 * C) * (1 / (l : ℝ) ^ 6) :=
      sum_le_sum fun _ hl => row_decay hr hq (mem_Icc.mp hl).1 hφ hw ht
    _ ≤ _ := by
      rw [← mul_sum, highConst]
      exact mul_le_mul_of_nonneg_left
        ((Real.summable_one_div_nat_pow (p := 6)).mpr (by decide) |>.sum_le_tsum _
          (fun _ _ => by positivity)) (by positivity)

def bound (C : ℝ) : ℝ := 64 * (1 + 192 * C + highConst C)

theorem bound_ge_one {C : ℝ} (hC : 0 ≤ C) : 1 ≤ bound C := by
  unfold bound
  linarith [highConst_nonneg hC]

theorem dft_raw_decay {R q : ℕ} (hR : 64 ≤ R) (hq : 0 < q) (hq' : q ≤ 2 * R)
    {C : ℝ} (hφ : SampleBounds φ C) (hw : SampleBounds w C)
    {t : ℤ} (ht : t ∈ freq R) :
    ‖dft R (raw R q) t‖ ≤ bound C / (1 + (q : ℝ) * |(t : ℝ)| / R) ^ 6 := by
  have hr : 0 < R := by omega
  have hs := ratio_pos hr hq
  have hc := hφ.nonneg
  have hc' := highConst_nonneg hc
  rw [← scale_identity, le_div_iff₀ (by positivity), mul_comm]
  rcases le_total (ratio R q * |(t : ℝ)|) 1 with h | h
  · have h0 := dft_raw_near hR hq hq' hφ hw h
    have h1 := norm_le_norm_sub_add (dft R (raw R q) t) (1 / 256)
    norm_num at h1
    have h2 : ‖dft R (raw R q) t‖ ≤ 1 + 192 * C := by
      nlinarith [mul_le_mul_of_nonneg_left (ratio_le_two hr hq') hc]
    apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (add_le_add_right h (1 : ℝ)) 6)
      (norm_nonneg _)).trans
    unfold bound
    linarith
  · have h1 := dft_raw_high hR hq hφ hw ht
    have h2 : 1 + ratio R q * |(t : ℝ)| ≤ 2 * (ratio R q * |(t : ℝ)|) := by linarith
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 6)
      (norm_nonneg _)).trans
    rw [mul_pow, mul_assoc, bound]
    linarith

theorem dft_raw_compare {R q : ℕ} (hR : 64 ≤ R) (hq : 0 < q) (hq' : q ≤ 2 * R)
    {C : ℝ} (hφ : SampleBounds φ C) (hw : SampleBounds w C)
    {t : ℤ} (ht : |t| ≤ (R : ℤ)) :
    ‖dft R (raw R q) t - 1 / 256‖ ≤ bound C * q * (1 + |(t : ℝ)|) / R := by
  have hr : 0 < R := by omega
  have hs := ratio_pos hr hq
  have hc := hφ.nonneg
  have hc' := highConst_nonneg hc
  have hb := bound_ge_one hc
  rw [scale_plus]
  rcases le_total (ratio R q * |(t : ℝ)|) 1 with h | h
  · refine (dft_raw_near hR hq hq' hφ hw h).trans ?_
    apply mul_le_mul _ (le_add_of_nonneg_right (by positivity)) hs.le (by linarith)
    unfold bound
    linarith
  · have ht' := freq_mem hr (ht.trans (by
      have hp : (1 : ℤ) ≤ R := by omega
      nlinarith))
    have hhigh := dft_raw_high hR hq hφ hw ht'
    have hh : 1 ≤ (ratio R q * |(t : ℝ)|) ^ 6 := one_le_pow₀ h
    have he : ‖dft R (raw R q) t‖ ≤ highConst C :=
      (le_mul_of_one_le_left (norm_nonneg _) hh).trans hhigh
    apply (norm_sub_le _ _).trans
    apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans hb) (by linarith))
    unfold bound
    norm_num
    linarith

end Odd4.Delta
