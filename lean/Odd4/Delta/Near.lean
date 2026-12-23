module

public import Odd4.Delta.Cancellation
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Delta

/-!
# Estimates at small frequencies

The fine-grid and coarse-grid samples have the same continuous transform.
Their difference therefore has a sixth-power bound in the coarser mesh.
Summation over at most `R/q` rows and the exact cancellation on the
coarse grid give a uniform estimate for the normalised coefficients.
-/

open Odd4.Low
open scoped FourierTransform

theorem ratio_le_two {R q : ℕ} (hR : 0 < R) (hq : q ≤ 2 * R) :
    ratio R q ≤ 2 := by
  rw [ratio, div_le_iff₀ (by positivity)]
  exact_mod_cast hq

theorem ratio_one_le {R q : ℕ} (hq : 0 < q) :
    ratio R 1 ≤ ratio R q := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast hq) (by positivity)

theorem scale_identity (R q : ℕ) (t : ℤ) :
    ratio R q * |(t : ℝ)| = q * |(t : ℝ)| / R := by
  rw [ratio, div_mul_eq_mul_div]

theorem scale_plus (A : ℝ) (R q : ℕ) (t : ℤ) :
    A * q * (1 + |(t : ℝ)|) / R = A * (ratio R q + ratio R q * |(t : ℝ)|) := by
  unfold ratio
  ring

theorem norm_prefactor {R : ℕ} (hR : 64 ≤ R) : ‖(κ R : ℂ) / 256‖ ≤ 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (κ_pos hR)]
  norm_num
  linarith [κ_le hR]

theorem sample_compare {g : ℝ → ℂ} {C : ℝ} (h : SampleBounds g C) {s b a : ℝ}
    (hb : 0 < b) (hbs : b ≤ s) (ha : s * |a| ≤ 1 / 2) :
    ‖sample g b a - sample g s a‖ ≤ 2 * C * s ^ 6 := by
  have hs := hb.trans_le hbs
  have ha' := (mul_le_mul_of_nonneg_right hbs (abs_nonneg a)).trans ha
  have h1 := (h.error hb ha').trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hbs 6) h.nonneg)
  have h2 := h.error hs ha
  have ht := norm_sub_le_norm_sub_add_norm_sub (sample g b a) (𝓕 g a) (sample g s a)
  rw [norm_sub_rev (𝓕 g a)] at ht
  linarith

theorem profile_compare {C : ℝ} (hφ : SampleBounds φ C) (hw : SampleBounds w C)
    {b s u τ : ℝ} (hb : 0 < b) (hbs : b ≤ s) (ha : s * |u * τ| ≤ 1 / 2) :
    ‖profile u b τ - profile u s τ‖ ≤ 4 * C * s ^ 6 := by
  have h1 := sample_compare hφ hb hbs ha
  have h2 := sample_compare hw hb hbs ha
  rw [profile, profile, sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul]
  apply (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (norm_w u))
    (mul_le_of_le_one_left (norm_nonneg _) (norm_φ u))).trans
  linarith

theorem coarse_band {R q l : ℕ} (hR : 0 < R) (hq : 0 < q) (hl : l ≤ R / q)
    {t : ℤ} (ht : ratio R q * |(t : ℝ)| ≤ 1) :
    ratio R q * |ratio R q * l * scaledFreq t| ≤ 1 / 2 := by
  have hs := ratio_pos hR hq
  have hu : 0 ≤ ratio R q * l := by positivity
  rw [abs_mul, abs_of_nonneg hu, scaledFreq, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 256)]
  have h1 := ratio_index_le hR hl
  have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (t : ℝ))
  nlinarith [mul_le_mul_of_nonneg_left h2 hs.le]

theorem coarse_sum_error {R q : ℕ} (hR : 0 < R) (hq : 0 < q) (hq' : q ≤ 2 * R)
    {C : ℝ} (hφ : SampleBounds φ C) (hw : SampleBounds w C)
    {t : ℤ} (ht : ratio R q * |(t : ℝ)| ≤ 1) :
    ‖(∑ l ∈ Icc 1 (R / q),
       profile (ratio R q * l) (mesh R (q * l)) (scaledFreq t)) -
       sample w (ratio R q) 0 / 2‖ ≤ 64 * C * ratio R q := by
  rw [← coarse_sum hR hq (scaledFreq t), ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _l ∈ Icc 1 (R / q), 4 * C * ratio R q ^ 6 := by
      refine sum_le_sum fun l hl => ?_
      obtain ⟨hl0, hlR⟩ := mem_Icc.mp hl
      exact profile_compare hφ hw (mesh_pos hR (Nat.mul_pos hq hl0))
        (mesh_le_ratio hR hq hl0) (coarse_band hR hq hlR ht)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      have hs := ratio_pos hR hq
      have h0 := hφ.nonneg
      have hm := ratio_index_le (q := q) (l := R / q) hR le_rfl
      have h4 := pow_le_pow_left₀ hs.le (ratio_le_two hR hq') 4
      calc
        _ = 4 * C * ratio R q * (ratio R q ^ 4 * (ratio R q * ((R / q : ℕ) : ℝ))) := by ring
        _ ≤ 4 * C * ratio R q * (2 ^ 4 * 1) := by gcongr
        _ = _ := by ring

theorem coarse_normalization {R : ℕ} (hR : 64 ≤ R) :
    (κ R : ℂ) / 256 * (sample w (ratio R 1) 0 / 2) = 1 / 256 := by
  have hr : 0 < R := by omega
  have hr' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have he : (κ R : ℂ) * mass R = R := by exact_mod_cast κ_mass hR
  rw [sample_coarse_one hr]
  field_simp
  linear_combination he

theorem dft_raw_near {R q : ℕ} (hR : 64 ≤ R) (hq : 0 < q) (hq' : q ≤ 2 * R)
    {C : ℝ} (hφ : SampleBounds φ C) (hw : SampleBounds w C)
    {t : ℤ} (ht : ratio R q * |(t : ℝ)| ≤ 1) :
    ‖dft R (raw R q) t - 1/256‖ ≤ 96 * C * ratio R q := by
  have hr : 0 < R := by omega
  have hs := ratio_pos hr hq
  have h0 := hφ.nonneg
  have hc := sample_compare hw (ratio_pos hr (by decide : 0 < 1))
    (ratio_one_le hq) (a := 0) (by norm_num)
  rw [norm_sub_rev] at hc
  have h5 := pow_le_pow_left₀ hs.le (ratio_le_two hr hq') 5
  have hc' : ‖sample w (ratio R q) 0 / 2 - sample w (ratio R 1) 0 / 2‖ ≤
      32 * C * ratio R q := by
    rw [← sub_div, norm_div, Complex.norm_ofNat]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    apply hc.trans
    nlinarith [mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * C * ratio R q by positivity)]
  rw [dft_raw hr hq, ← coarse_normalization hR, ← mul_sub, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (norm_prefactor hR)).trans
  apply (norm_sub_le_norm_sub_add_norm_sub _ (sample w (ratio R q) 0 / 2) _).trans
  exact (add_le_add (coarse_sum_error hr hq hq' hφ hw ht) hc').trans_eq (by ring)

end Odd4.Delta
