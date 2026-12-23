module

public import Odd4.Delta.Coefficients

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Delta

/-!
# Cancellation on the second sampling grid

On the mesh `s = q / R`, a double sum with the same index range on
both axes appears. The product of the two indices is symmetric, while
the determinant of the two cutoff functions is alternating.
-/

open Odd4.Low

theorem sum_signed (g : ℤ → ℂ) (N : ℕ) :
    (∑ k ∈ Icc (-(N : ℤ)) (N : ℤ), g k) =
      g 0 + ∑ k ∈ Icc 1 N, (g k + g (-(k : ℤ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hi : Icc (-((N+1 : ℕ) : ℤ)) ((N+1 : ℕ) : ℤ) =
        insert (-((N+1 : ℕ) : ℤ)) (insert ((N+1 : ℕ) : ℤ) (Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    have hj : Icc 1 (N+1) = insert (N+1) (Icc 1 N) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hi, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, hj,
      sum_insert (by simp only [mem_Icc]; omega)]
    ring

theorem coarse_outside {R q : ℕ} (hR : 0 < R) (hq : 0 < q)
    (k : ℤ) (hk : k ∉ Icc (-((R / q : ℕ) : ℤ)) ((R / q : ℕ) : ℤ)) :
    1 ≤ |ratio R q * k| := by
  have h : R / q < k.natAbs := by
    rw [mem_Icc] at hk
    omega
  have h' : R < k.natAbs * q := (Nat.div_lt_iff_lt_mul hq).mp h
  have h'' : (R : ℝ) ≤ |(k : ℝ)| * q := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast h'.le
  rw [abs_mul, abs_of_pos (ratio_pos hR hq), ratio, div_mul_eq_mul_div,
    one_le_div (by positivity)]
  rwa [mul_comm]

theorem sample_coarse_w {R q : ℕ} (hR : 0 < R) (hq : 0 < q) :
    sample w (ratio R q) 0 =
      (ratio R q : ℂ) * 2 * ∑ l ∈ Icc 1 (R / q), w (ratio R q * l) := by
  unfold sample
  simp only [mul_zero, wave_zero, one_mul]
  rw [tsum_eq_sum (s := Icc (-((R / q : ℕ) : ℤ)) ((R / q : ℕ) : ℤ))
      (fun k hk => w_vanish (coarse_outside hR hq k hk)), sum_signed]
  simp only [Int.cast_zero, mul_zero, w_zero, zero_add, Int.cast_natCast, Int.cast_neg,
    mul_neg, w_neg, ← two_mul, ← mul_sum, mul_assoc]

theorem sample_coarse_one {R : ℕ} (hR : 0 < R) :
    sample w (ratio R 1) 0 = ((R : ℂ)⁻¹ * 2) * (mass R : ℂ) := by
  rw [sample_coarse_w hR (by decide)]
  simp only [ratio, Nat.cast_one, mul_one, Nat.div_one, Complex.ofReal_inv,
    Complex.ofReal_natCast, mass, Complex.ofReal_sum, w, div_eq_inv_mul]

private def paired (s τ : ℝ) (l k : ℕ) : ℂ :=
  (wave (s * k * (s * l * τ)) + wave (-(s * k * (s * l * τ)))) * alt (s * l) (s * k)

private theorem paired_swap (s τ : ℝ) (l k : ℕ) : paired s τ l k = -paired s τ k l := by
  have h : s * (k : ℝ) * (s * l * τ) = s * l * (s * k * τ) := by ring
  unfold paired
  rw [h, alt_swap, mul_neg]

private theorem paired_cancel (s τ : ℝ) (I : Finset ℕ) :
    ∑ l ∈ I, ∑ k ∈ I, paired s τ l k = 0 := by
  have he : (∑ l ∈ I, ∑ k ∈ I, paired s τ l k) =
      -(∑ l ∈ I, ∑ k ∈ I, paired s τ l k) := by
    conv_rhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => paired_swap s τ l k
  have hh := eq_neg_iff_add_eq_zero.mp he
  rw [← two_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left two_ne_zero

private theorem coarse_row {R q : ℕ} (hR : 0 < R) (hq : 0 < q) (τ : ℝ) (l : ℕ) :
    profile (ratio R q * l) (ratio R q) τ =
      (ratio R q : ℂ) *
        (w (ratio R q * l) + ∑ k ∈ Icc 1 (R / q), paired (ratio R q) τ l k) := by
  rw [profile_finset _ _ _ _ (coarse_outside hR hq), sum_signed]
  simp only [Int.cast_zero, mul_zero, zero_mul, wave_zero, one_mul, alt_zero,
    Int.cast_natCast, Int.cast_neg, mul_neg, neg_mul, alt_neg, paired, add_mul]

/-- After cancellation the main term is independent of the frequency `τ`. -/
theorem coarse_sum {R q : ℕ} (hR : 0 < R) (hq : 0 < q) (τ : ℝ) :
    ∑ l ∈ Icc 1 (R / q), profile (ratio R q * l) (ratio R q) τ =
      sample w (ratio R q) 0 / 2 := by
  simp only [coarse_row hR hq, ← mul_sum, sum_add_distrib, paired_cancel, add_zero]
  rw [sample_coarse_w hR hq]
  ring

end Odd4.Delta
