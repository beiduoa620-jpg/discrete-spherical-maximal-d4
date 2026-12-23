module

public import Odd4.Delta.Inversion
public import Odd4.Delta.Identity

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Delta

/-!
# Fourier coefficients of the divisor weights

The fine mesh is `1/(d R)` for a divisor `d = q*l`. The coarse mesh is
`q/R`. On both grids we evaluate the Fourier transform at the same
frequency `(d/R) * (t/256)`.
-/

open Odd4.Low

def mesh (R d : ℕ) : ℝ := ((d : ℝ) * R)⁻¹
def ratio (R q : ℕ) : ℝ := (q : ℝ) / R
def scaledFreq (t : ℤ) : ℝ := (t : ℝ) / 256

theorem mesh_pos {R d : ℕ} (hR : 0 < R) (hd : 0 < d) : 0 < mesh R d := by
  unfold mesh
  positivity

theorem ratio_pos {R q : ℕ} (hR : 0 < R) (hq : 0 < q) : 0 < ratio R q := by
  unfold ratio
  positivity

theorem ratio_mul (R q l : ℕ) : ratio R (q * l) = ratio R q * l := by
  unfold ratio
  push_cast
  ring

theorem ratio_index_le {R q l : ℕ} (hR : 0 < R) (hl : l ≤ R / q) :
    ratio R q * l ≤ 1 := by
  rw [← ratio_mul, ratio, div_le_one (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_left q hl).trans (Nat.mul_div_le R q)

theorem mesh_le_ratio {R q l : ℕ} (hR : 0 < R) (hq : 0 < q) (hl : 0 < l) :
    mesh R (q * l) ≤ ratio R q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (1 : ℝ) ≤ (↑(q * l) : ℝ) := by exact_mod_cast Nat.mul_pos hq hl
  rw [mesh, ratio, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hq' h1)

theorem wave_phase {R d : ℕ} (hR : 0 < R) (hd : 0 < d) (t m : ℤ) :
    wave (mesh R d * m * (ratio R d * scaledFreq t)) = phase R t (-m) := by
  unfold wave phase mesh ratio scaledFreq
  have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  congr 1
  push_cast
  field_simp

def profile (u b τ : ℝ) : ℂ := w u * sample φ b (u * τ) - φ u * sample w b (u * τ)

theorem profile_finset (u b τ : ℝ) (S : Finset ℤ)
    (hS : ∀ k : ℤ, k ∉ S → 1 ≤ |b * k|) :
    profile u b τ =
      (b : ℂ) * ∑ k ∈ S, wave (b * k * (u * τ)) * alt u (b * k) := by
  have hφ : (∑' k : ℤ, wave (b * k * (u * τ)) * φ (b * k)) =
      ∑ k ∈ S, wave (b * k * (u * τ)) * φ (b * k) :=
    tsum_eq_sum fun k hk => by rw [φ_vanish (hS k hk), mul_zero]
  have hw : (∑' k : ℤ, wave (b * k * (u * τ)) * w (b * k)) =
      ∑ k ∈ S, wave (b * k * (u * τ)) * w (b * k) :=
    tsum_eq_sum fun k hk => by rw [w_vanish (hS k hk), mul_zero]
  rw [profile, sample, sample, hφ, hw]
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl (fun k _ => ?_)
  unfold alt
  ring

theorem mesh_outside {R d : ℕ} (hR : 0 < R) (hd : 0 < d) (hdR : d ≤ R)
    (m : ℤ) (hm : m ∉ freq R) : 1 ≤ |mesh R d * m| := by
  have hfar : 80 * (R : ℤ) ^ 2 < |m| := lt_of_not_ge (fun h => hm (freq_mem hR h))
  have hfar' : 80 * (R : ℝ) ^ 2 < |(m : ℝ)| := by exact_mod_cast hfar
  rw [mesh, inv_mul_eq_div, abs_div, abs_of_pos (by positivity : 0 < (d : ℝ) * R),
    one_le_div (by positivity)]
  have : (d : ℝ) ≤ R := by exact_mod_cast hdR
  nlinarith

theorem profile_fine {R d : ℕ} (hR : 0 < R) (hd : 0 < d) (hdR : d ≤ R) (t : ℤ) :
    profile (ratio R d) (mesh R d) (scaledFreq t) =
      (mesh R d : ℂ) * ∑ m ∈ freq R, factor R d m * phase R t (-m) := by
  rw [profile_finset _ _ _ (freq R) (mesh_outside hR hd hdR)]
  congr 1
  refine sum_congr rfl (fun m _ => ?_)
  rw [wave_phase hR hd, mul_comm]
  simp only [mesh, inv_mul_eq_div, ratio, factor]

theorem dft_raw {R q : ℕ} (hR : 0 < R) (hq : 0 < q) (t : ℤ) :
    dft R (raw R q) t =
      (κ R : ℂ) / 256 * ∑ l ∈ Icc 1 (R / q),
        profile (ratio R q * l) (mesh R (q * l)) (scaledFreq t) := by
  have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  simp only [dft, raw, sum_mul, mul_assoc]
  rw [sum_comm, sum_div, mul_sum]
  apply sum_congr rfl
  intro l hl
  have hd := Nat.mul_pos hq (mem_Icc.mp hl).1
  have hdR := (Nat.mul_le_mul_left q (mem_Icc.mp hl).2).trans (Nat.mul_div_le R q)
  have hd' : (↑(q * l) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← ratio_mul, profile_fine hR hd hdR, ← mul_sum]
  have hm : (mesh R (q * l) : ℂ) = ((↑(q * l) : ℂ) * R)⁻¹ := by simp [mesh]
  have hp : (period R : ℂ) = 256 * (R : ℂ) ^ 2 := by simp [period]
  rw [hm, hp]
  field_simp

end Odd4.Delta
