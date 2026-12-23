module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Delta

/-!
# Sampling compactly supported smooth functions

We use one-dimensional Poisson summation at the origin, with frequency
parameter `a` and mesh `b`. Separating the term at zero gives a uniform
error on the range `b * |a| ≤ 1/2`.
-/

open MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff

/-- Fourier phase with the analysis sign. -/
def wave (u : ℝ) : ℂ := Complex.exp (((-2 * Real.pi * u : ℝ) : ℂ) * Complex.I)

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]

@[simp] theorem norm_wave (u : ℝ) : ‖wave u‖ = 1 := by
  simp [wave, Complex.norm_exp]

theorem wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def sample (f : ℝ → ℂ) (b a : ℝ) : ℂ :=
  (b : ℂ) * ∑' k : ℤ, wave (b * k * a) * f (b * k)

theorem fourier_eq_wave (f : ℝ → ℂ) (a : ℝ) :
    𝓕 f a = ∫ v : ℝ, wave (v * a) * f v := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [wave, smul_eq_mul, mul_assoc]

theorem fourier_scaled (f : ℝ → ℂ) {b : ℝ} (hb : 0 < b) (a j : ℝ) :
    (b : ℂ) * 𝓕 (fun v : ℝ => wave (b * v * a) * f (b * v)) j =
      𝓕 f (a + j / b) := by
  rw [fourier_eq_wave, fourier_eq_wave]
  have heq (v : ℝ) : wave (v * j) * (wave (b * v * a) * f (b * v)) =
      wave (b * v * (a + j / b)) * f (b * v) := by
    rw [← mul_assoc, ← wave_add]
    congr 2
    field_simp
    ring
  simp_rw [heq]
  rw [Measure.integral_comp_mul_left (fun x => wave (x * (a + j / b)) * f x) b,
      abs_of_pos (inv_pos.mpr hb), Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne'), one_mul]

theorem sample_poisson {f : ℝ → ℂ} (hc : HasCompactSupport f) (hs : ContDiff ℝ ∞ f)
    {b : ℝ} (hb : 0 < b) (a : ℝ) :
    sample f b a = ∑' j : ℤ, 𝓕 f (a + j / b) := by
  let g : ℝ → ℂ := fun v => wave (b * v * a) * f (b * v)
  have hgc : HasCompactSupport g :=
    HasCompactSupport.mul_left (hc.comp_smul hb.ne')
  have hgs : ContDiff ℝ ∞ g := by
    refine ContDiff.mul ?_ (hs.comp (contDiff_const.mul contDiff_id))
    change ContDiff ℝ ∞ (fun v : ℝ =>
      Complex.exp (Complex.ofRealCLM (-2 * Real.pi * (b * v * a)) * Complex.I))
    fun_prop
  let G : 𝓢(ℝ, ℂ) := hgc.toSchwartzMap hgs
  have hp := G.tsum_eq_tsum_fourier 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one, SchwartzMap.fourier_coe] at hp
  change (b : ℂ) * (∑' k : ℤ, G k) = _
  rw [hp, ← tsum_mul_left]
  exact tsum_congr (fun j => fourier_scaled f hb a j)

theorem exists_decay {f : ℝ → ℂ} (hc : HasCompactSupport f) (hs : ContDiff ℝ ∞ f) :
    ∃ A : ℝ, 0 < A ∧ ∀ u : ℝ, |u| ^ 6 * ‖𝓕 f u‖ ≤ A := by
  let g : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hs
  let F : 𝓢(ℝ, ℂ) := 𝓕 g
  refine ⟨(SchwartzMap.seminorm ℝ 6 0) F + 1, by positivity, fun u => ?_⟩
  have h := SchwartzMap.norm_pow_mul_le_seminorm ℝ F 6 u
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_add_of_nonneg_right zero_le_one)

/-- Weight for the nonzero frequencies in the Poisson formula. -/
def invSix (j : ℤ) : ℝ := 1 / |(j : ℝ)| ^ 6

theorem invSix_nonneg (j : ℤ) : 0 ≤ invSix j := by
  unfold invSix
  positivity

theorem invSix_summable : Summable invSix := by
  have he : Even (6 : ℕ) := ⟨3, rfl⟩
  unfold invSix
  simpa only [he.pow_abs] using
    (Real.summable_one_div_int_pow (p := 6)).mpr (by decide)

private theorem alias_lower {b a : ℝ} (hb : 0 < b) (ha : b * |a| ≤ 1 / 2)
    {j : ℤ} (hj : j ≠ 0) : |(j : ℝ)| ≤ 2 * b * |a + j / b| := by
  have hj' : (1 : ℝ) ≤ |(j : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |j| by have := abs_pos.mpr hj; omega)
  have ht : |(j : ℝ)| ≤ b * |a + j / b| + b * |a| := by
    calc
      _ = |b * (a + j / b) - b * a| := by
        congr 1
        field_simp
        ring
      _ ≤ |b * (a + j / b)| + |b * a| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_pos hb]
  linarith

theorem sample_error {f : ℝ → ℂ} (hc : HasCompactSupport f) (hs : ContDiff ℝ ∞ f)
    {A : ℝ} (hdec : ∀ u : ℝ, |u| ^ 6 * ‖𝓕 f u‖ ≤ A)
    {b a : ℝ} (hb : 0 < b) (ha : b * |a| ≤ 1 / 2) :
    ‖sample f b a - 𝓕 f a‖ ≤ b ^ 6 * (64 * A * ∑' j, invSix j) := by
  let z (j : ℤ) := 𝓕 f (a + j / b)
  let tail (j : ℤ) := if j = 0 then (0 : ℂ) else z j
  let B := b ^ 6 * (64 * A)
  have ht (j : ℤ) : ‖tail j‖ ≤ B * invSix j := by
    by_cases hj : j = 0
    · subst j
      simp [tail, invSix]
    simp only [tail, ite_eq_right hj, z, invSix, ← mul_div_assoc, mul_one]
    have hn : 0 < |(j : ℝ)| ^ 6 :=
      pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hj)) _
    rw [le_div_iff₀ hn, mul_comm]
    calc
      _ ≤ (2 * b * |a + j / b|) ^ 6 * ‖𝓕 f (a + j / b)‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (alias_lower hb ha hj) 6)
          (norm_nonneg _)
      _ = (2 * b) ^ 6 * (|a + j / b| ^ 6 * ‖𝓕 f (a + j / b)‖) := by ring
      _ ≤ (2 * b) ^ 6 * A := mul_le_mul_of_nonneg_left (hdec _) (by positivity)
      _ = B := by dsimp [B]; ring
  have hB := invSix_summable.mul_left B
  have htail := Summable.of_nonneg_of_le (fun i => norm_nonneg (tail i)) ht hB
  have hs' : Summable (Function.update z 0 0) := by
    have heq : Function.update z 0 0 = tail := by
      funext j
      by_cases h : j = 0 <;> simp [tail, h]
    rw [heq]
    exact htail.of_norm
  have h := Summable.tsum_eq_add_tsum_ite' (f := z) 0 hs'
  rw [sample_poisson hc hs hb]
  change ‖(∑' j, z j) - 𝓕 f a‖ ≤ _
  rw [h, show z 0 = 𝓕 f a by simp [z], add_sub_cancel_left, ← mul_assoc]
  exact (norm_tsum_le_tsum_norm htail).trans
    ((htail.tsum_le_tsum ht hB).trans_eq (tsum_mul_left ..))

/-- Error and high-frequency estimates have a common constant for all meshes. -/
structure SampleBounds (f : ℝ → ℂ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  error : ∀ {b a : ℝ}, 0 < b → b * |a| ≤ 1 / 2 → ‖sample f b a - 𝓕 f a‖ ≤ C * b ^ 6
  decay : ∀ {b a : ℝ}, 0 < b → b * |a| ≤ 1 / 2 → |a| ^ 6 * ‖sample f b a‖ ≤ C

theorem SampleBounds.mono {f : ℝ → ℂ} {C D : ℝ} (h : SampleBounds f C) (hle : C ≤ D) :
    SampleBounds f D where
  nonneg := h.nonneg.trans hle
  error hb ha := (h.error hb ha).trans (mul_le_mul_of_nonneg_right hle (by positivity))
  decay hb ha := (h.decay hb ha).trans hle

theorem sample_bounds {f : ℝ → ℂ} (hc : HasCompactSupport f) (hs : ContDiff ℝ ∞ f) :
    ∃ C, SampleBounds f C := by
  obtain ⟨A, hA, hd⟩ := exists_decay hc hs
  let B := 64 * A * ∑' j, invSix j
  have hB : 0 ≤ B := mul_nonneg (by positivity) (tsum_nonneg invSix_nonneg)
  refine ⟨B + A, add_nonneg hB hA.le, ?_, ?_⟩
  · intro b a hb ha
    rw [mul_comm]
    exact (sample_error hc hs hd hb ha).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hA.le) (by positivity))
  · intro b a hb ha
    have hpow := pow_le_pow_left₀ (mul_nonneg hb.le (abs_nonneg a))
      (ha.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)) 6
    rw [one_pow] at hpow
    calc
      _ ≤ |a| ^ 6 * (‖sample f b a - 𝓕 f a‖ + ‖𝓕 f a‖) :=
        mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) (by positivity)
      _ ≤ |a| ^ 6 * (b ^ 6 * B + ‖𝓕 f a‖) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (sample_error hc hs hd hb ha) _)
          (by positivity)
      _ = (b * |a|) ^ 6 * B + |a| ^ 6 * ‖𝓕 f a‖ := by ring
      _ ≤ B + A := add_le_add (mul_le_of_le_one_left hB hpow) (hd a)

end Odd4.Delta
