module

public import Odd4.Low.Differences
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Oscillations and finite Fourier sums on the integers

The norm of a chord is comparable to the distance of the frequency to the
nearest integer. Applying this estimate to a finite Fourier sum of the
`k`th forward difference gives decay in that distance.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset
open scoped ComplexConjugate

def osc (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

@[simp] theorem osc_zero : osc 0 = 1 := by simp [osc]
@[simp] theorem norm_osc (x : ℝ) : ‖osc x‖ = 1 := by
  rw [osc, Complex.norm_exp_I_mul_ofReal]

theorem osc_add (x y : ℝ) : osc (x + y) = osc x * osc y := by
  rw [osc, osc, osc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem osc_neg (x : ℝ) : osc (-x) = conj (osc x) := by
  rw [osc, osc, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg,
    Complex.ofReal_neg, neg_mul]

theorem osc_int (n : ℤ) : osc n = 1 := by
  rw [osc, ← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  push_cast
  ring

theorem osc_add_int (x : ℝ) (n : ℤ) : osc (x + n) = osc x := by
  rw [osc_add, osc_int, mul_one]

theorem osc_sub_int (x : ℝ) (n : ℤ) : osc (x - n) = osc x := by
  rw [sub_eq_add_neg, ← Int.cast_neg, osc_add_int]

theorem osc_std_int {q : ℕ} [NeZero q] (a : ℤ) :
    osc ((a : ℝ) / q) = ZMod.stdAddChar (a : ZMod q) := by
  rw [osc, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem phase_osc (R : ℕ) (t m : ℤ) :
    phase R t m = osc ((t : ℝ) * m / (256 * (R : ℝ) ^ 2)) := by
  rw [phase, osc]
  congr 1
  push_cast
  ring

@[simp] theorem norm_phase (R : ℕ) (t m : ℤ) : ‖phase R t m‖ = 1 := by
  rw [phase_osc, norm_osc]

theorem phase_add (R : ℕ) (t m n : ℤ) :
    phase R t (m + n) = phase R t m * phase R t n := by
  simp only [phase_osc, Int.cast_add, mul_add, add_div, osc_add]

theorem phase_neg (R : ℕ) (t m : ℤ) :
    phase R t (-m) = conj (phase R t m) := by
  simp only [phase_osc, Int.cast_neg, mul_neg, neg_div, osc_neg]

theorem osc_sub_one_le (x : ℝ) : ‖osc x - 1‖ ≤ 8 * |x| := by
  unfold osc
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)

theorem osc_sub_one_ge {x : ℝ} (hx : |x| ≤ 1 / 2) :
    4 * |x| ≤ ‖osc x - 1‖ := by
  rw [osc, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    Nat.abs_ofNat, show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  have hπ := Real.pi_pos
  have ht : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hπ]
    nlinarith
  have hs := Real.mul_abs_le_abs_sin ht
  rw [abs_mul, abs_of_pos hπ, ← mul_assoc, div_mul_cancel₀ _ hπ.ne'] at hs
  linarith

def torusDist (x : ℝ) : ℝ := |x - round x|

theorem torusDist_nonneg (x : ℝ) : 0 ≤ torusDist x := abs_nonneg _
theorem torusDist_le_half (x : ℝ) : torusDist x ≤ 1 / 2 := abs_sub_round x

theorem torusDist_le_chord (x : ℝ) :
    torusDist x ≤ ‖osc (-x) - 1‖ := by
  have h := osc_sub_one_ge (abs_sub_round x)
  rw [osc_sub_int] at h
  rw [osc_neg, ← map_one (starRingEnd ℂ), ← map_sub, RCLike.norm_conj]
  unfold torusDist
  linarith [abs_nonneg (x - round x)]

/-- A Fourier sum on `ℤ`; all applications below have bounded support. -/
def fourierSum (f : ℤ → ℂ) (ξ : ℝ) : ℂ := ∑' n : ℤ, f n * osc (ξ * n)

theorem fourierSum_eq {f : ℤ → ℂ} {s : Finset ℤ} (hf : ∀ n ∉ s, f n = 0) (ξ : ℝ) :
    fourierSum f ξ = ∑ n ∈ s, f n * osc (ξ * n) :=
  tsum_eq_sum fun n hn => by rw [hf n hn, zero_mul]

theorem fourierSum_norm_le {f : ℤ → ℂ} {s : Finset ℤ}
    (hf : ∀ n ∉ s, f n = 0) {A : ℝ} (ha : ∀ n ∈ s, ‖f n‖ ≤ A) (ξ : ℝ) :
    ‖fourierSum f ξ‖ ≤ s.card * A := by
  rw [fourierSum_eq hf]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_osc, mul_one]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul s (fun n => ‖f n‖) A ha

theorem fourierSum_step {f : ℤ → ℂ} {r : ℤ}
    (hf : ∀ n : ℤ, r < |n| → f n = 0) (ξ : ℝ) :
    fourierSum (step f) ξ = (osc (-ξ) - 1) * fourierSum f ξ := by
  have hf₀ : Summable (fun n : ℤ => f n * osc (ξ * n)) :=
    summable_of_ne_finset_zero (s := Icc (-r) r) fun n hn => by
      rw [hf n (by rw [mem_Icc, ← abs_le, not_le] at hn; exact hn), zero_mul]
  have hf₁ : Summable (fun n : ℤ => f (n + 1) * osc (ξ * n)) :=
    summable_of_ne_finset_zero (s := Icc (-r - 1) (r - 1)) fun n hn => by
      rw [hf (n + 1) (by rw [mem_Icc] at hn; rw [← not_le, abs_le]; omega), zero_mul]
  have he (n : ℤ) : f (n + 1) * osc (ξ * n) =
      osc (-ξ) * (f (n + 1) * osc (ξ * (n + 1 : ℤ))) := by
    rw [mul_left_comm, ← osc_add]
    congr 2
    push_cast
    ring
  unfold fourierSum
  simp only [step, sub_mul]
  rw [hf₁.tsum_sub hf₀]
  simp only [he]
  rw [tsum_mul_left]
  have hs := Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun n : ℤ => f n * osc (ξ * n))
  simp only [Equiv.coe_addRight] at hs
  rw [hs, one_mul]

theorem fourierSum_diff {f : ℤ → ℂ} {R : ℕ}
    (hf : ∀ n : ℤ, (R : ℤ) < |n| → f n = 0) (k : ℕ) (ξ : ℝ) :
    fourierSum (diff k f) ξ = (osc (-ξ) - 1) ^ k * fourierSum f ξ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← step_diff, fourierSum_step (diff_vanish (k := k) hf), ih, pow_succ', mul_assoc]

theorem fourierSum_decay {f : ℤ → ℂ} {R k : ℕ} {A : ℝ}
    (hf : ∀ n : ℤ, (R : ℤ) < |n| → f n = 0)
    (ha : ∀ n, ‖diff k f n‖ ≤ A) (ξ : ℝ) :
    torusDist ξ ^ k * ‖fourierSum f ξ‖ ≤ (2 * ((R : ℝ) + k) + 1) * A := by
  have hs : ∀ n ∉ Icc (-((R : ℤ) + k)) ((R : ℤ) + k), diff k f n = 0 := by
    intro n hn
    apply diff_vanish hf
    rwa [mem_Icc, ← abs_le, not_le] at hn
  have h := fourierSum_norm_le hs (fun n _ => ha n) ξ
  have he : (Icc (-((R : ℤ) + k)) ((R : ℤ) + k)).card = 2 * (R + k) + 1 := by
    rw [Int.card_Icc]
    omega
  rw [fourierSum_diff hf, norm_mul, norm_pow, he] at h
  push_cast at h
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (torusDist_nonneg _) (torusDist_le_chord ξ) k) (norm_nonneg _)).trans h

end Odd4.Low
