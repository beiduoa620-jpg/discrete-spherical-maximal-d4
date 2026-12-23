module

public import Odd4.Low.Progression
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A one-dimensional quadratic exponential sum

Expanding the square of a sum over a finite interval and using `n+h,n`
as variables leaves the Fourier transform of the product of two cutoffs.
Its linear frequency is `2*slope R t*h`.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset
open scoped ComplexConjugate

theorem shifted_square {r u : ℕ} (hur : 2 * r ≤ u) {f : ℤ → ℂ}
    (hf : ∀ n : ℤ, (r : ℤ) < |n| → f n = 0) :
    (∑ n ∈ intBox r, f n) * conj (∑ n ∈ intBox r, f n) =
      ∑ h ∈ intBox u, ∑ n ∈ intBox r, f (n + h) * conj (f n) := by
  have hshift (n : ℤ) (hn : n ∈ intBox r) :
      (∑ h ∈ intBox u, f (n + h)) = ∑ m ∈ intBox r, f m := by
    rw [mem_intBox] at hn
    have hs : ∀ h ∉ intBox u, f (n + h) = 0 := by
      intro h hh
      rw [mem_intBox, not_le] at hh
      have htri : |h| ≤ |n + h| + |n| := by simpa using abs_sub (n + h) n
      exact hf _ (by omega)
    have h₁ : (∑' h : ℤ, f (n + h)) = ∑ h ∈ intBox u, f (n + h) := tsum_eq_sum hs
    have h₂ : (∑' m, f m) = ∑ m ∈ intBox r, f m :=
      tsum_eq_sum fun m hm => hf m (by rwa [mem_intBox, not_le] at hm)
    rw [← h₁, ← h₂]
    exact Equiv.tsum_eq (Equiv.addLeft n) f
  rw [map_sum, mul_sum, sum_comm]
  exact sum_congr rfl fun n hn => by rw [← sum_mul, hshift n hn]

theorem spatial_correlation (R : ℕ) (t : ℤ) (ξ : ℝ) (h n : ℤ) :
    spatial1 R t (n + h) * osc (ξ * ((n + h : ℤ) : ℝ)) *
      conj (spatial1 R t n * osc (ξ * n)) =
    osc (slope R t * (h : ℝ) ^ 2 + ξ * h) *
      (corrCut R h n * osc ((2 * slope R t * h) * n)) := by
  have he :
      slope R t * ((n + h : ℤ) : ℝ) ^ 2 + ξ * ((n + h : ℤ) : ℝ) +
        (-(slope R t * (n : ℝ) ^ 2) + -(ξ * n)) =
      slope R t * (h : ℝ) ^ 2 + ξ * h + (2 * slope R t * h) * n := by
    push_cast
    ring
  have he' := congrArg osc he
  simp only [osc_add, osc_neg] at he'
  simp only [spatial1, quadOsc, corrCut, map_mul, Complex.conj_ofReal]
  calc
    _ = ((B R (n + h) : ℂ) * (B R n : ℂ)) *
        ((osc (slope R t * ((n + h : ℤ) : ℝ) ^ 2) * osc (ξ * ((n + h : ℤ) : ℝ))) *
        (conj (osc (slope R t * (n : ℝ) ^ 2)) * conj (osc (ξ * n)))) := by ring
    _ = _ := by rw [he', osc_add]; ring

theorem W1_norm_sq_corr {R : ℕ} (hR : 0 < R) (t : ℤ) (ξ : ℝ) :
    ‖W1 R t ξ‖ ^ 2 ≤
      (∑ h ∈ intBox (8 * R), ‖avgOsc R (corrCut R h) (2 * slope R t * h)‖) / R := by
  let f (n : ℤ) := spatial1 R t n * osc (ξ * n)
  have hf : ∀ n : ℤ, ((4 * R : ℕ) : ℤ) < |n| → f n = 0 := by
    intro n hn
    dsimp [f]
    rw [spatial1_zero t (by exact_mod_cast hn : 4 * (R : ℤ) < |n|), zero_mul]
  have hs := shifted_square (by omega : 2 * (4 * R) ≤ 8 * R) hf
  have hcorr (h : ℤ) :
      (∑ n ∈ intBox (4 * R), f (n + h) * conj (f n)) =
      osc (slope R t * (h : ℝ) ^ 2 + ξ * h) *
        (fourierSum (corrCut R h) (2 * slope R t * h)) := by
    have hs' : ∀ n ∉ intBox (4 * R), corrCut R h n = 0 := by
      intro n hn
      rw [mem_intBox, Nat.cast_mul, Nat.cast_ofNat, not_le] at hn
      exact corrCut_zero h hn
    rw [fourierSum_eq hs', mul_sum]
    exact sum_congr rfl fun n _ => spatial_correlation R t ξ h n
  simp only [hcorr] at hs
  have hnorm : ‖∑ n ∈ intBox (4 * R), f n‖ ^ 2 ≤
      ∑ h ∈ intBox (8 * R), ‖fourierSum (corrCut R h) (2 * slope R t * h)‖ := by
    have h := congrArg (fun z : ℂ => ‖z‖) hs
    simp only [norm_mul, RCLike.norm_conj, ← sq] at h
    rw [h]
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [norm_mul, norm_osc, one_mul]
  rw [W1, avgOsc_eq (fun _ => spatial1_zero t), norm_div, Complex.norm_natCast, div_pow]
  simp only [avgOsc, norm_div, Complex.norm_natCast, ← sum_div]
  change ‖∑ n ∈ intBox (4 * R), f n‖ ^ 2 / (R : ℝ) ^ 2 ≤ _
  refine (div_le_div_of_nonneg_right hnorm (sq_nonneg (R : ℝ))).trans_eq ?_
  field_simp

def weylCost : ℝ := 6000 * corrCost
theorem weylCost_pos : 0 < weylCost := mul_pos (by norm_num) corrCost_pos

/-- Uniform in the spatial frequency, also when `time t > R`. -/
theorem W1_weyl {R : ℕ} (hR : 64 ≤ R) (t : ℤ) (ξ : ℝ) :
    ‖W1 R t ξ‖ ^ 2 ≤ weylCost * (1 + time t / R) ^ 2 / time t := by
  have hr : 0 < R := by omega
  have ht := time_pos t
  refine (W1_norm_sq_corr hr t ξ).trans ?_
  refine (div_le_div_of_nonneg_right (sum_corrCut_le hR t) (Nat.cast_nonneg _)).trans_eq ?_
  unfold weylCost
  field_simp
  ring

end Odd4.Low
