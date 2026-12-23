module

public import Odd4.Low.Chirp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Frequency decay from finite differences

We use the estimate twice. For the quadratic phase the effective length is
`R / time t`. After squaring and translating, only a linear phase remains,
and the product of the two cutoffs has effective length `R`.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset

def intBox (r : ℕ) : Finset ℤ := Icc (-(r : ℤ)) (r : ℤ)

@[simp] theorem mem_intBox {r : ℕ} {x : ℤ} : x ∈ intBox r ↔ |x| ≤ r :=
  mem_Icc.trans abs_le.symm

theorem intBox_card (r : ℕ) : (intBox r).card = 2 * r + 1 := by
  rw [intBox, Int.card_Icc]
  omega

def avgOsc (R : ℕ) (f : ℤ → ℂ) (ξ : ℝ) : ℂ := fourierSum f ξ / R

theorem avgOsc_eq {R : ℕ} {f : ℤ → ℂ}
    (hf : ∀ n : ℤ, 4 * (R : ℤ) < |n| → f n = 0) (ξ : ℝ) :
    avgOsc R f ξ = (∑ n ∈ intBox (4 * R), f n * osc (ξ * n)) / (R : ℂ) := by
  have hs : ∀ n ∉ intBox (4 * R), f n = 0 := by
    intro n hn
    rw [mem_intBox, Nat.cast_mul, Nat.cast_ofNat, not_le] at hn
    exact hf n hn
  rw [avgOsc, fourierSum_eq hs]

theorem avgOsc_le {R : ℕ} (hR : 0 < R) {f : ℤ → ℂ}
    (hf : ∀ n : ℤ, 4 * (R : ℤ) < |n| → f n = 0)
    (hb : ∀ n, ‖f n‖ ≤ 1) (ξ : ℝ) :
    ‖avgOsc R f ξ‖ ≤ 9 := by
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : ∀ n ∉ intBox (4 * R), f n = 0 := by
    intro n hn
    rw [mem_intBox, Nat.cast_mul, Nat.cast_ofNat, not_le] at hn
    exact hf n hn
  rw [avgOsc, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (fourierSum_norm_le hs (fun n _ => hb n) ξ).trans ?_
  rw [intBox_card]
  push_cast
  linarith

theorem avgOsc_decay {R k : ℕ} (hR : 64 ≤ R) (hk : k ≤ 64)
    {T M : ℝ} (hT : 0 < T) (hM : 1 ≤ M) {f : ℤ → ℂ}
    (hf : ∀ n : ℤ, 4 * (R : ℤ) < |n| → f n = 0)
    (hb : ∀ n, ‖f n‖ ≤ 1)
    (hd : ∀ n, ‖diff k f n‖ ≤ M * (T / R) ^ k) (ξ : ℝ) :
    ‖avgOsc R f ξ‖ ≤ 11 * 2 ^ k * M / (1 + R / T * torusDist ξ) ^ k := by
  have hr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hk' : (k : ℝ) ≤ R := by exact_mod_cast hk.trans hR
  have hr' : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hs : ∀ n : ℤ, ((4 * R : ℕ) : ℤ) < |n| → f n = 0 := by
    intro n hn
    exact hf n (by exact_mod_cast hn)
  have hpower : (R / T * torusDist ξ) ^ k * ‖avgOsc R f ξ‖ ≤ 11 * M := by
    have h := fourierSum_decay hs hd ξ
    push_cast at h
    rw [avgOsc, norm_div, Complex.norm_natCast, mul_pow]
    calc
      _ = (R / T) ^ k / R * (torusDist ξ ^ k * ‖fourierSum f ξ‖) := by ring
      _ ≤ (R / T) ^ k / R * (11 * R * (M * (T / R) ^ k)) :=
        mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
          (by linarith) (by positivity))) (by positivity)
      _ = _ := by
        field_simp
        rw [← mul_pow, show (R / T : ℝ) * (T / R) = 1 by field_simp, one_pow]
  have hdist := torusDist_nonneg ξ
  rw [le_div_iff₀ (by positivity), mul_comm]
  rcases le_total (R / T * torusDist ξ) 1 with h | h
  · calc
      _ ≤ 2 ^ k * 9 := mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) k)
        (avgOsc_le (by omega) hf hb ξ) (norm_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [show 0 ≤ (2 : ℝ) ^ k by positivity]
  · calc
      _ ≤ (2 * (R / T * torusDist ξ)) ^ k * ‖avgOsc R f ξ‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) k)
          (norm_nonneg _)
      _ = 2 ^ k * ((R / T * torusDist ξ) ^ k * ‖avgOsc R f ξ‖) := by ring
      _ ≤ 2 ^ k * (11 * M) := mul_le_mul_of_nonneg_left hpower (by positivity)
      _ = _ := by ring

def W1 (R : ℕ) (t : ℤ) (ξ : ℝ) : ℂ := avgOsc R (spatial1 R t) ξ

theorem W1_le {R : ℕ} (hR : 0 < R) (t : ℤ) (ξ : ℝ) : ‖W1 R t ξ‖ ≤ 9 :=
  avgOsc_le hR (fun _ => spatial1_zero t) (spatial1_norm_le R t) ξ

def decayCost : ℝ := 11 * 2 ^ 64 * (diffCost ^ 64 * 512 ^ 64)

theorem decayCost_pos : 0 < decayCost := by
  have := diffCost_pos
  unfold decayCost
  positivity

theorem W1_decay {R : ℕ} (hR : 64 ≤ R) (t : ℤ) (ξ : ℝ) :
    ‖W1 R t ξ‖ ≤ decayCost / (1 + R / time t * torusDist ξ) ^ 64 := by
  refine avgOsc_decay hR le_rfl (time_pos t)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ diffCost_one)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 512))) (fun _ => spatial1_zero t)
    (spatial1_norm_le R t) (fun n => ?_) ξ
  rw [mul_assoc, ← mul_pow]
  exact diff_spatial1_bound hR t n

def corrCut (R : ℕ) (h n : ℤ) : ℂ := (B R (n + h) : ℂ) * (B R n : ℂ)

theorem corrCut_zero {R : ℕ} (h : ℤ) {n : ℤ} (hn : 4 * (R : ℤ) < |n|) :
    corrCut R h n = 0 := by rw [corrCut, B_zero hn, Complex.ofReal_zero, mul_zero]

theorem corrCut_norm_le (R : ℕ) (h n : ℤ) : ‖corrCut R h n‖ ≤ 1 := by
  simp only [corrCut, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (B_bounds _ _).1]
  exact (mul_le_of_le_one_left (B_bounds _ _).1 (B_bounds _ _).2).trans (B_bounds _ _).2

theorem corrCut_diff {R : ℕ} (hR : 0 < R) (h n : ℤ) :
    ‖diff 6 (corrCut R h) n‖ ≤ 512 ^ 6 * (1 / (R : ℝ)) ^ 6 := by
  have hf (l : ℤ) : DiffBound (fun m => (B R m : ℂ)) l 6 1 (256 / (R : ℝ)) := by
    intro i j hij
    rw [one_mul]
    exact diff_B_bound hR (by omega) _
  have hg : DiffBound (fun m => (B R (m + h) : ℂ)) n 6 1 (256 / (R : ℝ)) := by
    intro i j hij
    have ht := hf (n + h) i j hij
    rw [diff_shift j (fun m => (B R m : ℂ)) h, add_right_comm]
    exact ht
  refine (diff_mul_bound zero_le_one zero_le_one (by positivity) hg (hf n)).trans_eq ?_
  rw [one_mul, one_mul, ← mul_pow]
  congr 1
  ring

def corrCost : ℝ := 11 * 2 ^ 6 * 512 ^ 6

theorem corrCost_pos : 0 < corrCost := by unfold corrCost; positivity

theorem corrCut_decay {R : ℕ} (hR : 64 ≤ R) (h : ℤ) (ξ : ℝ) :
    ‖avgOsc R (corrCut R h) ξ‖ ≤ corrCost / (1 + R * torusDist ξ) ^ 6 := by
  simpa only [corrCost, div_one] using
    avgOsc_decay hR (by decide : 6 ≤ 64) zero_lt_one
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 512) (n := 6))
      (fun _ => corrCut_zero h) (corrCut_norm_le R h) (corrCut_diff (by omega : 0 < R) h) ξ

end Odd4.Low
