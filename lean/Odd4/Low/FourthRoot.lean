module

public import Odd4.Low.Band
public import Odd4.DivisorBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Arithmetic costs on a dyadic interval

For `S ≤ s < 2*S` the square root of the number of divisors is bounded
by a constant times `S^(1/4)`. The alternative bound for the harmonic
sum is a constant times `(D/S)^(1/4)`. Keeping the minimum permits
summation from both ends of the range.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset

def root4 (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

theorem root4_nonneg (x : ℝ) : 0 ≤ root4 x := Real.sqrt_nonneg _
theorem root4_pos {x : ℝ} (hx : 0 < x) : 0 < root4 x :=
  Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hx)
theorem root4_mono {x y : ℝ} (h : x ≤ y) : root4 x ≤ root4 y :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)
theorem root4_sq (x : ℝ) : root4 x ^ 2 = Real.sqrt x :=
  Real.sq_sqrt (Real.sqrt_nonneg _)
theorem root4_four {x : ℝ} (hx : 0 ≤ x) : root4 x ^ 4 = x := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, root4_sq, Real.sq_sqrt hx]
theorem root4_mul {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : root4 (x * y) = root4 x * root4 y := by
  unfold root4
  rw [Real.sqrt_mul hx, Real.sqrt_mul (Real.sqrt_nonneg _)]
theorem root4_div {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : root4 (x / y) = root4 x / root4 y := by
  unfold root4
  rw [Real.sqrt_div hx, Real.sqrt_div (Real.sqrt_nonneg _)]
theorem root4_rpow {x : ℝ} (hx : 0 ≤ x) : root4 x = x ^ (1 / 4 : ℝ) := by
  rw [root4, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  norm_num

theorem one_le_root4 {x : ℝ} (hx : 1 ≤ x) : 1 ≤ root4 x :=
  Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hx)

private theorem root4_succ (n : ℕ) :
    1 / ((n : ℝ) + 1) ≤ 4 * (root4 (n + 1 : ℝ) - root4 n) := by
  let a := root4 (n + 1 : ℝ)
  let b := root4 n
  have ha : 1 ≤ a := one_le_root4 (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hb : 0 ≤ b := root4_nonneg _
  have hba : b ≤ a := root4_mono (le_add_of_nonneg_right zero_le_one)
  have ha4 : a ^ 4 = (n : ℝ) + 1 := root4_four (by positivity)
  have hb4 : b ^ 4 = (n : ℝ) := root4_four (Nat.cast_nonneg _)
  have hsub : a ^ 4 - b ^ 4 = 1 := by rw [ha4, hb4]; ring
  have h₁ : a + b ≤ 2 * a := by linarith
  have h₂ : a ^ 2 + b ^ 2 ≤ 2 * a ^ 2 := by nlinarith
  have h₃ : a ^ 3 ≤ a ^ 4 := pow_le_pow_right₀ ha (by decide)
  rw [div_le_iff₀ (by positivity)]
  change 1 ≤ 4 * (a - b) * ((n : ℝ) + 1)
  calc
    _ = (a - b) * (a + b) * (a ^ 2 + b ^ 2) := by linear_combination -hsub
    _ ≤ (a - b) * (2 * a) * (2 * a ^ 2) := by gcongr
    _ = 4 * (a - b) * a ^ 3 := by ring
    _ ≤ 4 * (a - b) * a ^ 4 := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by rw [ha4]

theorem harmonicMass_le_root4 (n : ℕ) : harmonicMass n ≤ 4 * root4 n := by
  unfold harmonicMass
  induction n with
  | zero => simp [root4]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.cast_add, Nat.cast_one]
    linarith [root4_succ n]

def divisorCost : ℝ := 4 + root4 (2 * ((divisor_bound 2).choose : ℝ))

theorem divisorCost_four : 4 ≤ divisorCost :=
  le_add_of_nonneg_right (root4_nonneg _)
theorem divisorCost_pos : 0 < divisorCost := (by norm_num : (0 : ℝ) < 4).trans_le divisorCost_four

theorem sqrt_divisors_bound {v S : ℕ} (hv : 0 < v) (h : v ≤ 2 * S) :
    Real.sqrt v.divisors.card ≤ divisorCost * root4 S := by
  let C := (divisor_bound 2).choose
  have hC : v.divisors.card ^ 2 ≤ C * v := (divisor_bound 2).choose_spec v hv
  have hC' : (v.divisors.card : ℝ) ^ 2 ≤ 2 * (C : ℝ) * S := by
    have hc := hC.trans (Nat.mul_le_mul_left C h)
    rw [← Nat.mul_assoc, Nat.mul_comm C 2] at hc
    exact_mod_cast hc
  calc
    _ = root4 ((v.divisors.card : ℝ) ^ 2) := by
      rw [root4, Real.sqrt_sq (Nat.cast_nonneg _)]
    _ ≤ root4 (2 * (C : ℝ) * S) := root4_mono hC'
    _ = _ * root4 S := root4_mul (by positivity) _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)) (root4_nonneg _)

def bandWeight (S D : ℕ) : ℝ :=
  4 * divisorCost * min (root4 S) (root4 D / root4 S) / S

theorem bandWeight_nonneg (S D : ℕ) : 0 ≤ bandWeight S D :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) divisorCost_pos.le)
    (le_min (root4_nonneg _) (div_nonneg (root4_nonneg _) (root4_nonneg _)))) (Nat.cast_nonneg _)

theorem order_weight_le {v s S D : ℕ} (hv : 0 < v) (hvs : v ≤ s) (hS : 0 < S)
    (hs : S ≤ s) (hs' : s < 2 * S) :
    4 * min (Real.sqrt v.divisors.card) (harmonicMass (D / s)) / s ≤ bandWeight S D := by
  have hs₀ : (0 : ℝ) < S := by exact_mod_cast hS
  have hs₁ : (S : ℝ) ≤ s := by exact_mod_cast hs
  have hs₂ : (0 : ℝ) < s := hs₀.trans_le hs₁
  have hD : ((D / s : ℕ) : ℝ) ≤ (D : ℝ) / S := by
    refine le_trans ?_ (div_le_div_of_nonneg_left (Nat.cast_nonneg D) hs₀ hs₁)
    rw [le_div_iff₀ hs₂]
    exact_mod_cast Nat.div_mul_le_self D s
  have hH : harmonicMass (D / s) ≤ divisorCost * (root4 D / root4 S) := by
    rw [← root4_div (Nat.cast_nonneg _)]
    exact (harmonicMass_le_root4 _).trans
      (mul_le_mul divisorCost_four (root4_mono hD) (root4_nonneg _) divisorCost_pos.le)
  have hm := min_le_min (sqrt_divisors_bound hv (hvs.trans hs'.le)) hH
  rw [← mul_min_of_nonneg _ _ divisorCost_pos.le] at hm
  unfold bandWeight
  rw [mul_assoc]
  exact div_le_div₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg divisorCost_pos.le
      (le_min (root4_nonneg _) (div_nonneg (root4_nonneg _) (root4_nonneg _)))))
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 4)) hs₀ hs₁

end Odd4.Low
