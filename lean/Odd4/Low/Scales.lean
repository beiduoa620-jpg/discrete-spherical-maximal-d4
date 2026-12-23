module

public import Odd4.Low.Block
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Dyadic scales and the short range

The small exponent is chosen so that both the count of short frequencies
and the loss from localising them are dominated by a power of the scale.
The estimates use real cutoffs and do not require rounding powers of `R`.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset

def shortLimit (R : ℕ) : ℝ := (R : ℝ) ^ (1 / 40 : ℝ)
def root8 (x : ℝ) : ℝ := Real.sqrt (root4 x)

theorem root8_nonneg (x : ℝ) : 0 ≤ root8 x := Real.sqrt_nonneg _
theorem root8_pos {x : ℝ} (hx : 0 < x) : 0 < root8 x :=
  Real.sqrt_pos_of_pos (root4_pos hx)
theorem one_le_root8 {x : ℝ} (hx : 1 ≤ x) : 1 ≤ root8 x :=
  Real.one_le_sqrt.mpr (one_le_root4 hx)
theorem root8_mono {x y : ℝ} (h : x ≤ y) : root8 x ≤ root8 y :=
  Real.sqrt_le_sqrt (root4_mono h)
theorem root8_sq (x : ℝ) : root8 x ^ 2 = root4 x := Real.sq_sqrt (root4_nonneg x)
theorem root8_mul {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : root8 (x * y) = root8 x * root8 y := by
  unfold root8
  rw [root4_mul hx, Real.sqrt_mul (root4_nonneg _)]
theorem root8_rpow {x : ℝ} (hx : 0 ≤ x) : root8 x = x ^ (1 / 8 : ℝ) := by
  rw [root8, root4_rpow hx, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  norm_num

theorem shortLimit_one {R : ℕ} (hR : 0 < R) : 1 ≤ shortLimit R :=
  Real.one_le_rpow (by exact_mod_cast hR : (1 : ℝ) ≤ R) (by norm_num)
theorem shortLimit_pos {R : ℕ} (hR : 0 < R) : 0 < shortLimit R :=
  zero_lt_one.trans_le (shortLimit_one hR)
theorem shortLimit_pow (R : ℕ) (k : ℕ) :
    shortLimit R ^ k = (R : ℝ) ^ ((k : ℝ) / 40) := by
  rw [shortLimit, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  congr 1
  ring

theorem shortLimit_pow_le {R k : ℕ} (hR : 0 < R) (hk : k ≤ 40) :
    shortLimit R ^ k ≤ (R : ℝ) := by
  rw [shortLimit_pow]
  refine (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR : (1 : ℝ) ≤ R)
    (show (k : ℝ) / 40 ≤ 1 by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 40), one_mul]
      exact_mod_cast hk)).trans_eq (Real.rpow_one _)

theorem root8_short (R : ℕ) : root8 (shortLimit R) = (R : ℝ) ^ (1 / 320 : ℝ) := by
  rw [shortLimit, root8_rpow (Real.rpow_nonneg (Nat.cast_nonneg R) _),
    ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  norm_num

def logCost : ℝ := 1 + 320 / Real.log 2

theorem logCost_pos : 0 < logCost := by
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold logCost
  positivity

theorem J_short {R : ℕ} (hR : 0 < R) :
    (J R : ℝ) ≤ logCost * root8 (shortLimit R) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ R.log2 ≤ R := by exact_mod_cast Nat.log2_self_le hR.ne'
  have h₁ := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h₁
  have h₂ := Real.log_le_rpow_div (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
    (by norm_num : (0 : ℝ) < 1 / 320)
  have h₃ : (1 : ℝ) ≤ (R : ℝ) ^ (1 / 320 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hR : (1 : ℝ) ≤ R) (by norm_num)
  rw [J, Nat.cast_add, Nat.cast_one, logCost, root8_short, add_mul, one_mul,
    div_mul_eq_mul_div, add_comm (R.log2 : ℝ)]
  refine add_le_add h₃ ((le_div_iff₀ hlog).mpr ?_)
  linarith

theorem root4_two_gt : 1 < root4 2 := by
  rw [root4_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

theorem root8_two_gt : 1 < root8 2 := by
  rw [root8_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

theorem root4_two_pow (k : ℕ) : root4 (2 ^ k) = root4 2 ^ k := by
  rw [root4_rpow (by positivity : (0 : ℝ) ≤ 2 ^ k), root4_rpow (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
theorem root8_two_pow (k : ℕ) : root8 (2 ^ k) = root8 2 ^ k := by
  rw [root8_rpow (by positivity : (0 : ℝ) ≤ 2 ^ k), root8_rpow (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm]

def forwardCost : ℝ := 1 / (1 - 1 / root8 2)
def reverseCost : ℝ := root4 2 / (root4 2 - 1)

theorem forwardCost_pos : 0 < forwardCost :=
  div_pos zero_lt_one (sub_pos.mpr ((div_lt_one (zero_lt_one.trans root8_two_gt)).mpr root8_two_gt))
theorem reverseCost_pos : 0 < reverseCost :=
  div_pos (zero_lt_one.trans root4_two_gt) (sub_pos.mpr root4_two_gt)

theorem sum_inv_root8_pow_le (M : ℕ) :
    ∑ k ∈ range M, 1 / root8 (2 ^ k) ≤ forwardCost := by
  have h := (div_lt_one (zero_lt_one.trans root8_two_gt)).mpr root8_two_gt
  have he (k : ℕ) : 1 / root8 (2 ^ k) = (1 / root8 2) ^ k := by
    rw [root8_two_pow, div_pow, one_pow]
  simp only [he]
  rw [geom_sum_eq h.ne, forwardCost, ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg
    (div_nonneg zero_le_one (root8_nonneg _)) _)) (sub_nonneg.mpr h.le)

theorem sum_root4_ratio_le {D : ℕ} (hD : 0 < D) :
    ∑ k ∈ range (J D), root4 (2 ^ k) / root4 D ≤ reverseCost := by
  have h := root4_two_gt
  have h₁ := root4_pos (by exact_mod_cast hD : (0 : ℝ) < D)
  have h₂ : root4 2 ^ D.log2 ≤ root4 D := by
    rw [← root4_two_pow]
    exact root4_mono (by exact_mod_cast Nat.log2_self_le hD.ne')
  simp only [root4_two_pow, ← sum_div]
  rw [geom_sum_eq h.ne', J, pow_succ, reverseCost]
  have ha : 0 < root4 2 - 1 := sub_pos.mpr h
  rw [div_le_iff₀ h₁, div_mul_eq_mul_div, div_le_div_iff_of_pos_right ha]
  nlinarith

theorem log_in_J {s M : ℕ} (hs : s ≤ M) : s.log2 ∈ range (J M) := by
  rw [mem_range, J, Nat.lt_succ_iff, Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right hs

theorem dyadic_le {k M : ℕ} (hM : 0 < M) (hk : k ∈ range (J M)) : 2 ^ k ≤ M :=
  (Nat.le_log2 hM.ne').mp (Nat.le_of_lt_succ (mem_range.mp hk))

theorem log_band {s k : ℕ} (hs : 0 < s) (hk : s.log2 = k) :
    2 ^ k ≤ s ∧ s < 2 * 2 ^ k := by
  rw [← hk, ← pow_succ']
  exact ⟨Nat.log2_self_le hs.ne', Nat.lt_log2_self⟩

end Odd4.Low
