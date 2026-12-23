module

public import Odd4.Low.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Replacing the small-denominator weights by a common scalar

The error at denominator `q` is bounded by the square root of
`q * time t / R` times the original summable frequency majorant. The
additional time factor is absorbed by the decay `time t ^ (-7/4)`.
Summing `1 / sqrt q` then gives the required `1 / J R`.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

def active (R : ℕ) (t : ℤ) : ℕ :=
  min (smallCut R) (R / (1 + t.natAbs))

theorem active_le {R : ℕ} {t : ℤ} : active R t ≤ smallCut R := min_le_left _ _

theorem smallCut_le (R : ℕ) : smallCut R ≤ R := Nat.div_le_self _ _

theorem J_pos (R : ℕ) : 0 < J R := Nat.succ_pos _

theorem J_dyadic (k : ℕ) : J (2 ^ k) = k + 1 := by rw [J, Nat.log2_two_pow]

theorem time_natAbs (t : ℤ) : time t = ((1 + t.natAbs : ℕ) : ℝ) := by
  rw [time, Nat.cast_add, Nat.cast_one, ← Int.cast_natCast (R := ℝ) t.natAbs,
    Int.natCast_natAbs, Int.cast_abs]

theorem le_active {R q : ℕ} {t : ℤ} :
    q ≤ active R t ↔ q ≤ smallCut R ∧ (q : ℝ) * time t ≤ R := by
  rw [active, le_min_iff, Nat.le_div_iff_mul_le (by omega), time_natAbs]
  exact_mod_cast Iff.rfl

theorem active_time_le (R : ℕ) (t : ℤ) : (active R t : ℝ) * time t ≤ R :=
  (le_active.mp le_rfl).2

theorem sqrt_smallCut_le {R : ℕ} (hR : 0 < R) :
    Real.sqrt (smallCut R) / Real.sqrt R ≤ 1 / (J R : ℝ) := by
  have hJ : 0 < (J R : ℝ) := by exact_mod_cast J_pos R
  have hk : (smallCut R : ℝ) * (J R : ℝ) ^ 2 ≤ R := by
    exact_mod_cast Nat.div_mul_le_self R ((J R) ^ 2)
  rw [div_le_div_iff₀ (by positivity) hJ, one_mul]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hk

theorem sum_inv_sqrt_le (D : ℕ) :
    ∑ q ∈ Icc 1 D, 1 / Real.sqrt (q : ℝ) ≤ 2 * Real.sqrt D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ D + 1)]
    push_cast
    refine (add_le_add_left ih _).trans ?_
    have hp : 0 < Real.sqrt ((D : ℝ) + 1) := by positivity
    have hs₀ := Real.sq_sqrt (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
    have hs₁ := Real.sq_sqrt (by positivity : 0 ≤ (D : ℝ) + 1)
    have hdiff := sq_nonneg (Real.sqrt ((D : ℝ) + 1) - Real.sqrt (D : ℝ))
    rw [← le_sub_iff_add_le', div_le_iff₀ hp]
    nlinarith

def halfGain (t : ℤ) : ℝ := Real.sqrt (time t) * gain t

theorem halfGain_pos (t : ℤ) : 0 < halfGain t :=
  mul_pos (Real.sqrt_pos_of_pos (time_pos t)) (gain_pos _)

theorem halfGain_summable : Summable halfGain := by
  have he (t : ℤ) : halfGain t = time t ^ (-5 / 4 : ℝ) := by
    rw [halfGain, Real.sqrt_eq_rpow, gain, ← Real.rpow_add (time_pos t)]
    congr 1
    norm_num
  simp_rw [show halfGain = fun t => time t ^ (-5 / 4 : ℝ) from funext he]
  exact time_power_summable (by norm_num)

def halfMass : ℝ := ∑' t, halfGain t
theorem halfMass_nonneg : 0 ≤ halfMass := tsum_nonneg fun t => (halfGain_pos t).le
theorem sum_halfGain_le (I : Finset ℤ) : ∑ t ∈ I, halfGain t ≤ halfMass :=
  halfGain_summable.sum_le_tsum I fun t _ => (halfGain_pos t).le

def weightError (W : Weights) (R q : ℕ) (t : ℤ) : ℂ :=
  W.H R q t - if q ≤ active R t then W.c R else 0

theorem weightError_bound {R q : ℕ} {W : Weights} {A : ℝ} (hW : WeightLaws W A)
    (hR : 64 ≤ R) (hq : 1 ≤ q) (hq' : q ≤ smallCut R) {t : ℤ} (ht : t ∈ freq R) :
    ‖weightError W R q t‖ * (1 + q * time t / R) ^ 4 ≤
      81 * A * Real.sqrt ((q : ℝ) * time t / R) := by
  have hr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₂ : q ≤ 2 * R := by have := smallCut_le R; omega
  have hA := zero_lt_one.trans_le hW.one_le
  have ht₀ := time_pos t
  have hs : (0 : ℝ) ≤ q * time t / R := by positivity
  unfold weightError
  by_cases ha : q ≤ active R t
  · rw [ite_eq_left ha]
    have h := (le_active.mp ha).2
    have hσ : q * time t / R ≤ 1 := (div_le_one hr).mpr h
    have hσ' : q * time t / R ≤ Real.sqrt (q * time t / R) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    have htime : time t ≤ R := (le_mul_of_one_le_left ht₀.le hq₁).trans h
    have ht' : |t| ≤ (R : ℤ) := by
      have h' : |(t : ℝ)| ≤ R := (le_add_of_nonneg_left zero_le_one).trans htime
      exact_mod_cast h'
    have hp : (1 + q * time t / R) ^ 4 ≤ 16 :=
      (pow_le_pow_left₀ (by positivity) (by linarith : 1 + q * time t / R ≤ 2) 4).trans_eq
        (by norm_num)
    calc
      _ ≤ A * q * time t / R * 16 :=
        mul_le_mul (hW.near R q hR hq hq₂ t ht') hp (by positivity) (by positivity)
      _ = 16 * A * (q * time t / R) := by ring
      _ ≤ _ := mul_le_mul (by linarith) hσ' hs (by positivity)
  · rw [ite_eq_right ha, sub_zero]
    have hσ : 1 ≤ q * time t / R := (le_div_iff₀ hr).mpr (by
      have : ¬ (q : ℝ) * time t ≤ R := fun h => ha (le_active.mpr ⟨hq', h⟩)
      linarith)
    exact (weight_amplitude hW hR hq hq₂ ht).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hσ))

end Odd4.Low
