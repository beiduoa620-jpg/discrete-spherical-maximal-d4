module

public import Odd4.Low.Localization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Summing the frequency localisation error

The pointwise coefficient bound applies to the entire vector of differences.
Controlling its maximum by the square sum over at most `s^4` frequencies
costs `s^2` in the norm. This loss is absorbed by the bound on the orders
and the times in the short operator.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

variable {s R N : ℕ} [NeZero s] [NeZero N] {t : ℤ}
  {W : Weights} {A : ℝ} {E : Finset (Vec N)} {n : Vec N → ℕ}

theorem orderRows_sub (z w : Exact s → ℂ) (n D : ℕ) :
    orderRows (fun γ => z γ - w γ) n D = orderRows z n D - orderRows w n D := by
  rw [orderRows, orderRows, orderRows, ← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  have hq' : q ≠ 0 := (show 0 < q from (mem_Icc.mp (mem_filter.mp hq).1).1).ne'
  simp only [denomRow, dite_eq_right hq', mul_sub, sum_sub_distrib]

theorem localOrder_error (hR : 64 ≤ R) (hs : Short R t s)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x)
    (D : ℕ) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖scaleCoeff R (n x) *
      (orderOn s R D t (n x) f x - localOrder s R D t (n x) f x)‖ ^ 2 ≤
      (16 * (s : ℝ) ^ 5 * localizationCost / R) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  let z (x : Vec N) (γ : Exact s) := values s R t f x γ - localValues s R t f x γ
  let M (x : Vec N) := Real.sqrt (∑ γ, ‖z x γ‖ ^ 2)
  have hM (x : Vec N) (γ : Exact s) : ‖z x γ‖ ≤ M x :=
    Real.le_sqrt_of_sq_le (single_le_sum (f := fun η => ‖z x η‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ γ))
  have hm : ∑ x ∈ E, M x ^ 2 ≤
      (s : ℝ) ^ 4 * ((localizationCost / R) ^ 2 * ∑ x, ‖f x‖ ^ 2) := by
    have hsq (x) : M x ^ 2 = ∑ γ, ‖z x γ‖ ^ 2 :=
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    simp only [hsq]
    rw [sum_comm]
    have hcard : (Fintype.card (Exact s) : ℝ) ≤ (s : ℝ) ^ 4 := by
      exact_mod_cast exact_card_le s
    refine (sum_le_sum (fun γ _ =>
      (sum_le_univ_sum_of_nonneg (s := E) (fun x => sq_nonneg ‖z x γ‖)).trans
        (localValues_error hR hs f γ))).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ]
    exact mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
  calc
    _ ≤ ∑ x ∈ E, (16 * (s : ℝ) ^ 3 * M x) ^ 2 := by
      refine sum_le_sum fun x hx => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [orderOn_eq, localOrder_eq, ← orderRows_sub]
      exact orderRows_pointwise (z x) (Real.sqrt_nonneg _) (hM x) (hn x hx).1.pos.ne'
        (scaleCoeff_le_rho (hn x hx).1 (hn x hx).2) D
    _ ≤ _ := by
      simp only [mul_pow _ (M _), ← mul_sum]
      refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans_eq ?_
      ring

theorem local_power_bound (hR : 0 < R) :
    shortLimit R ^ 7 / R ≤ logCost / J R := by
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hj : 0 < (J R : ℝ) := by exact_mod_cast J_pos R
  have hL := logCost_pos
  have hP := shortLimit_pos hR
  rw [div_le_div_iff₀ (by positivity) hj, mul_comm _ (J R : ℝ)]
  refine (mul_le_mul_of_nonneg_right (J_short hR) (by positivity)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hL.le
  rw [root8_short, shortLimit_pow, ← Real.rpow_add (zero_lt_one.trans_le hr)]
  exact (Real.rpow_le_rpow_of_exponent_le hr (by norm_num :
    (1 / 320 : ℝ) + ↑(7 : ℕ) / 40 ≤ 1)).trans_eq (Real.rpow_one _)

def localErrorCost (A : ℝ) := 48 * A * localizationCost * logCost

theorem localErrorCost_nonneg (hA : 0 ≤ A) : 0 ≤ localErrorCost A :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) localizationCost_pos.le) logCost_pos.le

theorem shortOn_sub_local (W : Weights) (R n : ℕ) (f : Vec N → ℂ) (x : Vec N) :
    shortOn W R n f x - localOn W R n f x =
      W.c R * ∑ t ∈ shortTimes R, phase R t (-(n : ℤ)) *
        ∑ s ∈ shortOrders R t, scaleCoeff R n *
          (orderOn s R (active R t) t n f x - localOrder s R (active R t) t n f x) := by
  simp only [shortOn_times, localOn, mul_sub, sum_sub_distrib]

theorem short_local_error (hW : WeightLaws W A) (hR : 64 ≤ R)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖shortOn W R (n x) f x - localOn W R (n x) f x‖ ^ 2 ≤
      (localErrorCost A / J R) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  let g (t : ℤ) (s : ℕ) (x : Vec N) := scaleCoeff R (n x) *
    (orderOn s R (active R t) t (n x) f x - localOrder s R (active R t) t (n x) f x)
  let F (t : ℤ) (x : Vec N) := phase R t (-(n x : ℤ)) * ∑ s ∈ shortOrders R t, g t s x
  let K := (16 * shortLimit R ^ 5 * localizationCost / R) ^ 2 * ∑ x, ‖f x‖ ^ 2
  have hA := zero_lt_one.trans_le hW.one_le
  have h₀ : 0 < R := by omega
  have hP := shortLimit_pos h₀
  have hL := localizationCost_pos
  have hE : 0 ≤ ∑ x, ‖f x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) hE
  have hg (t : ℤ) (s : ℕ) (hs : s ∈ shortOrders R t) : ∑ x ∈ E, ‖g t s x‖ ^ 2 ≤ K := by
    have h₁ := (mem_Icc.mp (mem_filter.mp hs).1).1
    have : NeZero s := ⟨by omega⟩
    have h₂ : Short R t s := (mem_filter.mp hs).2
    refine (localOrder_error hR h₂ hn (active R t) f).trans ?_
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) hE
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂.2 5)
        (by norm_num : (0 : ℝ) ≤ 16)) hL.le) (Nat.cast_nonneg _)
  have ht (t : ℤ) (_ : t ∈ shortTimes R) :
      ∑ x ∈ E, ‖F t x‖ ^ 2 ≤ shortLimit R ^ 2 * K := by
    simp only [F, norm_mul, norm_phase, one_mul]
    exact (Large.sum_constant E (shortOrders R t) (g t) K (hg t)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (shortOrders_card h₀ t) 2) hK)
  have hsum : ∑ x ∈ E, ‖∑ t ∈ shortTimes R, F t x‖ ^ 2 ≤
      (3 * shortLimit R) ^ 2 * (shortLimit R ^ 2 * K) :=
    (Large.sum_constant E _ F _ ht).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (shortTimes_card h₀) 2) (mul_nonneg (sq_nonneg _) hK))
  calc
    _ = ‖W.c R‖ ^ 2 * ∑ x ∈ E, ‖∑ t ∈ shortTimes R, F t x‖ ^ 2 := by
      rw [mul_sum]
      simp only [shortOn_sub_local, F, g, norm_mul, mul_pow]
    _ ≤ A ^ 2 * ((3 * shortLimit R) ^ 2 * (shortLimit R ^ 2 * K)) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hW.c_bound R hR) 2) hsum
        (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    _ = (48 * A * localizationCost * (shortLimit R ^ 7 / R)) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
      dsimp only [K]
      ring
    _ ≤ _ := by
      rw [localErrorCost, mul_div_assoc (48 * A * localizationCost) logCost]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (local_power_bound h₀)
          (by positivity : 0 ≤ 48 * A * localizationCost)) 2) hE

def residualCost (A : ℝ) := 2 * (shortErrorCost A + localErrorCost A)
theorem residualCost_nonneg (hA : 0 ≤ A) : 0 ≤ residualCost A :=
  mul_nonneg (by norm_num) (add_nonneg (shortErrorCost_nonneg hA) (localErrorCost_nonneg hA))

theorem finiteL_local_error (hW : WeightLaws W A) (hR : 64 ≤ R)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖finiteL W R (n x) f x - localOn W R (n x) f x‖ ^ 2 ≤
      (residualCost A / J R) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have hA := zero_le_one.trans hW.one_le
  rw [residualCost, mul_div_assoc, add_div]
  exact energy_decompose E _
    (fun x => finiteL W R (n x) f x - shortOn W R (n x) f x)
    (fun x => shortOn W R (n x) f x - localOn W R (n x) f x)
    (div_nonneg (shortErrorCost_nonneg hA) (Nat.cast_nonneg _))
    (div_nonneg (localErrorCost_nonneg hA) (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) (fun _ _ => by ring)
    (finiteL_short_error hW hR E n hn f) (short_local_error hW hR hn f)

end Odd4.Low
