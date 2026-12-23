module

public import Odd4.Low.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The remainder after restriction to short frequencies and small orders

The error is the sum of the weight comparison and the omitted orders. Its
norm costs `1 / J R` for every input, including inputs depending on the box.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

theorem energy_decompose {X : Type*} (E : Finset X) (f u v : X → ℂ)
    {a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (he : ∀ x ∈ E, f x = u x + v x)
    (hu : ∑ x ∈ E, ‖u x‖ ^ 2 ≤ a ^ 2 * K) (hv : ∑ x ∈ E, ‖v x‖ ^ 2 ≤ b ^ 2 * K) :
    ∑ x ∈ E, ‖f x‖ ^ 2 ≤ (2 * (a + b)) ^ 2 * K := by
  calc
    _ ≤ ∑ x ∈ E, 2 * (‖u x‖ ^ 2 + ‖v x‖ ^ 2) :=
      sum_le_sum fun x hx => by rw [he x hx]; exact Large.two_term_bound _ _
    _ ≤ 2 * (a ^ 2 * K + b ^ 2 * K) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hu hv) (by norm_num)
    _ ≤ _ := by
      rw [← add_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg ha hb]) hK

variable {N R : ℕ} [NeZero N] {W : Weights} {A : ℝ}

def shortOn (W : Weights) (R n : ℕ) (f : Vec N → ℂ) (x : Vec N) : ℂ :=
  scaleCoeff R n * W.c R * ∑ t ∈ freq R,
    phase R t (-(n : ℤ)) * ∑ s ∈ shortOrders R t, orderOn s R (active R t) t n f x

theorem principal_sub_short (W : Weights) (R n : ℕ) (f : Vec N → ℂ) (x : Vec N) :
    principal W R n f x - shortOn W R n f x =
      ∑ t ∈ freq R, W.c R * phase R t (-(n : ℤ)) *
        ∑ s ∈ longOrders R t, scaleCoeff R n * orderOn s R (active R t) t n f x := by
  rw [principal_order_sum, shortOn, ← mul_sub, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  let F (s : ℕ) := orderOn s R (active R t) t n f x
  have he : (∑ s ∈ Icc 1 (active R t), F s) - ∑ s ∈ shortOrders R t, F s =
      ∑ s ∈ longOrders R t, F s := by
    exact sub_eq_iff_eq_add'.mpr (sum_filter_add_sum_filter_not _ (Short R t) F).symm
  rw [← mul_sub, he, ← mul_sum]
  dsimp only [F]
  ring

def omittedCost (A : ℝ) : ℝ := A * blockCost * tailCost * halfMass
theorem omittedCost_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ omittedCost A :=
  mul_nonneg (mul_nonneg (mul_nonneg hA blockCost_pos.le) tailCost_pos.le) halfMass_nonneg

theorem principal_omitted (hW : WeightLaws W A) (hR : 64 ≤ R)
    (E : Finset (Vec N)) (n : Vec N → ℕ)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖principal W R (n x) f x - shortOn W R (n x) f x‖ ^ 2 ≤
      (omittedCost A / (J R : ℝ)) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have hA := zero_lt_one.trans_le hW.one_le
  have hB := blockCost_pos
  have hT := tailCost_pos
  let w (t : ℤ) := A * (blockCost * tailCost / J R * halfGain t)
  let F (t : ℤ) (x : Vec N) :=
    W.c R * phase R t (-(n x : ℤ)) *
      ∑ s ∈ longOrders R t, scaleCoeff R (n x) * orderOn s R (active R t) t (n x) f x
  have hw (t) (_ : t ∈ freq R) : 0 ≤ w t := by
    have := halfGain_pos t
    dsimp only [w]
    positivity
  have hb (t) (_ : t ∈ freq R) : ∑ x ∈ E, ‖F t x‖ ^ 2 ≤ w t ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
    have he := long_orders_energy hR t (E := E) (n := n)
      (c := fun x => scaleCoeff R (n x)) (fun x hx => (hn x hx).1.pos.ne')
      (fun x hx => scaleCoeff_le_rho (hn x hx).1 (hn x hx).2) f
    simp only [F, norm_mul, norm_phase, mul_one, mul_pow]
    rw [← mul_sum]
    dsimp only [w]
    rw [mul_pow A, mul_assoc (A ^ 2)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hW.c_bound R hR) 2)
      he (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hsum : ∑ t ∈ freq R, w t ≤ omittedCost A / (J R : ℝ) := by
    dsimp only [w]
    rw [← mul_sum, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sum_halfGain_le _) (by positivity))
      hA.le).trans_eq ?_
    unfold omittedCost
    ring
  simp only [principal_sub_short]
  exact (Large.sum_weighted E _ w F _ hw hb).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hw) hsum 2)
      (sum_nonneg fun _ _ => sq_nonneg _))

def shortErrorCost (A : ℝ) := 2 * (comparisonCost A + omittedCost A)
theorem shortErrorCost_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ shortErrorCost A :=
  mul_nonneg (by norm_num) (add_nonneg (comparisonCost_nonneg hA) (omittedCost_nonneg hA))

theorem finiteL_short_error (hW : WeightLaws W A) (hR : 64 ≤ R)
    (E : Finset (Vec N)) (n : Vec N → ℕ)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖finiteL W R (n x) f x - shortOn W R (n x) f x‖ ^ 2 ≤
      (shortErrorCost A / (J R : ℝ)) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have hA := zero_le_one.trans hW.one_le
  rw [shortErrorCost, mul_div_assoc, add_div]
  exact energy_decompose E _
    (fun x => finiteL W R (n x) f x - principal W R (n x) f x)
    (fun x => principal W R (n x) f x - shortOn W R (n x) f x)
    (div_nonneg (comparisonCost_nonneg hA) (Nat.cast_nonneg _))
    (div_nonneg (omittedCost_nonneg hA) (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) (fun x _ => by ring)
    (finiteL_comparison hW hR E n hn f) (principal_omitted hW hR E n hn f)

end Odd4.Low
