module

public import Odd4.Low.Scales
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Summing the omitted orders

If a dyadic block contributes to the remainder, either its order or its
time frequency exceeds `shortLimit R`. The decreasing part of the
estimate then gains one eighth power of this threshold. For the growing
part, summation starts at the largest active order.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

def Short (R : ℕ) (t : ℤ) (s : ℕ) : Prop :=
  time t ≤ shortLimit R ∧ (s : ℝ) ≤ shortLimit R

instance (R : ℕ) (t : ℤ) (s : ℕ) : Decidable (Short R t s) := by unfold Short; infer_instance

def shortOrders (R : ℕ) (t : ℤ) :=
  (Icc 1 (active R t)).filter (Short R t)

def longOrders (R : ℕ) (t : ℤ) :=
  (Icc 1 (active R t)).filter (fun s => ¬ Short R t s)

private theorem root8_le_sqrt {x : ℝ} (hx : 1 ≤ x) : root8 x ≤ Real.sqrt x := by
  have hx' := zero_le_one.trans hx
  rw [root8_rpow hx', Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

private theorem tail_decreasing {R s S : ℕ} {t : ℤ} (hR : 0 < R) (hS : 0 < S)
    (hs : s < 2 * S) (hl : ¬ Short R t s) :
    1 / root4 S ≤ 2 * logCost * (Real.sqrt (time t) / J R) * (1 / root8 S) := by
  have hs' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have h₈ := one_le_root8 hs'
  have ht := Real.one_le_sqrt.mpr (one_le_time t)
  have hJ : 0 < (J R : ℝ) := by exact_mod_cast J_pos R
  have hL := logCost_pos
  have h : root8 (shortLimit R) ≤ 2 * Real.sqrt (time t) * root8 S := by
    by_cases h₁ : time t ≤ shortLimit R
    · have h₂ : (s : ℝ) > shortLimit R := lt_of_not_ge (fun h => hl ⟨h₁, h⟩)
      have h₃ : (s : ℝ) ≤ 2 * S := by exact_mod_cast hs.le
      have h₄ : root8 2 ≤ 2 := by
        refine (root8_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)).trans ?_
        rw [Real.sqrt_le_iff]
        norm_num
      refine (root8_mono (h₂.le.trans h₃)).trans ?_
      rw [root8_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right (h₄.trans (by linarith)) (root8_nonneg _)
    · refine ((root8_mono (le_of_not_ge h₁)).trans (root8_le_sqrt (one_le_time t))).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left h₈ (Real.sqrt_nonneg (time t))]
  have hbound := (J_short hR).trans (mul_le_mul_of_nonneg_left h hL.le)
  have hpos := zero_lt_one.trans_le h₈
  rw [← root8_sq]
  field_simp
  linarith

theorem active_sqrt_le {R : ℕ} (hR : 0 < R) (t : ℤ) :
    Real.sqrt (active R t / (R / time t)) ≤ Real.sqrt (time t) / J R := by
  have ht := time_pos t
  rw [div_div_eq_mul_div, mul_comm (active R t : ℝ), mul_div_assoc,
    Real.sqrt_mul ht.le, div_eq_mul_one_div (Real.sqrt _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  refine le_trans ?_ (sqrt_smallCut_le hR)
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr active_le)) (Real.sqrt_nonneg _)

def tailBand (R : ℕ) (t : ℤ) (k : ℕ) : ℝ :=
  2 * logCost * (Real.sqrt (time t) / J R) * (1 / root8 (2 ^ k)) +
    root4 (2 ^ k) / root4 (active R t) * (Real.sqrt (time t) / J R)

theorem tailBand_nonneg (R : ℕ) (t : ℤ) (k : ℕ) : 0 ≤ tailBand R t k := by
  have := logCost_pos
  have := root8_nonneg (2 ^ k)
  have := root4_nonneg (2 ^ k)
  have := root4_nonneg (active R t)
  unfold tailBand
  positivity

theorem bandFactor_le_tail {R s k : ℕ} {t : ℤ} (hR : 0 < R) (hs : s < 2 * 2 ^ k)
    (hl : ¬ Short R t s) :
    bandFactor (2 ^ k) (active R t) (R / time t) ≤ tailBand R t k := by
  have h := tail_decreasing hR (by positivity : 0 < 2 ^ k) hs hl
  simp only [bandFactor, Nat.cast_pow, Nat.cast_ofNat] at h ⊢
  exact add_le_add h (mul_le_mul_of_nonneg_left (active_sqrt_le hR t)
    (div_nonneg (root4_nonneg _) (root4_nonneg _)))

def tailCost : ℝ := 2 * logCost * forwardCost + reverseCost

theorem tailCost_pos : 0 < tailCost :=
  add_pos (mul_pos (mul_pos (by norm_num) logCost_pos) forwardCost_pos) reverseCost_pos

theorem sum_tailBand_le {R : ℕ} {t : ℤ} (hD : 0 < active R t) :
    ∑ k ∈ range (J (active R t)), tailBand R t k ≤
      tailCost * (Real.sqrt (time t) / J R) := by
  have := logCost_pos
  simp only [tailBand, sum_add_distrib, ← mul_sum, ← sum_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (sum_inv_root8_pow_le _) (by positivity))
    (mul_le_mul_of_nonneg_right (sum_root4_ratio_le hD) (by positivity))).trans_eq ?_
  unfold tailCost
  ring

variable {N R : ℕ} [NeZero N] {E : Finset (Vec N)} {n : Vec N → ℕ} {c : Vec N → ℂ}

theorem long_orders_energy (hR : 64 ≤ R) (t : ℤ)
    (hn : ∀ x ∈ E, n x ≠ 0) (hc : ∀ x ∈ E, ‖c x‖ ≤ 1 / rho (n x))
    (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖∑ s ∈ longOrders R t, c x * orderOn s R (active R t) t (n x) f x‖ ^ 2 ≤
      (blockCost * tailCost / J R * halfGain t) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have hB := blockCost_pos
  have hG := gain_pos t
  have hE : 0 ≤ ∑ x, ‖f x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hz : active R t = 0
  · have he : longOrders R t = ∅ := by simp [longOrders, hz]
    rw [he]
    simpa only [sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sum_const_zero] using (mul_nonneg (sq_nonneg (blockCost * tailCost /
        (J R : ℝ) * halfGain t)) hE)
  have hD := Nat.pos_of_ne_zero hz
  let I (k : ℕ) := (longOrders R t).filter fun s => s.log2 = k
  let V (k : ℕ) (x : Vec N) :=
    ∑ s ∈ I k, c x * orderOn s R (active R t) t (n x) f x
  let w (k : ℕ) := blockCost * gain t * tailBand R t k
  have hw (k : ℕ) (_ : k ∈ range (J (active R t))) : 0 ≤ w k :=
    mul_nonneg (mul_nonneg hB.le hG.le) (tailBand_nonneg _ _ _)
  have hsum : ∑ k ∈ range (J (active R t)), w k ≤ blockCost * tailCost / J R * halfGain t := by
    dsimp only [w]
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_tailBand_le hD) (by positivity)).trans_eq ?_
    unfold halfGain
    ring
  have hb (k : ℕ) (hk : k ∈ range (J (active R t))) :
      ∑ x ∈ E, ‖V k x‖ ^ 2 ≤ w k ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
    rcases (I k).eq_empty_or_nonempty with he | ⟨s, hs⟩
    · simp only [V, he, sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sum_const_zero]
      exact mul_nonneg (sq_nonneg _) hE
    have hI (m) (hm : m ∈ I k) : 2 ^ k ≤ m ∧ m < 2 * 2 ^ k ∧ m ≤ active R t := by
      obtain ⟨hl, hj⟩ := mem_filter.mp hm
      obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp (mem_filter.mp hl).1
      exact ⟨(log_band hm₁ hj).1, (log_band hm₁ hj).2, hm₂⟩
    have hl := (mem_filter.mp (mem_filter.mp hs).1).2
    refine (block_energy hR t (active_time_le R t) (by positivity) (dyadic_le hD hk)
      hI hn hc f).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hB.le hG.le) (bandFactor_nonneg _ _ _))
        (mul_le_mul_of_nonneg_left
          (bandFactor_le_tail (by omega : 0 < R) (hI s hs).2.1 hl) (by positivity)) _) hE
  have hm (s) (hs : s ∈ longOrders R t) : s.log2 ∈ range (J (active R t)) :=
    log_in_J (mem_Icc.mp (mem_filter.mp hs).1).2
  calc
    _ = ∑ x ∈ E, ‖∑ k ∈ range (J (active R t)), V k x‖ ^ 2 := by
      refine sum_congr rfl fun x _ => ?_
      dsimp only [V, I]
      rw [sum_fiberwise_of_maps_to hm]
    _ ≤ _ := (Large.sum_weighted E _ w V _ hw hb).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hw) hsum 2) hE)

end Odd4.Low
