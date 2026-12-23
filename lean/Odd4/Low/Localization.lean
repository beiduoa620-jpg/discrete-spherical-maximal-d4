module

public import Odd4.Low.Masks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Localising one rational frequency

For a point of order `s`, the local multiplier equals the complete
grid multiplier on its fixed neighbourhood and vanishes outside.
In the former case the error comes only from the other grid points.
In the latter case the desired summand itself is far away.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

variable {s R N : ℕ} [NeZero s] [NeZero N] {t : ℤ}

omit [NeZero s] in
theorem short_grid_range (hR : 0 < R) (hs : Short R t s) :
    (s : ℝ) * time t ≤ R := by
  refine le_trans (mul_le_mul hs.2 hs.1 (time_pos _).le (shortLimit_pos hR).le) ?_
  rw [← sq]
  exact shortLimit_pow_le hR (by decide)

def localizationCost := 10000 * packetCost
theorem localizationCost_pos : 0 < localizationCost := mul_pos (by norm_num) packetCost_pos

theorem mask_tail (hR : 0 < R) (hs : Short R t s) :
    packetCost * gain t / (1 + R / time t * maskRadius s) ^ 2 ≤ localizationCost / R := by
  have ht := time_pos t
  have hp := packetCost_pos
  have hρ := maskRadius_pos (Nat.pos_of_ne_zero (NeZero.ne s))
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have hq : time t ^ 2 * (s : ℝ) ^ 4 ≤ R := by
    refine le_trans ?_ (shortLimit_pow_le hR (by decide : 6 ≤ 40))
    rw [show (6 : ℕ) = 2 + 4 by decide, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ ht.le hs.1 2)
      (pow_le_pow_left₀ hs₀.le hs.2 4) (by positivity) (by positivity)
  calc
    _ ≤ packetCost / (R / time t * maskRadius s) ^ 2 := by
      exact div_le_div₀ hp.le (mul_le_of_le_one_right hp.le (gain_le_one _))
        (by positivity) (pow_le_pow_left₀ (by positivity)
          (le_add_of_nonneg_left zero_le_one) 2)
    _ ≤ _ := by
      unfold maskRadius localizationCost
      field_simp
      linarith

theorem localized_error_norm (hR : 64 ≤ R) (hs : Short R t s)
    (γ : Exact s) (ξ : Vec N) :
    ‖orderMult R t s N γ ξ - fullGrid R t s (frequency ξ) * mask s N γ ξ‖ ≤
      localizationCost / R := by
  have h₀ : 0 < R := by omega
  have hρ := maskRadius_pos (Nat.pos_of_ne_zero (NeZero.ne s))
  have hfar := sum_W4_far hR (short_grid_range h₀ hs) (frequency ξ)
  refine le_trans ?_ (mask_tail h₀ hs)
  rw [orderMult, mask]
  split
  · next hnear =>
    let F (b : Vec s) := W4 R t (frequency b - frequency ξ)
    have hout (b) (hb : b ∈ univ.erase γ.val) :
        maskRadius s ≤ maxDist (frequency b - frequency ξ) := by
      by_contra! h
      exact (mem_erase.mp hb).1 (grid_near_unique _ _ _ h.le hnear)
    rw [mul_one, fullGrid, ← add_sum_erase univ F (mem_univ γ.val)]
    change ‖F γ.val - (F γ.val + ∑ b ∈ univ.erase γ.val, F b)‖ ≤ _
    rw [sub_add_cancel_left, norm_neg]
    exact (norm_sum_le _ _).trans (hfar _ hρ.le hout)
  · next hout =>
    rw [mul_zero, sub_zero]
    have h := hfar {γ.val} hρ.le (by
      intro b hb
      rw [mem_singleton.mp hb]
      exact le_of_not_ge hout)
    simpa only [sum_singleton] using h

def localValues (s : ℕ) [NeZero s] (R : ℕ) (t : ℤ) (f : Vec N → ℂ)
    (x : Vec N) (γ : Exact s) : ℂ :=
  gridAct R t s (action (mask s N γ) f) x

theorem localValues_error (hR : 64 ≤ R) (hs : Short R t s)
    (f : Vec N → ℂ) (γ : Exact s) :
    ∑ x, ‖values s R t f x γ - localValues s R t f x γ‖ ^ 2 ≤
      (localizationCost / R) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  let m (ξ : Vec N) := orderMult R t s N γ ξ - fullGrid R t s (frequency ξ) * mask s N γ ξ
  have he (x : Vec N) :
      values s R t f x γ - localValues s R t f x γ = action m f x := by
    rw [values, waveOn, localValues, gridAct, action_comp]
    exact (action_sub _ _ _ _).symm
  simp only [he]
  exact action_energy_le m f (localized_error_norm hR hs γ)

def localOrder (s R D : ℕ) (t : ℤ) (n : ℕ) (f : Vec N → ℂ) (x : Vec N) : ℂ :=
  if hs : s = 0 then 0 else
    have : NeZero s := ⟨hs⟩
    orderRows (localValues s R t f x) n D

theorem localOrder_eq (s : ℕ) [NeZero s] (R D : ℕ) (t : ℤ)
    (n : ℕ) (f : Vec N → ℂ) (x : Vec N) :
    localOrder s R D t n f x = orderRows (localValues s R t f x) n D := by
  rw [localOrder, dite_eq_right (NeZero.ne s)]

def localOn (W : Weights) (R n : ℕ) (f : Vec N → ℂ) (x : Vec N) : ℂ :=
  W.c R * ∑ t ∈ shortTimes R, phase R t (-(n : ℤ)) *
    ∑ s ∈ shortOrders R t, scaleCoeff R n * localOrder s R (active R t) t n f x

end Odd4.Low
