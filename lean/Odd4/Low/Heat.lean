module

public import Odd4.Low.GridDifference
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A maximal estimate for complete grid multipliers

Split off the scalar multiple of the positive kernel. That term obeys
the cube maximal estimate. For the difference, summing the squares over
the chosen dyadic scales and using Plancherel costs only `halfGain t`
in the norm.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

theorem selector_sum_le {X ι : Type*} [DecidableEq ι] (E : Finset X)
    (k : X → ι) (F : ι → X → ℝ) (hF : ∀ j x, 0 ≤ F j x) :
    ∑ x ∈ E, F (k x) x ≤ ∑ j ∈ E.image k, ∑ x ∈ E, F j x := by
  rw [sum_comm]
  exact sum_le_sum fun x hx => single_le_sum (f := fun j => F j x)
    (fun j _ => hF j x) (mem_image_of_mem k hx)

variable {N : ℕ} [NeZero N]

theorem action_const_mul (m : Vec N → ℂ) (f : Vec N → ℂ) (c : ℂ) (x : Vec N) :
    action (fun ξ => c * m ξ) f x = c * action m f x := by
  unfold action ift
  simp only [mul_sum]
  refine Fintype.sum_congr _ _ fun ξ => ?_
  ring

theorem selector_multiplier {ι : Type*} [DecidableEq ι] (E : Finset (Vec N))
    (k : Vec N → ι) (m : ι → Vec N → ℂ) {B : ℝ}
    (hm : ∀ ξ, ∑ j ∈ E.image k, ‖m j ξ‖ ^ 2 ≤ B) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖action (m (k x)) f x‖ ^ 2 ≤ B * ∑ x, ‖f x‖ ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine (selector_sum_le E k (fun j x => ‖action (m j) f x‖ ^ 2) (fun _ _ => sq_nonneg _)).trans ?_
  refine le_trans (sum_le_sum (fun j _ => sum_le_univ_sum_of_nonneg
    (s := E) (fun x => sq_nonneg ‖action (m j) f x‖))) ?_
  apply (mul_le_mul_iff_right₀ (pow_pos hN 4)).mp
  rw [mul_sum, sum_congr rfl (fun j _ => action_energy (m j) f), sum_comm,
    mul_left_comm _ B, ← ft_energy f, mul_sum]
  refine sum_le_sum fun ξ _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hm ξ) (sq_nonneg _)

theorem gain_le_halfGain (t : ℤ) : gain t ≤ halfGain t :=
  le_mul_of_one_le_left (gain_pos _).le (Real.one_le_sqrt.mpr (one_le_time _))

def heatCost := 2 * (packetCost * (9 ^ 4 * 34) + gridErrorCost * Real.sqrt dyadicCost)

theorem heatCost_pos : 0 < heatCost := by
  have := packetCost_pos
  have := gridErrorCost_pos
  have := dyadicCost_pos
  unfold heatCost
  positivity

theorem gridAct_decompose (R : ℕ) (t : ℤ) (s : ℕ) [NeZero s] (f : Vec N → ℂ) (x : Vec N) :
    gridAct R t s f x =
      gridScalar R t s * gridAct R 0 s f x +
      action (fun ξ => gridDiff R t s (frequency ξ)) f x := by
  simp only [gridAct, gridDiff, action_sub, action_const_mul]
  ring

theorem gridAct_maximal (s : ℕ) [NeZero s] (t : ℤ)
    (E : Finset (Vec N)) (k : Vec N → ℕ)
    (hR : ∀ x ∈ E, 64 ≤ 2 ^ k x) (hs : ∀ x ∈ E, (s : ℝ) * time t ≤ (2 : ℝ) ^ k x)
    (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖gridAct (2 ^ k x) t s f x‖ ^ 2 ≤
      (heatCost * halfGain t) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have hp := packetCost_pos
  have hd := gridErrorCost_pos
  have hg := halfGain_pos t
  have hC := dyadicCost_pos
  have hs' (x) (hx : x ∈ E) : (s : ℝ) * time t ≤ (↑(2 ^ k x : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hs x hx
  have h₁ :
      ∑ x ∈ E, ‖gridScalar (2 ^ k x) t s * gridAct (2 ^ k x) 0 s f x‖ ^ 2 ≤
        (packetCost * (9 ^ 4 * 34) * halfGain t) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
    calc
      _ ≤ ∑ x ∈ E, (packetCost * halfGain t) ^ 2 * ‖gridAct (2 ^ k x) 0 s f x‖ ^ 2 := by
        refine sum_le_sum fun x hx => ?_
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          ((gridScalar_norm (hR x hx) (hs' x hx)).trans
            (mul_le_mul_of_nonneg_left (gain_le_halfGain t) hp.le)) 2) (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left (gridAct_positive_energy s (fun x => 2 ^ k x) E
          (fun x hx => grid_radius_le (hs' x hx)) f 0) (sq_nonneg _)).trans_eq ?_
        ring
  let m (j : ℕ) (ξ : Vec N) := gridDiff (2 ^ j) t s (frequency ξ)
  have hm (ξ : Vec N) :
      ∑ j ∈ E.image k, ‖m j ξ‖ ^ 2 ≤ (gridErrorCost * Real.sqrt dyadicCost * halfGain t) ^ 2 := by
    have hr (j : ℕ) (hj : j ∈ E.image k) : 64 ≤ 2 ^ j := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
      exact hR x hx
    have hst (j : ℕ) (hj : j ∈ E.image k) : (s : ℝ) * time t ≤ (2 : ℝ) ^ j := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
      exact hs x hx
    refine (gridDiff_square s t (E.image k) hr hst (frequency ξ)).trans_eq ?_
    rw [mul_pow (_ * Real.sqrt _), mul_pow _ (Real.sqrt _), Real.sq_sqrt hC.le]
    ring
  rw [heatCost, mul_assoc, add_mul]
  exact energy_decompose E _ _ _ (by positivity) (by positivity)
    (sum_nonneg fun _ _ => sq_nonneg _)
    (fun x _ => gridAct_decompose _ _ _ _ _) h₁ (selector_multiplier E k m hm f)

end Odd4.Low
