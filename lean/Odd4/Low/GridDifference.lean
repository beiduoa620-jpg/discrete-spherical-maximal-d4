module

public import Odd4.Low.GridDecay
public import Odd4.Low.DyadicDecay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Removing the constant mode of the complex grid multiplier

The scalar is determined by the value at the origin. Every grid point
has this same value. Subtracting the scalar multiple of the positive
multiplier forces cancellation there, even for the discrete cutoff.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

def gridScalar (R : ℕ) (t : ℤ) (s : ℕ) [NeZero s] : ℂ :=
  fullGrid R t s 0 / fullGrid R 0 s 0

def gridDiff (R : ℕ) (t : ℤ) (s : ℕ) [NeZero s] (ξ : RealVec) : ℂ :=
  fullGrid R t s ξ - gridScalar R t s * fullGrid R 0 s ξ

def gridErrorCost := (128 * (9 : ℝ) ^ 4 + packetCost) * (1 + packetCost)

theorem gridErrorCost_pos : 0 < gridErrorCost := by
  have := packetCost_pos
  unfold gridErrorCost
  positivity

@[simp] theorem time_zero : time 0 = 1 := by simp [time]
@[simp] theorem gain_zero : gain 0 = 1 := by simp [gain]

variable {R s : ℕ} [NeZero s] {t : ℤ}

theorem gridScalar_norm (hR : 64 ≤ R) (hs : (s : ℝ) * time t ≤ R) :
    ‖gridScalar R t s‖ ≤ packetCost * gain t := by
  rw [gridScalar, norm_div]
  exact (div_le_self (norm_nonneg _) (fullGrid_mass_lower (by omega) _)).trans
    (fullGrid_bound hR hs _)

theorem gridDiff_near (hR : 64 ≤ R) (hs : (s : ℝ) * time t ≤ R) (ξ : RealVec) (b : Vec s) :
    ‖gridDiff R t s ξ‖ ≤ gridErrorCost * (R * maxDist (frequency b - ξ)) := by
  have hR' : 0 < R := by omega
  have hs' := grid_radius_le hs
  have hm : fullGrid R 0 s 0 ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le (fullGrid_mass_lower hR' s))
  have hc : gridScalar R t s * fullGrid R 0 s 0 = fullGrid R t s 0 :=
    div_mul_cancel₀ _ hm
  have he : gridDiff R t s ξ =
      (fullGrid R t s ξ - fullGrid R t s 0) -
        gridScalar R t s * (fullGrid R 0 s ξ - fullGrid R 0 s 0) := by
    rw [gridDiff, mul_sub, hc]
    ring
  have hα := (gridScalar_norm hR hs).trans
    (mul_le_of_le_one_right packetCost_pos.le (gain_le_one t))
  let u := (R : ℝ) * maxDist (frequency b - ξ)
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) (maxDist_nonneg _)
  have hp := packetCost_pos
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (fullGrid_near hR' hs' t ξ b)
    (mul_le_mul hα (fullGrid_near hR' hs' 0 ξ b) (norm_nonneg _) hp.le)).trans ?_
  calc
    _ = (128 * 9 ^ 4) * (1 + packetCost) * u := by dsimp only [u]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hp.le) (by positivity)) hu

theorem gridDiff_far (hR : 64 ≤ R) (hs : (s : ℝ) * time t ≤ R)
    (ξ : RealVec) {δ : ℝ} (hδ : 0 ≤ δ) (hfar : ∀ b : Vec s, δ ≤ maxDist (frequency b - ξ)) :
    ‖gridDiff R t s ξ‖ ≤ gridErrorCost * gain t / (1 + R * δ / time t) ^ 2 := by
  have ht := time_pos t
  have hg := gain_pos t
  have hp := packetCost_pos
  have hs₀ : (s : ℝ) * time 0 ≤ R := by
    rw [time_zero, mul_one]
    exact_mod_cast grid_radius_le hs
  have hu : 1 + R * δ / time t ≤ 1 + R * δ :=
    add_le_add_right (div_le_self (by positivity) (one_le_time _)) _
  have h₀ := fullGrid_far hR hs₀ ξ hδ hfar
  rw [gain_zero, time_zero, mul_one, div_one] at h₀
  have h₀' := h₀.trans (div_le_div_of_nonneg_left hp.le (by positivity) (pow_le_pow_left₀
    (by positivity) hu 2))
  have hx := fullGrid_far hR hs ξ hδ hfar
  rw [div_mul_eq_mul_div] at hx
  rw [gridDiff]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add hx (mul_le_mul (gridScalar_norm hR hs) h₀' (norm_nonneg _)
    (by positivity))).trans ?_
  calc
    _ = packetCost * (1 + packetCost) * gain t / (1 + R * δ / time t) ^ 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
      hg.le) (by positivity)

theorem gridDiff_square (s : ℕ) [NeZero s] (t : ℤ) (I : Finset ℕ)
    (hR : ∀ k ∈ I, 64 ≤ 2 ^ k) (hs : ∀ k ∈ I, (s : ℝ) * time t ≤ (2 : ℝ) ^ k)
    (ξ : RealVec) :
    ∑ k ∈ I, ‖gridDiff (2 ^ k) t s ξ‖ ^ 2 ≤
      (gridErrorCost * halfGain t) ^ 2 * dyadicCost := by
  obtain ⟨b, _, hb⟩ := exists_min_image univ
    (fun b : Vec s => maxDist (frequency b - ξ)) univ_nonempty
  let δ := maxDist (frequency b - ξ)
  have hd : 0 ≤ δ := maxDist_nonneg _
  have hfar (b' : Vec s) : δ ≤ maxDist (frequency b' - ξ) := hb b' (mem_univ _)
  calc
    _ ≤ ∑ k ∈ I, (gridErrorCost * halfGain t) ^ 2 * dyadicWeight (2 ^ k * δ) := by
      refine sum_le_sum fun k hk => ?_
      have hs' : (s : ℝ) * time t ≤ (↑(2 ^ k : ℕ) : ℝ) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hs k hk
      refine dyadic_decay_sq t gridErrorCost_pos (by positivity) (norm_nonneg _) ?_ ?_
      · simpa only [Nat.cast_pow, Nat.cast_ofNat] using gridDiff_near (hR k hk) hs' ξ b
      · simpa only [Nat.cast_pow, Nat.cast_ofNat] using gridDiff_far (hR k hk) hs' ξ hd hfar
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_dyadicWeight hd _) (sq_nonneg _)

end Odd4.Low
