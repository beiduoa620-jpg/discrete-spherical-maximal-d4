module

public import Odd4.Low.FullGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounds close to and far from the complete grid

Two of the eight powers of spatial decay are retained, with the other
six summed over the rational grid. Close to a grid point, a direct
estimate on the spatial kernel instead measures the change from its
value at that point.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

variable {s R : ℕ} [NeZero s]

theorem time_le_of_grid {t : ℤ} (hs : (s : ℝ) * time t ≤ R) : time t ≤ R :=
  (le_mul_of_one_le_left (time_pos t).le
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s) : (1 : ℝ) ≤ s)).trans hs

omit [NeZero s] in
theorem grid_radius_le {t : ℤ} (hs : (s : ℝ) * time t ≤ R) : s ≤ R := by
  exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg s) (one_le_time t)).trans hs

def packetCost : ℝ := 2 * 7 ^ 4 * multCost
theorem packetCost_pos : 0 < packetCost := mul_pos (by norm_num) multCost_pos

theorem sum_W4_far {t : ℤ} (hR : 64 ≤ R) (hs : (s : ℝ) * time t ≤ R)
    (ξ : RealVec) (P : Finset (Vec s)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfar : ∀ b ∈ P, δ ≤ maxDist (frequency b - ξ)) :
    ∑ b ∈ P, ‖W4 R t (frequency b - ξ)‖ ≤
      packetCost * gain t / (1 + R / time t * δ) ^ 2 := by
  have ht := time_pos t
  have ht' := time_le_of_grid hs
  have hL : 0 < R / time t := div_pos (ht.trans_le ht') ht
  have hrad : 2 * s / (R / time t) + 5 ≤ 7 := by
    have h : s / (R / time t) ≤ 1 := (div_le_one hL).mpr ((le_div_iff₀ ht).mpr hs)
    rw [mul_div_assoc]
    linarith
  have hM := multCost_pos
  have hg := gain_pos t
  let A := multCost * gain t / (1 + R / time t * δ) ^ 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hnear (b : Vec s) (_ : b ∈ P) :
      (centered ξ b).1 = s ∧ Near ξ
        (R / time t * maxDist (frequency b - ξ) / (R / time t)) (centered ξ b) := by
    rw [mul_div_cancel_left₀ _ hL.ne']
    exact ⟨rfl, centered_near _ _⟩
  have hpoint (b : Vec s) (hb : b ∈ P) :
      ‖W4 R t (frequency b - ξ)‖ ≤
        A / (1 + R / time t * maxDist (frequency b - ξ)) ^ 6 := by
    have hη := maxDist_nonneg (frequency b - ξ)
    refine (W4_short hR ht' _).trans ?_
    dsimp only [A]
    rw [div_div]
    have hle : 1 + R / time t * δ ≤ 1 + R / time t * maxDist (frequency b - ξ) := by
      gcongr
      exact hfar b hb
    rw [show (8 : ℕ) = 2 + 6 by decide, pow_add]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 2) (by positivity))
  refine (sum_grid_weight (centered ξ) (fun b => R / time t * maxDist (frequency b - ξ))
    (fun b => ‖W4 R t (frequency b - ξ)‖) hL hA (centered_inj ξ).injOn hnear
    (fun b _ => mul_nonneg hL.le (maxDist_nonneg _)) hpoint).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrad 4) (by norm_num : (0:ℝ) ≤ 2))
    hA).trans_eq ?_
  dsimp only [A, packetCost]
  ring

theorem fullGrid_far {t : ℤ} (hR : 64 ≤ R) (hs : (s : ℝ) * time t ≤ R)
    (ξ : RealVec) {δ : ℝ} (hδ : 0 ≤ δ) (hfar : ∀ b : Vec s, δ ≤ maxDist (frequency b - ξ)) :
    ‖fullGrid R t s ξ‖ ≤ packetCost * gain t / (1 + R / time t * δ) ^ 2 :=
  (norm_sum_le _ _).trans (sum_W4_far hR hs ξ univ hδ (fun b _ => hfar b))

theorem fullGrid_bound {t : ℤ} (hR : 64 ≤ R) (hs : (s : ℝ) * time t ≤ R) (ξ : RealVec) :
    ‖fullGrid R t s ξ‖ ≤ packetCost * gain t := by
  simpa only [mul_zero, add_zero, one_pow, div_one] using
    fullGrid_far hR hs ξ le_rfl (fun _ => maxDist_nonneg _)

theorem pairPhase_small (η : RealVec) {v : Point} (hv : v ∈ cube (4 * R)) :
    ‖pairPhase η v - 1‖ ≤ 128 * R * maxDist η := by
  let m : ℤ := ∑ i, round (η i) * v i
  have he : pairPhase η v = osc (∑ i, (η i - round (η i)) * (v i : ℝ)) := by
    rw [pairPhase, ← osc_sub_int _ m]
    dsimp only [m]
    simp only [Int.cast_sum, Int.cast_mul, sub_mul, sum_sub_distrib]
  have hcoord (i : Fin 4) :
      |(η i - round (η i)) * (v i : ℝ)| ≤ maxDist η * (4 * R) := by
    rw [abs_mul]
    have hi := abs_le.mpr (mem_cube.mp hv i)
    exact mul_le_mul (torusDist_le_max η i) (by exact_mod_cast hi)
      (abs_nonneg _) (maxDist_nonneg _)
  rw [he]
  refine (osc_sub_one_le _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hcoord i))
    (by norm_num : (0 : ℝ) ≤ 8)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  push_cast
  ring

theorem fullGrid_near (hR : 0 < R) (hs : s ≤ R) (t : ℤ) (ξ : RealVec) (b : Vec s) :
    ‖fullGrid R t s ξ - fullGrid R t s 0‖ ≤
      128 * 9 ^ 4 * (R * maxDist (frequency b - ξ)) := by
  have hd := maxDist_nonneg (frequency b - ξ)
  have hp (w : Point) (hw : w ∈ cube (4 * R / s)) :
      ‖pairPhase (-ξ) (dilate s w) - 1‖ ≤ 128 * R * maxDist (frequency b - ξ) := by
    have h := pairPhase_small (frequency b - ξ) ((dilate_mem _ _ _).mpr hw)
    rw [sub_eq_add_neg (frequency b) ξ, pairPhase_add, pairPhase_frequency, reduce_dilate, dotProduct_zero,
      AddChar.map_zero_eq_one, one_mul, ← sub_eq_add_neg] at h
    exact h
  rw [fullGrid_eq, fullGrid_eq, neg_zero, ← sub_div, ← mul_sub, ← sum_sub_distrib, norm_div,
    norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  have hterm (w : Point) (hw : w ∈ cube (4 * R / s)) :
      ‖(window R (dilate s w) : ℂ) * phase R t (Q (dilate s w)) *
        pairPhase (-ξ) (dilate s w) -
        (window R (dilate s w) : ℂ) * phase R t (Q (dilate s w)) *
          pairPhase 0 (dilate s w)‖ ≤ 128 * R * maxDist (frequency b - ξ) := by
    rw [← mul_sub, pairPhase_zero, norm_mul, norm_mul, norm_phase, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (window_bounds _ _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (window_bounds _ _).2).trans (hp w hw)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (sum_le_sum hterm)) (by positivity)) (by positivity)).trans ?_
  rw [sum_const, nsmul_eq_mul, div_le_iff₀ (by positivity), ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (upper_lattice_card hs) (by positivity)).trans_eq ?_
  ring

end Odd4.Low
