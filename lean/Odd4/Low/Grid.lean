module

public import Odd4.Low.Multiplier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# From rational grids to a uniform quadratic multiplier estimate

For each frequency, choose its representative nearest the evaluation point.
The representatives inject into the lattice numerators used in the counting
estimate. At large time we instead count all `q^4` grid points.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

variable {q : ℕ} [NeZero q]

def frequency (b : Vec q) : RealVec := fun i => ((b i).val : ℝ) / q

def centered (ξ : RealVec) (b : Vec q) : GridPoint :=
  (q, fun i => ((b i).val : ℤ) - (q : ℤ) * round ((frequency b - ξ) i))

theorem centered_mod (ξ : RealVec) (b : Vec q) (i : Fin 4) :
    ((centered ξ b).2 i : ZMod q) = b i := by
  simp only [centered, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    ZMod.natCast_self, zero_mul, sub_zero]

theorem centered_inj (ξ : RealVec) : Function.Injective (centered (q := q) ξ) := by
  intro b b' he
  funext i
  rw [← centered_mod ξ b i, ← centered_mod ξ b' i, he]

theorem centered_near (ξ : RealVec) (b : Vec q) :
    Near ξ (maxDist (frequency b - ξ)) (centered ξ b) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  intro i
  have he : ((centered ξ b).2 i : ℝ) - q * ξ i =
      q * ((frequency b - ξ) i - round ((frequency b - ξ) i)) := by
    simp only [centered, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Pi.sub_apply, frequency]
    field_simp
    ring
  change |((centered ξ b).2 i : ℝ) - q * ξ i| ≤ q * maxDist (frequency b - ξ)
  rw [he, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (torusDist_le_max _ i) (Nat.cast_nonneg _)

theorem sum_W4_short {R : ℕ} (hR : 64 ≤ R) {t : ℤ} (ht : time t ≤ R)
    (q : ℕ) [NeZero q] (ξ : RealVec) :
    (∑ b : Vec q, ‖W4 R t (frequency b - ξ)‖) ≤
      2 * (2 * q / (R / time t) + 5) ^ 4 * (multCost * gain t) := by
  have ht' := time_pos t
  have hL : 0 < R / time t := div_pos (ht'.trans_le ht) ht'
  refine sum_grid_weight (ξ := ξ) (centered ξ)
    (fun b => R / time t * maxDist (frequency b - ξ))
    (fun b => ‖W4 R t (frequency b - ξ)‖) hL
    (mul_nonneg multCost_pos.le (gain_pos t).le) (centered_inj ξ).injOn ?_
    (fun _ _ => mul_nonneg hL.le (maxDist_nonneg _)) (fun b _ => W4_short_six hR ht _)
  intro b _
  rw [mul_div_cancel_left₀ _ hL.ne']
  exact ⟨rfl, centered_near ξ b⟩

def gridCost : ℝ := 1250 * multCost
theorem gridCost_pos : 0 < gridCost := mul_pos (by norm_num) multCost_pos

/-- Uniform in all frequency parameters and all positive denominators. -/
theorem sum_W4 {R : ℕ} (hR : 64 ≤ R) (t : ℤ) (q : ℕ) [NeZero q] (ξ : RealVec) :
    (∑ b : Vec q, ‖W4 R t (frequency b - ξ)‖) ≤
      gridCost * gain t * (1 + q * time t / R) ^ 4 := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have ht := time_pos t
  have hM := multCost_pos
  have hg := gain_pos t
  rcases le_total (time t) (R : ℝ) with h | h
  · have he : 2 * q / (R / time t) + 5 ≤ 5 * (1 + q * time t / R) := by
      field_simp
      nlinarith [mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) ht.le]
    refine (sum_W4_short hR h q ξ).trans ?_
    calc
      _ ≤ 2 * (5 * (1 + q * time t / R)) ^ 4 * (multCost * gain t) := by gcongr
      _ = _ := by unfold gridCost; ring
  · have he : (q : ℝ) * (1 + time t / R) ≤ 2 * (1 + q * time t / R) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    calc
      _ ≤ ∑ _b : Vec q, weylCost ^ 2 * (1 + time t / R) ^ 4 / time t ^ 2 :=
        sum_le_sum fun _ _ => W4_weyl hR _ _
      _ = weylCost ^ 2 * (1 / time t ^ 2) * ((q : ℝ) * (1 + time t / R)) ^ 4 := by
        rw [sum_const, nsmul_eq_mul, card_univ, card_vec, Nat.cast_pow]
        ring
      _ ≤ multCost * gain t * (2 * (1 + q * time t / R)) ^ 4 := by
        gcongr
        · exact weylCost_le_multCost
        · exact inv_sq_le_gain _
      _ ≤ _ := by
        rw [mul_pow (2 : ℝ), ← mul_assoc, gridCost]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [mul_nonneg hM.le hg.le]

theorem sum_W4_separated {R : ℕ} (hR : 64 ≤ R) (t : ℤ) (q : ℕ) [NeZero q]
    (hq : q * time t ≤ R) (ξ : RealVec) :
    (∑ b : Vec q, ‖W4 R t (frequency b - ξ)‖) ≤ 16 * gridCost * gain t := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have ht := time_pos t
  have h : 1 + q * time t / R ≤ 2 := by linarith [(div_le_one hr).mpr hq]
  refine (sum_W4 hR t q ξ).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 4)
    (mul_nonneg gridCost_pos.le (gain_pos _).le)).trans_eq ?_
  ring

def unitMultiplier (R : ℕ) (t : ℤ) (a : (ZMod q)ˣ) (ξ : RealVec) : ℂ :=
  ∑ b : Vec q, G a b * W4 R t (frequency b - ξ)

theorem unitMultiplier_norm {R : ℕ} (hR : 64 ≤ R) (t : ℤ)
    (a : (ZMod q)ˣ) (ξ : RealVec) :
    ‖unitMultiplier R t a ξ‖ ≤
      4 / (q : ℝ) ^ 2 * (gridCost * gain t * (1 + q * time t / R) ^ 4) := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_W4 hR t q ξ) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun b _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (G_norm_le a b) (norm_nonneg _)

end Odd4.Low
