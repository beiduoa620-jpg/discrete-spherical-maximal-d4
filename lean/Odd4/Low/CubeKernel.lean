module

public import Odd4.Averages
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Overlap of positive cube averages on a finite group

A homomorphism from the lattice transports the averaging measure to the
finite group. Different lattice offsets may have the same image. Counting
their multiplicities gives the same overlap inequality for every group
and every homomorphism.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset

theorem card_cube_real_pos (r : ℕ) : 0 < ((cube r).card : ℝ) := by
  rw [card_cube]
  positivity

theorem card_cube_double (r : ℕ) :
    ((cube (2 * r)).card : ℝ) ≤ 16 * ((cube r).card : ℝ) := by
  rw [card_cube, card_cube]
  have h := Nat.pow_le_pow_left (by omega : 2 * (2 * r) + 1 ≤ 2 * (2 * r + 1)) 4
  rw [mul_pow] at h
  exact_mod_cast h

theorem cube_sub_mem {r R : ℕ} (hr : r ≤ R) {v w : Point}
    (hv : v ∈ cube r) (hw : w ∈ cube R) : w - v ∈ cube (2 * R) := by
  rw [mem_cube] at hv hw ⊢
  intro i
  rw [Pi.sub_apply]
  have h := hv i
  have h' := hw i
  constructor <;> omega

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def cubeKernel (ι : Point →+ G) (r : ℕ) (x : G) : ℝ :=
  ((cube r).filter (fun v => ι v = x)).card / ((cube r).card : ℝ)

theorem cubeKernel_nonneg (ι : Point →+ G) (r : ℕ) (x : G) :
    0 ≤ cubeKernel ι r x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem cubeKernel_shift (ι : Point →+ G) {r R : ℕ} (hr : r ≤ R)
    {v : Point} (hv : v ∈ cube r) (x : G) :
    cubeKernel ι R (x + ι v) ≤ 16 * cubeKernel ι (2 * R) x := by
  let P := (cube R).filter fun w => ι w = x + ι v
  let Q := (cube (2 * R)).filter fun w => ι w = x
  have hc : P.card ≤ Q.card := by
    refine card_le_card_of_injOn (fun w => w - v) ?_
      (fun _ _ _ _ he => sub_left_injective he)
    intro w hw
    obtain ⟨hw₁, hw₂⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨cube_sub_mem hr hv hw₁, by rw [map_sub, hw₂, add_sub_cancel_right]⟩
  change (P.card : ℝ) / (cube R).card ≤ 16 * ((Q.card : ℝ) / (cube (2 * R)).card)
  rw [← mul_div_assoc, div_le_div_iff₀ (card_cube_real_pos _) (card_cube_real_pos _)]
  refine (mul_le_mul (Nat.cast_le.mpr hc) (card_cube_double R)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_
  ring

variable [Fintype G]

theorem cubeKernel_sum (ι : Point →+ G) (r : ℕ) (x : G) (f : G → ℝ) :
    ∑ y, cubeKernel ι r (x - y) * f y =
      (∑ v ∈ cube r, f (x - ι v)) / ((cube r).card : ℝ) := by
  have he (y : G) : cubeKernel ι r (x - y) * f y =
      (∑ v ∈ cube r, if y = x - ι v then f y else 0) / ((cube r).card : ℝ) := by
    have h (v : Point) : y = x - ι v ↔ ι v = x - y := by
      rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_comm]
    simp only [h, ← sum_filter, sum_const, nsmul_eq_mul, cubeKernel, div_mul_eq_mul_div]
  simp only [he, ← sum_div]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]

theorem cubeKernel_mass (ι : Point →+ G) (r : ℕ) (x : G) :
    ∑ y, cubeKernel ι r (x - y) = 1 := by
  have h := cubeKernel_sum ι r x (fun _ => 1)
  simpa only [mul_one, sum_const, nsmul_eq_mul, div_self (card_cube_real_pos r).ne'] using h

theorem cubeKernel_overlap_of_le (ι : Point →+ G) {r R : ℕ} (hr : r ≤ R) (x y : G) :
    ∑ z, cubeKernel ι r (y - z) * cubeKernel ι R (x - z) ≤
      16 * cubeKernel ι (2 * R) (x - y) := by
  rw [cubeKernel_sum ι r y (fun z => cubeKernel ι R (x - z))]
  rw [div_le_iff₀ (card_cube_real_pos _), mul_comm _ ((cube r).card : ℝ)]
  refine (sum_le_card_nsmul _ _ _ (fun v hv => ?_)).trans_eq (nsmul_eq_mul _ _)
  rw [← sub_add]
  exact cubeKernel_shift ι hr hv (x - y)

theorem cubeKernel_overlap (ι : Point →+ G) (r R : ℕ) (x y : G) :
    ∑ z, cubeKernel ι R (x - z) * cubeKernel ι r (y - z) ≤
      16 * cubeKernel ι (2 * R) (x - y) + 16 * cubeKernel ι (2 * r) (y - x) := by
  rcases le_total R r with h | h
  · exact (cubeKernel_overlap_of_le ι h y x).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (cubeKernel_nonneg _ _ _)))
  · simp_rw [mul_comm (cubeKernel ι R _) (cubeKernel ι r _)]
    exact (cubeKernel_overlap_of_le ι h x y).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (cubeKernel_nonneg _ _ _)))

end Odd4.Low
