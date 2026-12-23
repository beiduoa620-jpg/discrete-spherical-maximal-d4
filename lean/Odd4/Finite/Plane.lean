module

public import Odd4.Finite.Fibres

/-!
# Restriction of the centres to a hyperplane

For (7.5) we average the input over translations by multiples of the normal w.
On the hyperplane the phase from translation by s • w is independent of the
centre.  Its leading coefficient in s is quad w, so the multiplicity bound for
a quadratic supplies the factor two.  The spatial Plancherel identity is then
applied on the full four-dimensional group.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset ZMod

variable {p : ℕ} [Fact p.Prime]

/-- Sum along the normal, with the phase produced by translating the input. -/
def normalSum (w : Vec p) (b a : ZMod p) (F : Vec p → ℂ) (y : Vec p) : ℂ :=
  ∑ s : ZMod p, stdAddChar (a * (quad w * s ^ 2 + (2 * (dotProduct w y - b)) * s)) *
    F (y + s • w)

theorem normalSum_energy (w : Vec p) (hw : quad w ≠ 0) (b : ZMod p) (F : Vec p → ℂ) :
    (∑ a : (ZMod p)ˣ, ∑ y, ‖normalSum w b a F y‖ ^ 2) ≤
      p * (2 * (p * ∑ y, ‖F y‖ ^ 2) : ℝ) := by
  let H (a : ZMod p) := ∑ y, ‖normalSum w b a F y‖ ^ 2
  calc
    _ = ∑ a ∈ univ.image (fun a : (ZMod p)ˣ ↦ (a : ZMod p)), H a :=
        (sum_image Units.val_injective.injOn).symm
    _ ≤ ∑ a, H a :=
        sum_le_univ_sum_of_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
    _ ≤ ∑ y, (p : ℝ) * (2 * ∑ s : ZMod p, ‖F (y + s • w)‖ ^ 2) := by
        unfold H
        rw [sum_comm]
        exact sum_le_sum fun y _ ↦ quadratic_energy (quad w) (2 * (dotProduct w y - b))
          hw (fun s ↦ F (y + s • w))
    _ = _ := by
        simp only [← mul_sum]
        rw [sum_comm]
        have h (s : ZMod p) : (∑ y, ‖F (y + s • w)‖ ^ 2) = ∑ y, ‖F y‖ ^ 2 :=
          Equiv.sum_comp (Equiv.addRight (s • w)) (fun y ↦ ‖F y‖ ^ 2)
        simp only [h, sum_const, card_univ, ZMod.card, nsmul_eq_mul]

theorem quad_normal {w x : Vec p} {b : ZMod p} (hx : dotProduct w x = b)
    (y : Vec p) (s : ZMod p) :
    quad (x - (y + s • w)) =
      quad (x - y) + (quad w * s ^ 2 + (2 * (dotProduct w y - b)) * s) := by
  rw [← sub_sub, quad_sub, quad_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm _ w,
    dotProduct_sub, hx]
  ring

theorem chirp_normalSum {w x : Vec p} {b : ZMod p} (hx : dotProduct w x = b)
    (a : ZMod p) (F : Vec p → ℂ) :
    chirp a (normalSum w b a F) x = p * chirp a F x := by
  unfold chirp normalSum
  simp only [mul_sum]
  rw [sum_comm]
  have he (s : ZMod p) :
      (∑ y, stdAddChar (a * quad (x - y)) *
        (stdAddChar (a * (quad w * s ^ 2 + (2 * (dotProduct w y - b)) * s)) * F (y + s • w))) =
      chirp a F x := by
    refine Fintype.sum_equiv (Equiv.addRight (s • w)) _ _ (fun y ↦ ?_)
    rw [Equiv.coe_addRight, quad_normal hx, ← mul_assoc, ← AddChar.map_add_eq_mul, ← mul_add]
  simp only [he, sum_const, card_univ, ZMod.card, nsmul_eq_mul, chirp, mul_sum]

theorem V_eq_normalSum {w x : Vec p} {b : ZMod p} (hx : dotProduct w x = b)
    (r : ZMod p) (F : Vec p → ℂ) :
    V F x r = ((p : ℂ) ^ 4)⁻¹ * ∑ a : (ZMod p)ˣ,
      stdAddChar (r * (-(a : ZMod p))) * chirp a (normalSum w b a F) x := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [V_eq]
  simp only [chirp_normalSum hx, mul_left_comm (stdAddChar _) (p : ℂ), ← mul_sum]
  field_simp

theorem V_normal_bound {w x : Vec p} {b : ZMod p} (hx : dotProduct w x = b)
    (r : ZMod p) (F : Vec p → ℂ) :
    ‖V F x r‖ ^ 2 ≤ ((p : ℝ) ^ 4)⁻¹ ^ 2 *
      (p * ∑ a : (ZMod p)ˣ, ‖chirp a (normalSum w b a F) x‖ ^ 2) := by
  rw [V_eq_normalSum hx, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow]
  refine mul_le_mul_of_nonneg_left ((norm_sum_sq_le _ _).trans ?_) (sq_nonneg _)
  simp only [norm_mul, AddChar.norm_apply, one_mul, card_univ]
  exact mul_le_mul_of_nonneg_right (card_units_le p) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Formula (7.5). The function r may vanish on any subset of E. -/
theorem V_plane (hp : 2 < p) (w : Vec p) (hw : quad w ≠ 0) (b : ZMod p)
    (E : Finset (Vec p)) (hE : ∀ x ∈ E, dotProduct w x = b) (r : Vec p → ZMod p)
    (F : Vec p → ℂ) :
    (∑ x ∈ E, ‖V F x (r x)‖ ^ 2) ≤ 2 / (p : ℝ) * ∑ y, ‖F y‖ ^ 2 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  refine (sum_le_sum fun x hx ↦ V_normal_bound (hE x hx) (r x) F).trans ?_
  simp only [← mul_sum]
  rw [sum_comm]
  have h₁ (a : (ZMod p)ˣ) : (∑ x ∈ E, ‖chirp a (normalSum w b a F) x‖ ^ 2) ≤
      (p : ℝ) ^ 4 * ∑ y, ‖normalSum w b a F y‖ ^ 2 := by
    rw [← chirp_energy_prime hp a]
    exact sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have h₂ := sum_le_sum (s := univ) (fun a _ ↦ h₁ a)
  rw [← mul_sum] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (normalSum_energy w hw b F)
    (by positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg p))
    (sq_nonneg (((p : ℝ) ^ 4)⁻¹))).trans_eq ?_
  field_simp

end Odd4.Finite
