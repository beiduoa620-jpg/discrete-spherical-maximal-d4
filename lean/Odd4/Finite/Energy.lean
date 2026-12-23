module

public import Odd4.Finite.Fourier

/-!
# Energy with all squared radii retained

After Plancherel in the radius variable we only have to estimate the energy of
each quadratic convolution.  Completing the phase reduces this to a Fourier
transform followed by multiplication of the frequency by a unit and by two.
Doubling has multiplicity at most two in each coordinate, even at even moduli.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset ZMod

variable {q : ℕ} [NeZero q]

theorem chirp_dft (a : ZMod q) (F : Vec q → ℂ) (x : Vec q) :
    chirp a F x = stdAddChar (a * quad x) *
      dft4 (fun y ↦ stdAddChar (a * quad y) * F y) ((-2 * a) • x) := by
  simp only [chirp, dft4, mul_sum]
  refine Fintype.sum_congr _ _ fun y ↦ ?_
  simp only [dotProduct_smul, smul_eq_mul, dotProduct_comm y x, ← mul_assoc,
    ← AddChar.map_add_eq_mul, quad_sub]
  rw [show a * (quad x + quad y - 2 * dotProduct x y) =
      a * quad x + (-2 * a * dotProduct x y + a * quad y) by ring]

theorem chirp_energy_eq (a : ZMod q) (F : Vec q → ℂ) :
    (∑ x, ‖chirp a F x‖ ^ 2) =
      ∑ x, ‖dft4 (fun y ↦ stdAddChar (a * quad y) * F y) ((-2 * a) • x)‖ ^ 2 := by
  simp only [chirp_dft, norm_mul, AddChar.norm_apply, one_mul]

/-- The carry from adding a residue to itself. -/
def carry (x : ZMod q) : Bool := decide (x.val + x.val < q)

theorem eq_of_double_of_carry {x y : ZMod q} (h : x + x = y + y) (hc : carry x = carry y) :
    x = y := by
  apply ZMod.val_injective
  have hv := congrArg ZMod.val h
  rw [ZMod.val_add, ZMod.val_add] at hv
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  simp only [carry, decide_eq_decide] at hc
  by_cases h₁ : x.val + x.val < q
  · rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt (hc.mp h₁)] at hv
    omega
  · have h₂ : ¬y.val + y.val < q := mt hc.mpr h₁
    rw [Nat.mod_eq_sub_mod (le_of_not_gt h₁),
      Nat.mod_eq_sub_mod (le_of_not_gt h₂),
      Nat.mod_eq_of_lt (show x.val + x.val - q < q by omega),
      Nat.mod_eq_of_lt (show y.val + y.val - q < q by omega)] at hv
    omega

theorem frequency_inj (a : (ZMod q)ˣ) :
    Function.Injective (fun x : Vec q ↦
      (((-2 * (a : ZMod q)) • x : Vec q), fun i ↦ carry (x i))) := by
  intro x y h
  funext i
  apply eq_of_double_of_carry _ (congrFun (Prod.mk.inj h).2 i)
  have hi := congrFun (Prod.mk.inj h).1 i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  apply (a.mul_right_inj).mp
  apply neg_injective
  convert hi using 1 <;> ring

theorem chirp_energy (a : (ZMod q)ˣ) (F : Vec q → ℂ) :
    (∑ x, ‖chirp a F x‖ ^ 2) ≤ 16 * ((q : ℝ) ^ 4 * ∑ y, ‖F y‖ ^ 2) := by
  rw [chirp_energy_eq]
  refine (sum_comp_le _ _ (frequency_inj a)
    (fun x ↦ ‖dft4 (fun y ↦ stdAddChar ((a : ZMod q) * quad y) * F y) x‖ ^ 2)
    (fun _ ↦ sq_nonneg _)).trans_eq ?_
  rw [dft4_energy]
  simp only [norm_mul, AddChar.norm_apply, one_mul, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  norm_num

omit [NeZero q] in
theorem two_ne_zero_zmod (hq : 2 < q) : (2 : ZMod q) ≠ 0 := by
  have h := mt (CharP.cast_eq_zero_iff (ZMod q) q 2).mp (Nat.not_dvd_of_pos_of_lt (by decide) hq)
  simpa only [Nat.cast_ofNat] using h

theorem chirp_energy_prime {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (a : (ZMod p)ˣ) (F : Vec p → ℂ) :
    (∑ x, ‖chirp a F x‖ ^ 2) = (p : ℝ) ^ 4 * ∑ y, ‖F y‖ ^ 2 := by
  rw [chirp_energy_eq]
  have ha : -2 * (a : ZMod p) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (two_ne_zero_zmod hp)) a.ne_zero
  let g := fun y ↦ stdAddChar ((a : ZMod p) * quad y) * F y
  refine (Equiv.sum_comp (Equiv.smulRight ha : Vec p ≃ Vec p)
    (fun x ↦ ‖dft4 g x‖ ^ 2)).trans ?_
  rw [dft4_energy]
  simp only [g, norm_mul, AddChar.norm_apply, one_mul]

theorem V_energy_eq (F : Vec q → ℂ) :
    (∑ x, ∑ r, ‖V F x r‖ ^ 2) =
      ((q : ℝ) ^ 3)⁻¹ ^ 2 * (q * ∑ a : (ZMod q)ˣ, ∑ x, ‖chirp a F x‖ ^ 2) := by
  have hinj : Function.Injective (fun a : (ZMod q)ˣ ↦ -(a : ZMod q)) :=
    fun _ _ h ↦ Units.ext (neg_injective h)
  simp only [V_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow, ← mul_sum,
    char_energy _ hinj]
  rw [sum_comm]

theorem card_units_le (q : ℕ) [NeZero q] : (Fintype.card (ZMod q)ˣ : ℝ) ≤ q := by
  rw [ZMod.card_units_eq_totient]
  exact_mod_cast Nat.totient_le q

/-- Equation (6.2), squared. The proof includes the singleton modulus. -/
theorem V_energy (F : Vec q → ℂ) :
    (∑ x, ∑ r, ‖V F x r‖ ^ 2) ≤ 16 * ∑ y, ‖F y‖ ^ 2 := by
  rw [V_energy_eq]
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have ha : (∑ a : (ZMod q)ˣ, ∑ x, ‖chirp a F x‖ ^ 2) ≤
      q * (16 * ((q : ℝ) ^ 4 * ∑ y, ‖F y‖ ^ 2)) := by
    refine (sum_le_sum fun a _ ↦ chirp_energy a F).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_units_le q) (by positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg q))
    (sq_nonneg (((q : ℝ) ^ 3)⁻¹))).trans_eq ?_
  field_simp

/-- Retaining an arbitrary subset of centres and one radius per centre. -/
theorem V_select (E : Finset (Vec q)) (r : Vec q → ZMod q) (F : Vec q → ℂ) :
    (∑ x ∈ E, ‖V F x (r x)‖ ^ 2) ≤ 16 * ∑ y, ‖F y‖ ^ 2 := by
  refine le_trans ?_ (V_energy F)
  refine (sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg ‖V F x (r x)‖).trans ?_
  exact sum_le_sum fun x _ ↦ single_le_sum (f := fun s ↦ ‖V F x s‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ _)

end Odd4.Finite
