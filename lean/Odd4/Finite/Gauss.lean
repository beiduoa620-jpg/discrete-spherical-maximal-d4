module

public import Odd4.Finite.Energy
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Quadratic Gauss sums in dimension four over an odd prime field

A two-dimensional change of variables turns the sum of two squares into
its negative.  The fourth power is consequently the square of a product
of opposite Gauss sums.  This avoids any choice of square root.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset ZMod

theorem char_sum {I : Type*} {q : ℕ} [NeZero q] (S : Finset I) (f : I → ZMod q) :
    stdAddChar (∑ i ∈ S, f i) = ∏ i ∈ S, stdAddChar (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih => rw [sum_insert hx, prod_insert hx, AddChar.map_add_eq_mul, ih]

variable {p : ℕ} [Fact p.Prime]

/-- One-dimensional Gauss sum. -/
def gauss1 (a : ZMod p) : ℂ := ∑ x, stdAddChar (a * x ^ 2)

theorem gauss1_mul_neg (hp : 2 < p) (a : ZMod p) (ha : a ≠ 0) :
    gauss1 a * gauss1 (-a) = p := by
  have h2 := two_ne_zero_zmod hp
  calc
    _ = ∑ y : ZMod p, ∑ s : ZMod p, stdAddChar (a * s ^ 2) * stdAddChar (y * (2 * a * s)) := by
        unfold gauss1
        rw [mul_sum]
        refine Fintype.sum_congr _ _ fun y ↦ ?_
        rw [sum_mul, ← Equiv.sum_comp (Equiv.addRight y)]
        refine Fintype.sum_congr _ _ fun s ↦ ?_
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        apply congrArg stdAddChar
        change a * (s + y) ^ 2 + -a * y ^ 2 = _
        ring
    _ = _ := by
        rw [sum_comm]
        simp only [← mul_sum, sum_char, mul_eq_zero, h2, ha, false_or, mul_ite, mul_zero]
        simp

/-- A change of variables whose multiplier on the binary form is -1. -/
def negatingPair (u v : ZMod p) (huv : u ^ 2 + v ^ 2 = -1) :
    Equiv.Perm (ZMod p × ZMod p) where
  toFun z := (u * z.1 - v * z.2, v * z.1 + u * z.2)
  invFun z := (-u * z.1 - v * z.2, v * z.1 - u * z.2)
  left_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> dsimp
    · linear_combination -x * huv
    · linear_combination -y * huv
  right_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> dsimp
    · linear_combination -x * huv
    · linear_combination -y * huv

theorem gauss1_sq_neg (a : ZMod p) : gauss1 (-a) ^ 2 = gauss1 a ^ 2 := by
  obtain ⟨u, v, huv⟩ := ZMod.sq_add_sq p (-1)
  have h (b : ZMod p) : gauss1 b ^ 2 =
      ∑ z : ZMod p × ZMod p, stdAddChar (b * (z.1 ^ 2 + z.2 ^ 2)) := by
    rw [gauss1, sq, Fintype.sum_prod_type, sum_mul]
    simp only [mul_sum, mul_add, AddChar.map_add_eq_mul]
  rw [h, h]
  refine Fintype.sum_equiv (negatingPair u v huv) _ _ fun z ↦ ?_
  apply congrArg stdAddChar
  change -a * (z.1 ^ 2 + z.2 ^ 2) = a * ((u * z.1 - v * z.2) ^ 2 + (v * z.1 + u * z.2) ^ 2)
  linear_combination -a * (z.1 ^ 2 + z.2 ^ 2) * huv

theorem gauss1_fourth (hp : 2 < p) (a : ZMod p) (ha : a ≠ 0) :
    gauss1 a ^ 4 = (p : ℂ) ^ 2 := by
  rw [← gauss1_mul_neg hp a ha, mul_pow, gauss1_sq_neg]
  ring

theorem gauss4 (hp : 2 < p) (a : ZMod p) (ha : a ≠ 0) :
    (∑ x : Vec p, stdAddChar (a * quad x)) = (p : ℂ) ^ 2 := by
  calc
    _ = ∏ _ : Fin 4, gauss1 a := by
        unfold gauss1
        rw [Fintype.prod_sum (κ := fun _ : Fin 4 ↦ ZMod p)]
        simp only [quad, mul_sum, char_sum]
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, gauss1_fourth hp a ha]

/-- Completion of the square, with the sign convention of dft4. -/
theorem gauss4_freq (hp : 2 < p) (a : ZMod p) (ha : a ≠ 0) (ξ : Vec p) :
    (∑ x : Vec p, stdAddChar (dotProduct x ξ) * stdAddChar (a * quad x)) =
      stdAddChar (-quad ξ / (4 * a)) * (p : ℂ) ^ 2 := by
  have h2 := two_ne_zero_zmod hp
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  rw [← gauss4 hp a ha, mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight ((2 * a)⁻¹ • ξ)) _ _ fun x ↦ ?_
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  apply congrArg stdAddChar
  change dotProduct x ξ + a * quad x = -quad ξ / (4 * a) + a * quad (x + (2 * a)⁻¹ • ξ)
  rw [quad_add, quad_smul, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

end Odd4.Finite
