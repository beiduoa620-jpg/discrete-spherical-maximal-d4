module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic.Ring

/-!
# The finite spherical operator

All energies are taken with respect to counting measure.  In particular, the factor
in front of the sum in (6.1) is exactly the reciprocal of the cube of the modulus.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset ZMod
open scoped ComplexConjugate

/-- Spatial points modulo a positive integer. -/
abbrev Vec (q : ℕ) := Fin 4 → ZMod q

variable {q : ℕ}

/-- Sum of the four coordinate squares. -/
def quad (v : Vec q) : ZMod q := ∑ i, v i ^ 2

theorem quad_eq_dot (v : Vec q) : quad v = dotProduct v v := by
  simp only [quad, dotProduct, sq]

theorem quad_sub (x y : Vec q) :
    quad (x - y) = quad x + quad y - 2 * dotProduct x y := by
  simp only [quad_eq_dot, sub_dotProduct, dotProduct_sub, dotProduct_comm y x]
  ring

theorem quad_add (x y : Vec q) :
    quad (x + y) = quad x + quad y + 2 * dotProduct x y := by
  simp only [quad_eq_dot, add_dotProduct, dotProduct_add, dotProduct_comm y x]
  ring

theorem quad_smul (s : ZMod q) (x : Vec q) : quad (s • x) = s ^ 2 * quad x := by
  simp only [quad_eq_dot, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

variable [NeZero q]

@[simp] theorem card_vec (q : ℕ) [NeZero q] : Fintype.card (Vec q) = q ^ 4 := by
  simp only [Vec, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Ramanujan sum at a residue. -/
def ram (t : ZMod q) : ℂ :=
  ∑ a : (ZMod q)ˣ, stdAddChar ((a : ZMod q) * t)

/-- Formula (6.1), with all squared radii retained. -/
def V (F : Vec q → ℂ) (x : Vec q) (r : ZMod q) : ℂ :=
  ((q : ℂ) ^ 3)⁻¹ * ∑ y, ram (quad (x - y) - r) * F y

/-- The summand for one unit, without the ramification factor or radius modulation. -/
def chirp (a : ZMod q) (F : Vec q → ℂ) (x : Vec q) : ℂ :=
  ∑ y, stdAddChar (a * quad (x - y)) * F y

theorem V_eq (F : Vec q → ℂ) (x : Vec q) (r : ZMod q) :
    V F x r = ((q : ℂ) ^ 3)⁻¹ *
      ∑ a : (ZMod q)ˣ, stdAddChar (r * (-(a : ZMod q))) * chirp a F x := by
  unfold V
  refine congrArg (((q : ℂ) ^ 3)⁻¹ * ·) ?_
  simp only [ram, chirp, sum_mul, mul_sum]
  rw [sum_comm]
  apply Fintype.sum_congr
  intro a
  apply Fintype.sum_congr
  intro y
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  rw [show r * (-(a : ZMod q)) + a * quad (x - y) = a * (quad (x - y) - r) by ring]

end Odd4.Finite
