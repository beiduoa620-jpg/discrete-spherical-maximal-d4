module

public import Odd4.Low.Coefficients
import Mathlib.Tactic.FieldSimp

/-!
# Splitting a rational frequency at coprime factors

For `a : ZMod u` and `b : ZMod w` the numerator of `a/u + b/w` is
`w * a + u * b`. The factors `w` and `u` also occur in the bijection on
the units that index the quadratic phase.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset ZMod Odd4.Finite

theorem std_nat {q : ℕ} [NeZero q] (n : ℕ) :
    stdAddChar (n : ZMod q) = Complex.exp (2 * Real.pi * Complex.I * n / q) := by
  rw [stdAddChar_apply, toCircle_natCast]

/-- Cancelling the same integer from the numerator and denominator of a character. -/
theorem std_scale {q m d : ℕ} [NeZero q] [NeZero m] [NeZero d] (he : q = m * d)
    (x : ZMod q) :
    stdAddChar ((d : ZMod q) * x) =
      stdAddChar (ZMod.castHom (show m ∣ q from ⟨d, he⟩) (ZMod m) x) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, map_natCast (castHom (show m ∣ q from ⟨d, he⟩) (ZMod m)), std_nat, std_nat]
  congr 1
  rw [show (q : ℂ) = (m : ℂ) * d by exact_mod_cast he, Nat.cast_mul]
  field_simp

variable {u w : ℕ} [NeZero u] [NeZero w]

/-- Numerator of `x/u + y/w` at the common denominator `u*w`. -/
def joinNum (x : ZMod u) (y : ZMod w) : ZMod (u * w) :=
  w * (x.val : ZMod (u * w)) + u * (y.val : ZMod (u * w))

def joinVec (b : Vec u) (c : Vec w) : Vec (u * w) :=
  fun i => joinNum (b i) (c i)

theorem crt_fst (h : u.Coprime w) (z : ZMod (u * w)) :
    (chineseRemainder h z).1 = castHom (dvd_mul_right u w) (ZMod u) z := by
  rw [← natCast_zmod_val z, map_natCast, map_natCast]
  rfl

theorem crt_snd (h : u.Coprime w) (z : ZMod (u * w)) :
    (chineseRemainder h z).2 = castHom (dvd_mul_left w u) (ZMod w) z := by
  rw [← natCast_zmod_val z, map_natCast, map_natCast]
  rfl

theorem std_join_mul (h : u.Coprime w) (x : ZMod u) (y : ZMod w) (z : ZMod (u * w)) :
    stdAddChar (joinNum x y * z) =
      stdAddChar (x * (chineseRemainder h z).1) * stdAddChar (y * (chineseRemainder h z).2) := by
  rw [joinNum, add_mul, mul_assoc, mul_assoc, AddChar.map_add_eq_mul,
    std_scale (m := u) rfl, std_scale (Nat.mul_comm u w), crt_fst, crt_snd]
  simp only [map_mul, map_natCast, natCast_zmod_val]

/-- CRT for the numerators of reduced fractions. -/
def unitJoin (h : u.Coprime w) : (ZMod u)ˣ × (ZMod w)ˣ ≃ (ZMod (u * w))ˣ :=
  (Equiv.prodCongr (Equiv.mulLeft (unitOfCoprime w h.symm))
    (Equiv.mulLeft (unitOfCoprime u h))).trans
    (MulEquiv.prodUnits.symm.toEquiv.trans
      (Units.mapEquiv (chineseRemainder h).toMulEquiv).symm.toEquiv)

theorem unitJoin_val (h : u.Coprime w) (x : (ZMod u)ˣ) (y : (ZMod w)ˣ) :
    (unitJoin h (x, y) : ZMod (u * w)) = joinNum (x : ZMod u) (y : ZMod w) := by
  apply (chineseRemainder h).injective
  change chineseRemainder h ((chineseRemainder h).symm
    ((unitOfCoprime w h.symm : ZMod u) * (x : ZMod u),
      (unitOfCoprime u h : ZMod w) * (y : ZMod w))) = _
  rw [RingEquiv.apply_symm_apply, coe_unitOfCoprime, coe_unitOfCoprime]
  simp only [joinNum, map_add, map_mul, map_natCast]
  apply Prod.ext
  · simp
  · simp

theorem g_join (h : u.Coprime w) (a : (ZMod u)ˣ) (a' : (ZMod w)ˣ)
    (b : ZMod u) (c : ZMod w) :
    g (unitJoin h (a, a')) (joinNum b c) = g a b * g a' c := by
  unfold g
  rw [sum_mul_sum, ← Fintype.sum_prod_type' (fun x y =>
    stdAddChar ((a : ZMod u) * x ^ 2 - b * x) *
      stdAddChar ((a' : ZMod w) * y ^ 2 - c * y))]
  refine Fintype.sum_equiv (chineseRemainder h).toEquiv _ _ fun z => ?_
  simp only [unitJoin_val, AddChar.map_sub_eq_div, std_join_mul h, map_pow]
  rw [div_mul_div_comm]
  rfl

theorem G_join (h : u.Coprime w) (a : (ZMod u)ˣ) (a' : (ZMod w)ˣ)
    (b : Vec u) (c : Vec w) :
    G (unitJoin h (a, a')) (joinVec b c) = G a b * G a' c := by
  simp only [G_eq_prod, joinVec, g_join h, prod_mul_distrib, Nat.cast_mul, mul_pow, mul_inv]
  ring

/-- The coefficient of a sum of two rational frequencies factors when
their denominators are coprime. -/
theorem C_join (h : u.Coprime w) (n : ZMod (u * w)) (b : Vec u) (c : Vec w) :
    C n (joinVec b c) =
      C (chineseRemainder h n).1 b * C (chineseRemainder h n).2 c := by
  unfold C
  rw [sum_mul_sum, ← Fintype.sum_prod_type' (fun (a : (ZMod u)ˣ) (a' : (ZMod w)ˣ) =>
    stdAddChar ((chineseRemainder h n).1 * -(a : ZMod u)) * G a b *
      (stdAddChar ((chineseRemainder h n).2 * -(a' : ZMod w)) * G a' c))]
  symm
  refine Fintype.sum_equiv (unitJoin h) _ _ ?_
  rintro ⟨a, a'⟩
  rw [G_join, unitJoin_val]
  simp only [mul_neg, AddChar.map_neg_eq_conj]
  rw [mul_comm n, std_join_mul h, map_mul (starRingEnd ℂ),
    mul_comm _ (a : ZMod u), mul_comm _ (a' : ZMod w)]
  ring

theorem C_join_nat (h : u.Coprime w) (n : ℕ) (b : Vec u) (c : Vec w) :
    C (n : ZMod (u * w)) (joinVec b c) = C (n : ZMod u) b * C (n : ZMod w) c := by
  rw [C_join h, map_natCast]
  rfl

end Odd4.Low
