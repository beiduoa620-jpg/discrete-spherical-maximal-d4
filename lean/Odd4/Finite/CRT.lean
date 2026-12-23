module

public import Odd4.Finite.Kernel

/-!
# Chinese remaindering of the finite operator

The additive character on a product modulus factors after multiplying the two
unit parameters by the opposite moduli.  We make that permutation explicit,
then separate the two convolution sums.  The two orders of application are
kept distinct for the hyperplane and polynomial restrictions.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset ZMod

variable {q d L : ℕ}

/-- Reduce the four coordinates.  The divisibility condition is needed only in
theorems asserting compatibility with ring operations. -/
def red (d : ℕ) (x : Vec q) : Vec d := fun i ↦ ZMod.cast (x i)

theorem red_sub (h : d ∣ q) (x y : Vec q) : red d (x - y) = red d x - red d y := by
  funext i
  exact ZMod.cast_sub h (x i) (y i)

theorem cast_quad (h : d ∣ q) (x : Vec q) :
    (ZMod.cast (quad x) : ZMod d) = quad (red d x) := by
  rw [← ZMod.castHom_apply (h := h)]
  simp only [quad, map_sum, map_pow, ZMod.castHom_apply, red]

theorem crt_apply (h : d.Coprime L) (t : ZMod (d * L)) :
    ZMod.chineseRemainder h t = (ZMod.cast t, ZMod.cast t) := by
  change (ZMod.cast t : ZMod d × ZMod L) = _
  ext <;> simp only [Prod.fst_zmod_cast, Prod.snd_zmod_cast]

/-- Coordinatewise Chinese remainder equivalence. -/
def crtVec (h : d.Coprime L) : Vec (d * L) ≃ Vec d × Vec L :=
  (Equiv.piCongrRight fun _ : Fin 4 ↦ (ZMod.chineseRemainder h).toEquiv).trans
    (Equiv.arrowProdEquivProdArrow _ (fun _ ↦ ZMod d) (fun _ ↦ ZMod L))

@[simp] theorem crtVec_apply (h : d.Coprime L) (x : Vec (d * L)) :
    crtVec h x = (red d x, red L x) := by
  apply Prod.ext
  · funext i
    exact congrArg Prod.fst (crt_apply h (x i))
  · funext i
    exact congrArg Prod.snd (crt_apply h (x i))

@[simp] theorem red_crtVec_left (h : d.Coprime L) (x : Vec d) (y : Vec L) :
    red d ((crtVec h).symm (x, y)) = x := by
  simpa only [crtVec_apply] using congrArg Prod.fst ((crtVec h).apply_symm_apply (x, y))

@[simp] theorem red_crtVec_right (h : d.Coprime L) (x : Vec d) (y : Vec L) :
    red L ((crtVec h).symm (x, y)) = y := by
  simpa only [crtVec_apply] using congrArg Prod.snd ((crtVec h).apply_symm_apply (x, y))

theorem crt_units_char (h : d.Coprime L) [NeZero d] [NeZero L] (u : ZMod d) (v : ZMod L) :
    stdAddChar ((ZMod.chineseRemainder h).symm (u * L, v * d)) =
      stdAddChar u * stdAddChar v := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have he : (ZMod.chineseRemainder h).symm (u * L, v * d) =
      ((u.val * L + v.val * d : ℕ) : ZMod (d * L)) := by
    apply (ZMod.chineseRemainder h).injective
    rw [RingEquiv.apply_symm_apply, map_natCast]
    ext <;> simp [Nat.cast_add, Nat.cast_mul]
  have hz {n : ℕ} [NeZero n] (a : ℕ) : stdAddChar (a : ZMod n) =
      Complex.exp (2 * Real.pi * Complex.I * a / n) := by
    simpa only [Int.cast_natCast] using ZMod.stdAddChar_coe (N := n) (a : ℤ)
  rw [he, hz]
  have hu := hz (n := d) u.val
  have hv := hz (n := L) v.val
  rw [ZMod.natCast_zmod_val] at hu hv
  rw [hu, hv, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  field_simp

/-- The parameters corresponding to a/d + b/L, as units modulo dL. -/
def crtUnits (h : d.Coprime L) : (ZMod d)ˣ × (ZMod L)ˣ ≃ (ZMod (d * L))ˣ :=
  (Equiv.prodCongr (Equiv.mulRight (ZMod.unitOfCoprime L h.symm))
    (Equiv.mulRight (ZMod.unitOfCoprime d h))).trans
    (MulEquiv.prodUnits.symm.toEquiv.trans
      (Units.mapEquiv (ZMod.chineseRemainder h).symm.toMulEquiv).toEquiv)

theorem crtUnits_coe (h : d.Coprime L) (a : (ZMod d)ˣ) (b : (ZMod L)ˣ) :
    (crtUnits h (a, b) : ZMod (d * L)) =
      (ZMod.chineseRemainder h).symm ((a : ZMod d) * L, (b : ZMod L) * d) := rfl

variable [NeZero d] [NeZero L]

theorem ram_crt (h : d.Coprime L) (t : ZMod (d * L)) :
    ram t = ram (ZMod.cast t : ZMod d) * ram (ZMod.cast t : ZMod L) := by
  unfold ram
  rw [← Equiv.sum_comp (crtUnits h), Fintype.sum_prod_type, sum_mul]
  refine Fintype.sum_congr _ _ fun a ↦ ?_
  rw [mul_sum]
  refine Fintype.sum_congr _ _ fun b ↦ ?_
  rw [crtUnits_coe, ← crt_units_char h]
  apply congrArg stdAddChar
  apply (ZMod.chineseRemainder h).injective
  rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, crt_apply]
  change ((a : ZMod d) * L * ZMod.cast t, (b : ZMod L) * d * ZMod.cast t) = _
  exact Prod.ext (mul_right_comm _ _ _) (mul_right_comm _ _ _)

/-- View F as a two-variable function in the Chinese remainder coordinates. -/
def splitInput (h : d.Coprime L) (F : Vec (d * L) → ℂ) (u : Vec d) (v : Vec L) : ℂ :=
  F ((crtVec h).symm (u, v))

theorem splitInput_energy (h : d.Coprime L) (F : Vec (d * L) → ℂ) :
    (∑ u, ∑ v, ‖splitInput h F u v‖ ^ 2) = ∑ y, ‖F y‖ ^ 2 := by
  rw [← Equiv.sum_comp (crtVec h).symm (fun y ↦ ‖F y‖ ^ 2), Fintype.sum_prod_type]
  rfl

theorem V_crt_sum (h : d.Coprime L) (F : Vec (d * L) → ℂ)
    (x : Vec (d * L)) (r : ZMod (d * L)) :
    V F x r = ((d : ℂ) ^ 3)⁻¹ * ((L : ℂ) ^ 3)⁻¹ *
      ∑ u, ∑ v, ram (quad (red d x - u) - ZMod.cast r) *
        ram (quad (red L x - v) - ZMod.cast r) * splitInput h F u v := by
  rw [V, Nat.cast_mul, mul_pow, mul_inv, ← Equiv.sum_comp (crtVec h).symm,
    Fintype.sum_prod_type]
  refine congrArg (((d : ℂ) ^ 3)⁻¹ * ((L : ℂ) ^ 3)⁻¹ * ·) ?_
  have hd : d ∣ d * L := dvd_mul_right _ _
  have hL : L ∣ d * L := dvd_mul_left _ _
  simp only [ram_crt h, ZMod.cast_sub hd, ZMod.cast_sub hL, cast_quad hd, cast_quad hL,
    red_sub hd, red_sub hL, red_crtVec_left, red_crtVec_right, splitInput]

/-- Formula (6.3), applying the L-coordinate first. -/
theorem V_crt (h : d.Coprime L) (F : Vec (d * L) → ℂ)
    (x : Vec (d * L)) (r : ZMod (d * L)) :
    V F x r =
      V (fun u ↦ V (splitInput h F u) (red L x) (ZMod.cast r)) (red d x) (ZMod.cast r) := by
  rw [V_crt_sum h]
  simp only [V, mul_sum]
  refine Fintype.sum_congr _ _ fun u ↦ Fintype.sum_congr _ _ fun v ↦ ?_
  ring

/-- Formula (6.3), applying the d-coordinate first. -/
theorem V_crt_rev (h : d.Coprime L) (F : Vec (d * L) → ℂ)
    (x : Vec (d * L)) (r : ZMod (d * L)) :
    V F x r =
      V (fun v ↦ V (fun u ↦ splitInput h F u v) (red d x) (ZMod.cast r))
        (red L x) (ZMod.cast r) := by
  rw [V_crt_sum h, sum_comm]
  simp only [V, mul_sum]
  refine Fintype.sum_congr _ _ fun v ↦ Fintype.sum_congr _ _ fun u ↦ ?_
  ring

end Odd4.Finite
