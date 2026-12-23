module

public import Odd4.Finite.Prime
public import Odd4.Finite.Tensor

/-!
# The graph and the modulations in Chinese remainder coordinates

The graph kernel factors by the Ramanujan sum identity. The additive characters
factor after a bijective change of the modulation parameter, independent of the
input point.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset ZMod

section Reduction

variable {p d q : ℕ} [NeZero q]

theorem cast_twice (hp : p ∣ d) (hd : d ∣ q) (z : ZMod q) :
    (ZMod.cast (ZMod.cast z : ZMod d) : ZMod p) = ZMod.cast z := by
  rw [← ZMod.natCast_zmod_val z, ZMod.cast_natCast hd, ZMod.cast_natCast hp,
    ZMod.cast_natCast (hp.trans hd)]

theorem red_twice (hp : p ∣ d) (hd : d ∣ q) (z : Vec q) :
    red p (red d z) = red p z := by
  funext i
  exact cast_twice hp hd (z i)

end Reduction

variable {d L : ℕ}

def join (h : d.Coprime L) (P : Vec d → ZMod d) (Q : Vec L → ZMod L)
    (x : Vec (d*L)) : ZMod (d*L) :=
  (ZMod.chineseRemainder h).symm (P (red d x), Q (red L x))

theorem cast_join_left (h : d.Coprime L) (P : Vec d → ZMod d) (Q : Vec L → ZMod L) (x : Vec (d*L)) :
    (ZMod.cast (join h P Q x) : ZMod d) = P (red d x) := by
  have he := (ZMod.chineseRemainder h).apply_symm_apply (P (red d x), Q (red L x))
  rw [crt_apply] at he
  exact congrArg Prod.fst he

theorem cast_join_right (h : d.Coprime L) (P : Vec d → ZMod d) (Q : Vec L → ZMod L) (x : Vec (d*L)) :
    (ZMod.cast (join h P Q x) : ZMod L) = Q (red L x) := by
  have he := (ZMod.chineseRemainder h).apply_symm_apply (P (red d x), Q (red L x))
  rw [crt_apply] at he
  exact congrArg Prod.snd he

def scaleUnit {R : Type} [Monoid R] (u : Rˣ) : Equiv.Perm R where
  toFun x := x * (u : R)
  invFun x := x * (u⁻¹ : Rˣ)
  left_inv x := by simp only [mul_assoc, Units.mul_inv, mul_one]
  right_inv x := by simp only [mul_assoc, Units.inv_mul, mul_one]

/-- Parameter for the character t/d + s/L. -/
def joinParam (h : d.Coprime L) : ZMod d × ZMod L ≃ ZMod (d*L) :=
  (Equiv.prodCongr (scaleUnit (ZMod.unitOfCoprime L h.symm))
    (scaleUnit (ZMod.unitOfCoprime d h))).trans (ZMod.chineseRemainder h).symm.toEquiv

variable [NeZero d] [NeZero L]

theorem join_char (h : d.Coprime L) (a : ZMod d) (b : ZMod L) (z : ZMod (d*L)) :
    stdAddChar (joinParam h (a,b) * z) =
      stdAddChar (a * ZMod.cast z) * stdAddChar (b * ZMod.cast z) := by
  rw [← crt_units_char h]
  apply congrArg stdAddChar
  change (ZMod.chineseRemainder h).symm (a * L,b * d) * z = _
  apply (ZMod.chineseRemainder h).injective
  rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, crt_apply]
  exact Prod.ext (mul_right_comm _ _ _) (mul_right_comm _ _ _)

theorem graph_join (h : d.Coprime L) (P : Vec d → ZMod d) (Q : Vec L → ZMod L) :
    graph (join h P Q) = tensor (crtVec h) (graph P) (graph Q) := by
  have hd : d ∣ d * L := dvd_mul_right _ _
  have hL : L ∣ d * L := dvd_mul_left _ _
  ext x y
  simp only [tensor_apply, graph, Matrix.of_apply, ram_crt h, crtVec_apply,
    ZMod.cast_sub hd, ZMod.cast_sub hL, cast_quad hd, cast_quad hL, red_sub hd,
    red_sub hL, cast_join_left, cast_join_right, Nat.cast_mul, mul_pow, mul_inv]
  ring

theorem modulation_join (h : d.Coprime L) (P : Vec d → ZMod d) (Q : Vec L → ZMod L)
    (z : ZMod d × ZMod L) :
    modulation (join h P Q) (joinParam h z) =
      tensor (crtVec h) (modulation P z.1) (modulation Q z.2) := by
  obtain ⟨a,b⟩ := z
  ext x y
  simp only [tensor_apply, modulation, Matrix.diagonal_apply, join_char h, cast_join_left,
    cast_join_right]
  by_cases hxy : x = y
  · subst y
    simp only [ite_true, crtVec_apply]
  · rw [ite_eq_right hxy]
    by_cases h₁ : (crtVec h x).1 = (crtVec h y).1
    · have h₂ : (crtVec h x).2 ≠ (crtVec h y).2 :=
        fun he ↦ hxy ((crtVec h).injective (Prod.ext h₁ he))
      rw [ite_eq_right h₂, mul_zero]
    · rw [ite_eq_right h₁, zero_mul]

theorem dominate_join (h : d.Coprime L) (P : Vec d → ZMod d) (Q : Vec L → ZMod L)
    (k : ℕ) {C D : ℝ} (hC : 0 ≤ C)
    (hP : Dominated ((star (graph P) * graph P)^k) (modulation P) C)
    (hQ : Dominated ((star (graph Q) * graph Q)^k) (modulation Q) D) :
    Dominated ((star (graph (join h P Q)) * graph (join h P Q))^k)
      (modulation (join h P Q)) (C * D) := by
  rw [graph_join, tensor_star, tensor_mul, tensor_pow]
  exact (Dominated.product (crtVec h) hP hQ hC).reparam (joinParam h)
    (modulation_join h P Q)

end Odd4.Finite
