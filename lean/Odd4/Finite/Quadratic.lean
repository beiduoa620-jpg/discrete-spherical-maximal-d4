module

public import Odd4.Finite.Statement
public import Odd4.Finite.Energy
public import Odd4.Finite.Words
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Quadratic phases and their linear action on translation parameters

A symmetric coefficient array has a linear gradient G. The identity for
P(x)−P(x−v) is written at the midpoint, which removes its constant quadratic
correction from the action on the translation and frequency parameters.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset

variable {p : ℕ}

/-- Linear part of the gradient of the quadratic form, as a linear map. -/
def gradient (A : Fin 4 → Vec p) : Vec p →ₗ[ZMod p] Vec p where
  toFun v i := ∑ j, 2 * A i j * v j
  map_add' := by
    intro u v
    funext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' := by
    intro s v
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact Fintype.sum_congr _ _ fun j ↦ by ring

variable [Fact p.Prime]

theorem IsQuadratic.midpoint {P : Vec p → ZMod p} (hP : IsQuadratic P) (hp : 2 < p) :
    ∃ (G : Vec p →ₗ[ZMod p] Vec p) (l : Vec p), ∀ x v,
      P x - P (x - v) = dotProduct (G v) (x - (2 : ZMod p)⁻¹ • v) + dotProduct l v := by
  obtain ⟨A,l,c,hA,he⟩ := hP
  refine ⟨gradient A,l,fun x v ↦ ?_⟩
  have h₂ := two_ne_zero_zmod hp
  have hc : (∑ i, ∑ j, A i j * v i * x j) = ∑ i, ∑ j, A i j * v j * x i := by
    rw [sum_comm]
    refine Fintype.sum_congr _ _ fun i ↦ Fintype.sum_congr _ _ fun j ↦ ?_
    rw [hA j i]
  have hq : (∑ i, ∑ j, A i j * x i * x j) -
      (∑ i, ∑ j, A i j * (x - v) i * (x - v) j) =
      dotProduct (gradient A v) (x - (2 : ZMod p)⁻¹ • v) := by
    rw [← add_zero (dotProduct _ _), ← sub_eq_zero.mpr hc]
    simp only [dotProduct, gradient, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    refine Fintype.sum_congr _ _ fun i ↦ Fintype.sum_congr _ _ fun j ↦ ?_
    field_simp
    ring
  have hl : (∑ i, l i * x i) - (∑ i, l i * (x - v) i) = dotProduct l v := by
    rw [← show dotProduct l x = (∑ i, l i * x i) from rfl,
      ← show dotProduct l (x - v) = (∑ i, l i * (x - v) i) from rfl, dotProduct_sub, sub_sub_cancel]
  rw [he, he, ← hq, ← hl]
  abel

namespace Phase

/-- Translation, frequency, and the scalar phase. -/
abbrev Space (p : ℕ) := Vec p × Vec p × ZMod p
abbrev End (p : ℕ) := Module.End (ZMod p) (Space p)

/-- The infinitesimal shear contributed by multiplication by a character of P. -/
def N (G : Vec p →ₗ[ZMod p] Vec p) (l : Vec p) : End p where
  toFun z := (0, G z.1, dotProduct l z.1)
  map_add' := by
    intro u v
    simp only [Prod.fst_add, map_add, dotProduct_add, Prod.mk_add_mk, zero_add]
  map_smul' := by
    intro s z
    simp only [Prod.smul_fst, map_smul, dotProduct_smul, RingHom.id_apply, Prod.smul_mk, smul_zero]

/-- The spatial shear contributed by the unmodulated quadratic convolution. -/
def B (p : ℕ) [Fact p.Prime] : End p where
  toFun z := ((2 : ZMod p)⁻¹ • z.2.1, 0, 0)
  map_add' := by
    intro u v
    simp only [Prod.snd_add, Prod.fst_add, smul_add, Prod.mk_add_mk, zero_add]
  map_smul' := by
    intro s z
    simp only [Prod.smul_snd, Prod.smul_fst, RingHom.id_apply, Prod.smul_mk, smul_zero]
    rw [smul_comm]

theorem N_sq (G : Vec p →ₗ[ZMod p] Vec p) (l : Vec p) : N G l * N G l = 0 := by
  apply LinearMap.ext
  intro z
  change ((0 : Vec p), G 0, dotProduct l 0) = 0
  rw [map_zero, dotProduct_zero]
  rfl

theorem B_sq (p : ℕ) [Fact p.Prime] : B p * B p = 0 := by
  apply LinearMap.ext
  intro z
  change ((2 : ZMod p)⁻¹ • (0 : Vec p), (0 : Vec p), (0 : ZMod p)) = 0
  rw [smul_zero]
  rfl

theorem shear_N_apply (G : Vec p →ₗ[ZMod p] Vec p) (l : Vec p) (t : ZMod p) (z : Space p) :
    Word.shear (N G l) t z = (z.1, z.2.1 + t • G z.1, z.2.2 + t * dotProduct l z.1) := by
  change (z.1 + t • (0 : Vec p), z.2.1 + t • G z.1, z.2.2 + t * dotProduct l z.1) = _
  rw [smul_zero, add_zero]

theorem shear_B_apply (t : ZMod p) (z : Space p) :
    Word.shear (B p) t z = (z.1 + (t * (2 : ZMod p)⁻¹) • z.2.1, z.2.1, z.2.2) := by
  change (z.1 + t • (2 : ZMod p)⁻¹ • z.2.1, z.2.1 + t • (0 : Vec p), z.2.2 + t • (0 : ZMod p)) = _
  rw [smul_smul, smul_zero, smul_zero, add_zero, add_zero]

theorem dim_space (p : ℕ) [Fact p.Prime] : Module.finrank (ZMod p) (Space p) = 9 := by
  simp only [Space, Vec, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
    Module.finrank_self]

theorem dim_end (p : ℕ) [Fact p.Prime] : Module.finrank (ZMod p) (End p) = 81 := by
  change Module.finrank (ZMod p) (Space p →ₗ[ZMod p] Space p) = 81
  rw [Module.finrank_linearMap, dim_space]

/-- Any linear coordinates on the endomorphism space give the 81 entries used
in the counting theorem. -/
def code (p : ℕ) [Fact p.Prime] : End p ≃ₗ[ZMod p] (Fin 81 → ZMod p) :=
  (Module.finBasisOfFinrankEq _ _ (dim_end p)).equivFun

end Phase

end Odd4.Finite
