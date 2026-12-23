module

public import Odd4.Finite.Weyl

/-!
# The two elementary phase operators

We verify unitarity and covariance directly on the kernels. This keeps the
finite-field argument independent of the choice of signs in a Fourier
transform, and includes constant and linear polynomials.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset ZMod
open scoped Matrix ComplexConjugate

section Kernel

variable {q : ℕ} [NeZero q]

/-- Matrix of the operator restricted to a graph. -/
def graph (P : Vec q → ZMod q) : Op (Vec q) :=
  Matrix.of fun x y ↦ ((q : ℂ) ^ 3)⁻¹ * ram (quad (x - y) - P x)

theorem graph_mulVec (P : Vec q → ZMod q) (F : Vec q → ℂ) (x : Vec q) :
    (graph P *ᵥ F) x = V F x (P x) := by
  simp only [Matrix.mulVec, dotProduct, graph, Matrix.of_apply, V, mul_sum, mul_assoc]

/-- Multiplication by the character y ↦ e_q(t P(y)). -/
def modulation (P : Vec q → ZMod q) (t : ZMod q) : Op (Vec q) :=
  Matrix.diagonal fun y ↦ stdAddChar (t * P y)

@[simp] theorem modulation_zero (P : Vec q → ZMod q) : modulation P 0 = 1 := by
  simp [modulation]

theorem modulation_star (P : Vec q → ZMod q) (t : ZMod q) :
    star (modulation P t) = modulation P (-t) := by
  rw [Matrix.star_eq_conjTranspose, modulation, Matrix.diagonal_conjTranspose, modulation]
  apply congrArg Matrix.diagonal
  funext y
  rw [Pi.star_apply, Complex.star_def, ← AddChar.map_neg_eq_conj, neg_mul]

theorem modulation_mul (P : Vec q → ZMod q) (s t : ZMod q) :
    modulation P s * modulation P t = modulation P (s+t) := by
  rw [modulation, modulation, Matrix.diagonal_mul_diagonal]
  simp only [modulation, add_mul, AddChar.map_add_eq_mul]

theorem modulation_unitary (P : Vec q → ZMod q) (s : ZMod q) :
    modulation P s ∈ unitary (Op (Vec q)) := by
  rw [Unitary.mem_iff, modulation_star, modulation_mul, modulation_mul, neg_add_cancel,
    add_neg_cancel, modulation_zero]
  exact ⟨rfl,rfl⟩

end Kernel

namespace Phase

variable {p : ℕ} [Fact p.Prime]

/-- Normalized quadratic convolution. -/
def propagation (a : (ZMod p)ˣ) : Op (Vec p) :=
  Matrix.of fun x y ↦ ((p : ℂ) ^ 2)⁻¹ * stdAddChar ((a : ZMod p) * quad (x-y))

/-- The unitary U_a in (11.3). -/
def singlePhase (P : Vec p → ZMod p) (a : (ZMod p)ˣ) : Op (Vec p) :=
  modulation P (-(a : ZMod p)) * propagation a

theorem propagation_star (a : (ZMod p)ˣ) : star (propagation a) = propagation (-a) := by
  ext x y
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, propagation, Matrix.of_apply,
    star_mul, star_inv₀, star_pow, star_natCast, Units.val_neg, neg_mul]
  rw [Complex.star_def, ← AddChar.map_neg_eq_conj]
  have h : quad (y - x) = quad (x - y) := by
    rw [quad_sub, quad_sub, dotProduct_comm y x, add_comm (quad y)]
  rw [h, mul_comm]

theorem propagation_gram (hp : 2 < p) (a : (ZMod p)ˣ) :
    star (propagation a) * propagation a = 1 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have ha : 2 * (a : ZMod p) ≠ 0 := mul_ne_zero (two_ne_zero_zmod hp) a.ne_zero
  ext x y
  let d : Vec p := (2 * (a : ZMod p)) • (x-y)
  have hd : d = 0 ↔ x = y := by
    unfold d
    rw [smul_eq_zero, or_iff_right ha, sub_eq_zero]
  have he (z : Vec p) : -(a : ZMod p) * quad (x-z) + (a : ZMod p) * quad (z-y) =
      (a : ZMod p) * (quad y - quad x) + dotProduct d z := by
    simp only [d, quad_sub, smul_dotProduct, smul_eq_mul, sub_dotProduct, dotProduct_comm z y]
    ring
  rw [propagation_star, Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = (((p : ℂ) ^ 2)⁻¹ * ((p : ℂ) ^ 2)⁻¹ * stdAddChar ((a : ZMod p) * (quad y - quad x))) *
        ∑ z, stdAddChar (dotProduct d z) := by
      rw [mul_sum]
      refine Fintype.sum_congr _ _ fun z ↦ ?_
      simp only [propagation, Matrix.of_apply, Units.val_neg]
      rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, he, AddChar.map_add_eq_mul]
      simp only [mul_assoc]
    _ = _ := by
      simp only [sum_char_dot, hd]
      by_cases h : x = y
      · subst y
        simp only [ite_true, sub_self, mul_zero, AddChar.map_zero_eq_one, mul_one]
        field_simp
      · simp [h]

theorem propagation_unitary (hp : 2 < p) (a : (ZMod p)ˣ) :
    propagation a ∈ unitary (Op (Vec p)) := by
  refine ⟨propagation_gram hp a, ?_⟩
  simpa only [← propagation_star, star_star] using propagation_gram hp (-a)

theorem singlePhase_unitary (hp : 2 < p) (P : Vec p → ZMod p) (a : (ZMod p)ˣ) :
    singlePhase P a ∈ unitary (Op (Vec p)) :=
  (unitary _).mul_mem (modulation_unitary P _) (propagation_unitary hp a)

theorem graph_eq_mean (P : Vec p → ZMod p) : graph P = Word.mean (singlePhase P) := by
  ext x y
  simp only [graph, Matrix.of_apply, ram, Word.mean, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, singlePhase, modulation, Matrix.diagonal_mul, propagation, ZMod.card, mul_sum]
  refine Fintype.sum_congr _ _ fun a ↦ ?_
  rw [show (a : ZMod p) * (quad (x-y) - P x) =
    -(a : ZMod p) * P x + (a : ZMod p) * quad (x-y) by ring, AddChar.map_add_eq_mul]
  rw [← inv_pow]
  ring

/-- The change in the modulation phase is affine in the midpoint. -/
theorem covariant_modulation (P : Vec p → ZMod p) (G : Vec p →ₗ[ZMod p] Vec p) (l : Vec p)
    (he : ∀ x v, P x - P (x - v) =
      dotProduct (G v) (x - (2 : ZMod p)⁻¹ • v) + dotProduct l v)
    (s : ZMod p) : Covariant (modulation P s) (Word.shear (N G l) s) := by
  intro z
  ext x y
  rw [mul_weyl, weyl_mul, shear_N_apply]
  simp only [modulation, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  simp only [sub_eq_iff_eq_add]
  by_cases h : x = y + z.1
  · subst x
    rw [ite_eq_left rfl, ite_eq_left rfl, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    apply congrArg stdAddChar
    simp only [phase, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linear_combination s * he (y + z.1) z.1
  · simp [h]

theorem propagation_phase (hp : 2 < p) (a : (ZMod p)ˣ) (z : Space p) (x y : Vec p) :
    (a : ZMod p) * quad (x - (y + z.1)) + phase z (y + z.1) =
      phase (Word.shear (B p) (a : ZMod p)⁻¹ z) x +
        (a : ZMod p) * quad ((x - (Word.shear (B p) (a : ZMod p)⁻¹ z).1) - y) := by
  have h₂ := two_ne_zero_zmod hp
  let δ := ((a : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) • z.2.1
  have hd : x - (z.1 + δ) - y = x - (y + z.1) - δ := by abel
  rw [shear_B_apply]
  change _ = phase (z.1 + δ, z.2.1, z.2.2) x +
    (a : ZMod p) * quad (x - (z.1 + δ) - y)
  rw [hd, quad_sub (x - (y + z.1)) δ]
  simp only [phase, δ, quad_smul, dotProduct_sub, dotProduct_add, dotProduct_smul,
    smul_eq_mul, quad_eq_dot z.2.1, dotProduct_comm (x - (y + z.1)) z.2.1]
  field_simp
  ring

theorem covariant_propagation (hp : 2 < p) (a : (ZMod p)ˣ) :
    Covariant (propagation a) (Word.shear (B p) (a : ZMod p)⁻¹) := by
  intro z
  ext x y
  rw [mul_weyl, weyl_mul]
  simp only [propagation, Matrix.of_apply]
  rw [mul_assoc, ← AddChar.map_add_eq_mul, propagation_phase hp, AddChar.map_add_eq_mul,
    mul_left_comm]

end Phase

end Odd4.Finite
