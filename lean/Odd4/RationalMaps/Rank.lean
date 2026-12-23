module

public import Odd4.RationalMaps.Direction
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Formal rank over the rational function field

We compare the largest polynomial minor with the ordinary rank of the
quotient-rule Jacobian over the fraction field. Expanding an enlarged
minor expresses each column as a combination of the selected columns.
-/

@[expose] public section

noncomputable section

namespace Odd4.RationalMaps

open Finset MvPolynomial

variable {m n p : ℕ} [Fact p.Prime]

abbrev Frac (m p : ℕ) := FractionRing (Poly m p)

def inclusion (m p : ℕ) [Fact p.Prime] : Poly m p →+* Frac m p :=
  algebraMap (Poly m p) (Frac m p)

theorem inclusion_nonzero {P : Poly m p} (h : P ≠ 0) : inclusion m p P ≠ 0 := by
  rw [← map_zero (inclusion m p)]
  exact (IsFractionRing.injective (Poly m p) (Frac m p)).ne h

/-- Entry (i,j) is ∂ⱼ(Aᵢ/Bᵢ) in the field of rational functions. -/
def rationalJacobian (A B : Family m n p) : Matrix (Fin n) (Fin m) (Frac m p) :=
  Matrix.of fun i j ↦ inclusion m p (B i * pderiv j (A i) - A i * pderiv j (B i)) /
    inclusion m p (B i)^2

theorem rank_cleared (A B : Family m n p) :
    rank A B = ((jacobian A B).map (inclusion m p)).rank := by
  obtain ⟨a,b,hΔ⟩ := hasMinor_rank A B
  let M := (jacobian A B).map (inclusion m p)
  let Δ := inclusion m p (minor A B a b)
  have hne : Δ ≠ 0 := inclusion_nonzero hΔ
  apply le_antisymm
  · have hdet : (M.submatrix a b).det ≠ 0 := by
      unfold M
      rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hne
    have hr := Matrix.rank_submatrix_le M a b
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hr
    exact hr
  · let W : Matrix (Fin (rank A B)) (Fin m) (Frac m p) :=
      Matrix.of fun k j ↦ -inclusion m p (cofactor A B a b j k)
    have he : Δ • M = M.submatrix id b * W := by
      ext i j
      have h := congrArg (inclusion m p) (laplace rfl a b j i)
      simp only [map_add, map_mul, map_sum, map_zero] at h
      simp only [M, Δ, W, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.submatrix_apply, id_eq, Matrix.map_apply, Matrix.of_apply, mul_neg,
        sum_neg_distrib]
      rw [eq_neg_of_add_eq_zero_left h]
      exact congrArg Neg.neg (Fintype.sum_congr _ _ fun _ ↦ mul_comm _ _)
    have hs := Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero hne)
    rw [he] at hs
    exact hs.symm.le.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _))

/-- The formal rank used throughout the counting argument is the field rank. -/
theorem rank_eq {A B : Family m n p} (hb : ∀ i, B i ≠ 0) :
    rank A B = (rationalJacobian A B).rank := by
  let d := fun i ↦ inclusion m p (B i)^2
  have hd (i) : d i ≠ 0 := pow_ne_zero _ (inclusion_nonzero (hb i))
  have hdet : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ ↦ hd i
  have he : (jacobian A B).map (inclusion m p) =
      Matrix.diagonal d * rationalJacobian A B := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.map_apply, mul_comm]
    exact (div_mul_cancel₀ _ (hd i)).symm
  rw [rank_cleared, he, Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hdet]

end Odd4.RationalMaps
