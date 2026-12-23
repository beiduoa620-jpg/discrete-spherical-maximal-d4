module

public import Odd4.RationalMaps.Divided
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Separating points on a slice of a fibre

At a solution x, evaluate the divided differences on the selected columns.
The determinant does not vanish at x because the pivot is nonzero there.
At any different solution y with matching unselected coordinates, the same
matrix evaluated at y kills the nonzero vector of selected differences.
-/

@[expose] public section

noncomputable section

namespace Odd4.RationalMaps

open Finset MvPolynomial
open scoped Matrix

variable {m n p r D : ℕ} [Fact p.Prime] {A B : Family m n p}
  {a : Fin r → Fin n} {b : Fin r → Fin m}

def remaining (b : Fin r → Fin m) : Finset (Fin m) := (univ.image b)ᶜ

def freeze (b : Fin r → Fin m) (x : Space m p) : remaining b → ZMod p :=
  fun i ↦ x i.val

omit [Fact p.Prime] in
theorem freeze_eq {x y : Space m p} (h : freeze b y = freeze b x)
    {j : Fin m} (hj : j ∉ univ.image b) : y j = x j :=
  congrFun h ⟨j,mem_compl.mpr hj⟩

theorem difference_ne_zero {x y : Space m p} (h : freeze b y = freeze b x) (hne : y ≠ x) :
    (fun i ↦ y (b i) - x (b i)) ≠ 0 := by
  intro he
  apply hne
  funext j
  by_cases hj : j ∈ univ.image b
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact sub_eq_zero.mp (congrFun he i)
  · exact freeze_eq h hj

/-- The polynomial equation for one coordinate of the fibre through x. -/
def equation (A B : Family m n p) (x : Space m p) (i : Fin n) : Poly m p :=
  A i - C (value A B x i) * B i

theorem equation_degree (hA : ∀ i, (A i).totalDegree ≤ D)
    (hB : ∀ i, (B i).totalDegree ≤ D) (x : Space m p) (i : Fin n) :
    (equation A B x i).totalDegree ≤ D := by
  refine (totalDegree_sub _ _).trans (max_le (hA i) ((totalDegree_mul _ _).trans ?_))
  rw [totalDegree_C, zero_add]
  exact hB _

theorem equation_zero {x y : Space m p} (hy : y ∈ domain B)
    (hv : value A B y = value A B x) (i : Fin n) : eval y (equation A B x i) = 0 := by
  rw [equation, map_sub, map_mul, eval_C, ← hv, value_mul hy, sub_self]

theorem equation_derivative {x : Space m p} (hx : x ∈ domain B) (i : Fin n) (j : Fin m) :
    eval x (jacobian A B i j) =
      eval x (B i) * eval x (pderiv j (equation A B x i)) := by
  simp only [equation, jacobian, Matrix.of_apply, map_sub, pderiv_C_mul, map_mul, eval_C]
  rw [mul_sub, ← mul_assoc, mul_comm (eval x (B i)) (value A B x i), value_mul hx]

theorem separates (hA : ∀ i, (A i).totalDegree ≤ D) (hB : ∀ i, (B i).totalDegree ≤ D)
    {x : Space m p} (hx : x ∈ domain B) (hΔ : eval x (minor A B a b) ≠ 0) :
    ∃ P : Poly m p, P.totalDegree ≤ r * D ∧ eval x P ≠ 0 ∧
      ∀ y ∈ domain B, value A B y = value A B x → freeze b y = freeze b x →
        y ≠ x → eval y P = 0 := by
  have hminor : minor A B a b ≠ 0 := fun h ↦ hΔ (by rw [h, map_zero])
  have hinj := minor_columns hminor
  choose G hG hg hdiv using (fun i : Fin r ↦ divided x (equation A B x (a i)))
  let H : Matrix (Fin r) (Fin r) (Poly m p) := Matrix.of fun i j ↦ G i (b j)
  refine ⟨H.det, degree_det H (fun i j ↦ (hG i (b j)).trans (equation_degree hA hB x _)),
    ?_, ?_⟩
  · have hm : (eval x).mapMatrix ((jacobian A B).submatrix a b) =
        Matrix.diagonal (fun i ↦ eval x (B (a i))) * (eval x).mapMatrix H := by
      ext i j
      rw [Matrix.diagonal_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.map_apply, Matrix.submatrix_apply, equation_derivative hx]
      exact congrArg (eval x (B (a i)) * ·) (hg i (b j)).symm
    rw [minor, RingHom.map_det, hm, Matrix.det_mul] at hΔ
    rw [RingHom.map_det]
    exact right_ne_zero_of_mul hΔ
  · intro y hy hv hs hne
    rw [RingHom.map_det]
    by_contra hd
    let v (j : Fin r) := y (b j) - x (b j)
    have hz : (eval y).mapMatrix H *ᵥ v = 0 := by
      funext i
      change (∑ j, eval y (G i (b j)) * (y (b j) - x (b j))) = 0
      calc
        _ = ∑ j ∈ univ.image b, eval y (G i j) * (y j - x j) :=
          (sum_image hinj.injOn).symm
        _ = ∑ j, eval y (G i j) * (y j - x j) := by
          refine sum_subset (subset_univ _) fun j _ hj ↦ ?_
          rw [freeze_eq hs hj, sub_self, mul_zero]
        _ = 0 := by
          rw [← hdiv i y, equation_zero hy hv, equation_zero hx rfl, sub_self]
    exact difference_ne_zero hs hne (Matrix.eq_zero_of_mulVec_eq_zero hd hz)

end Odd4.RationalMaps
