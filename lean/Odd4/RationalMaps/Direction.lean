module

public import Odd4.RationalMaps.Jet
public import Mathlib.Tactic.Ring

/-!
# Differential equations supplied by a pivot minor

For a fixed extra column j, expansion of each enlarged determinant along
its extra row supplies coefficients independent of that row. The resulting
polynomial vector field annihilates every rational coordinate. We work
throughout with the cross-multiplied identity H·δP = P·δH.
-/

@[expose] public section

noncomputable section

namespace Odd4.RationalMaps

open Finset MvPolynomial

variable {m n p r : ℕ}

def prepend {T : Type} (i : T) (a : Fin r → T) : Fin (r+1) → T := Fin.cases i a

@[simp] theorem prepend_zero {T : Type} (i : T) (a : Fin r → T) : prepend i a 0 = i := by
  simp [prepend]

@[simp] theorem prepend_succ {T : Type} (i : T) (a : Fin r → T) (k : Fin r) :
    prepend i a k.succ = a k := by simp [prepend]

/-- Polynomial coefficients of the directional derivative. -/
structure Direction (m r p : ℕ) where
  selected : Fin r → Fin m
  extra : Fin m
  pivot : Poly m p
  weights : Fin r → Poly m p

namespace Direction

variable (v : Direction m r p)

def apply (P : Poly m p) : Poly m p :=
  v.pivot * pderiv v.extra P + ∑ i, v.weights i * pderiv (v.selected i) P

def Preserves (P H : Poly m p) : Prop := H * v.apply P = P * v.apply H

theorem add (P Q : Poly m p) : v.apply (P+Q) = v.apply P + v.apply Q := by
  simp only [apply, map_add, mul_add, sum_add_distrib]
  ring

theorem sub (P Q : Poly m p) : v.apply (P-Q) = v.apply P - v.apply Q := by
  simp only [apply, map_sub, mul_sub, sum_sub_distrib]
  ring

theorem const (c : ZMod p) : v.apply (C c) = 0 := by
  simp only [apply, pderiv_C, mul_zero, sum_const_zero, add_zero]

theorem one : v.apply 1 = 0 := by
  simpa only [map_one] using v.const 1

theorem leibniz (P Q : Poly m p) :
    v.apply (P*Q) = Q * v.apply P + P * v.apply Q := by
  unfold apply
  simp only [pderiv_mul, mul_add, sum_add_distrib, mul_sum]
  have he (i : Fin r) :
      v.weights i * (pderiv (v.selected i) P * Q) =
        Q * (v.weights i * pderiv (v.selected i) P) := by ring
  have he' (i : Fin r) :
      v.weights i * (P * pderiv (v.selected i) Q) =
        P * (v.weights i * pderiv (v.selected i) Q) := by ring
  simp only [he, he']
  ring

theorem sum {I : Type*} (s : Finset I) (P : I → Poly m p) :
    v.apply (∑ i ∈ s, P i) = ∑ i ∈ s, v.apply (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [apply]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, v.add, ih]

variable {v}

theorem Preserves.sub {P Q H : Poly m p} (h : v.Preserves P H) (h' : v.Preserves Q H) :
    v.Preserves (P-Q) H := by
  unfold Preserves at *
  rw [v.sub, mul_sub, sub_mul, h, h']

theorem Preserves.mul {P Q H G : Poly m p} (h : v.Preserves P H) (h' : v.Preserves Q G) :
    v.Preserves (P*Q) (H*G) := by
  unfold Preserves at *
  rw [v.leibniz, v.leibniz]
  calc
    _ = Q*G*(H*v.apply P) + P*H*(G*v.apply Q) := by ring
    _ = _ := by rw [h,h']; ring

theorem Preserves.pow {P H : Poly m p} (h : v.Preserves P H) (n : ℕ) :
    v.Preserves (P^n) (H^n) := by
  induction n with
  | zero => simp [Preserves]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem Preserves.scale {P H : Poly m p} (h : v.Preserves P H) (c : ZMod p) :
    v.Preserves (C c * P) H := by
  have hc : v.Preserves (C c) 1 := by simp only [Preserves, v.const, v.one, mul_zero]
  simpa only [one_mul] using hc.mul h

theorem Preserves.prod {I : Type*} (s : Finset I) {P H : I → Poly m p}
    (h : ∀ i ∈ s, v.Preserves (P i) (H i)) :
    v.Preserves (∏ i ∈ s, P i) (∏ i ∈ s, H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Preserves]
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem Preserves.sum {I : Type*} (s : Finset I) {P : I → Poly m p} {H : Poly m p}
    (h : ∀ i ∈ s, v.Preserves (P i) H) :
    v.Preserves (∑ i ∈ s, P i) H := by
  unfold Preserves
  rw [v.sum, mul_sum, sum_mul]
  exact sum_congr rfl h

end Direction

variable [Fact p.Prime]

/-- The cofactor obtained by deleting the extra row and a selected column. -/
def cofactor (A B : Family m n p) (a : Fin r → Fin n) (b : Fin r → Fin m)
    (j : Fin m) (k : Fin r) : Poly m p :=
  (-1) ^ k.succ.val *
    ((jacobian A B).submatrix a ((prepend j b) ∘ k.succ.succAbove)).det

def tangent (A B : Family m n p) (a : Fin r → Fin n) (b : Fin r → Fin m) (j : Fin m) :
    Direction m r p := ⟨b,j,minor A B a b,cofactor A B a b j⟩

theorem laplace {A B : Family m n p} (hr : rank A B = r) (a : Fin r → Fin n)
    (b : Fin r → Fin m) (j : Fin m) (i : Fin n) :
    minor A B a b * jacobian A B i j +
      ∑ k, cofactor A B a b j k * jacobian A B i (b k) = 0 := by
  have hz := minor_vanishes (A := A) (B := B) (by rw [hr]; exact Nat.lt_succ_self r)
    (prepend i a) (prepend j b)
  rw [minor, Matrix.det_succ_row_zero, Fin.sum_univ_succ] at hz
  have hr₀ : prepend i a ∘ Fin.succ = a := funext fun k ↦ prepend_succ i a k
  have hc₀ : prepend j b ∘ Fin.succ = b := funext fun k ↦ prepend_succ j b k
  simp only [Matrix.submatrix_submatrix, Matrix.submatrix_apply, Fin.succAbove_zero, hr₀, hc₀,
    prepend_zero, prepend_succ, Fin.val_zero, pow_zero, one_mul] at hz
  refine Eq.trans ?_ hz
  apply congrArg₂ (· + ·)
  · exact mul_comm _ _
  · exact Fintype.sum_congr _ _ fun k ↦ by rw [cofactor, mul_right_comm]

theorem tangent_preserves {A B : Family m n p} (hr : rank A B = r)
    (a : Fin r → Fin n) (b : Fin r → Fin m) (j : Fin m) (i : Fin n) :
    (tangent A B a b j).Preserves (A i) (B i) := by
  let v := tangent A B a b j
  have he : B i * v.apply (A i) - A i * v.apply (B i) =
      minor A B a b * jacobian A B i j +
        ∑ k, cofactor A B a b j k * jacobian A B i (b k) := by
    simp only [v, tangent, Direction.apply, jacobian, Matrix.of_apply, mul_add, mul_sum]
    rw [add_sub_add_comm, ← sum_sub_distrib]
    refine congrArg₂ (· + ·) (by ring) ?_
    exact Fintype.sum_congr _ _ fun k ↦ by ring
  exact sub_eq_zero.mp (he.trans (laplace hr a b j i))

end Odd4.RationalMaps
