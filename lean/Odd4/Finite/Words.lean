module

public import Odd4.Finite.Resolution
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp

/-!
# Products of pairs of quadratic propagators

Write a parameter tuple as a function on Fin k × Bool.  The pair numbered zero
is the rightmost factor.  This convention lets us extend a suffix without
changing any of its old factors.  All identities here are valid in an arbitrary
algebra over the parameter field.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite.Word

open Finset Function Polynomial
open Odd4.Finite.Box

/-- Two parameters per pair, in the order (a,b). -/
abbrev Index (k : ℕ) := Fin k × Bool
abbrev Tuple (A : Type) (k : ℕ) := Index k → A

@[simp] theorem card_index (k : ℕ) : Fintype.card (Index k) = k * 2 := by
  simp only [Index, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

section Tuples
variable {A : Type} {k : ℕ}

def tail (x : Tuple A (k+1)) : Tuple A k := fun i ↦ x (i.1.succ, i.2)

def push (x : Tuple A k) (a b : A) : Tuple A (k+1) :=
  fun j ↦ Fin.cases (if j.2 then b else a) (fun i ↦ x (i,j.2)) j.1

@[simp] theorem tail_push (x : Tuple A k) (a b : A) : tail (push x a b) = x := by
  funext i
  simp only [tail, push, Fin.cases_succ]

@[simp] theorem push_left (x : Tuple A k) (a b : A) : push x a b (0,false) = a := by
  simp [push]

@[simp] theorem push_right (x : Tuple A k) (a b : A) : push x a b (0,true) = b := by
  simp [push]

theorem push_tail (x : Tuple A (k+1)) :
    push (tail x) (x (0,false)) (x (0,true)) = x := by
  funext ⟨i,b⟩
  cases i using Fin.cases with
  | zero => cases b <;> simp
  | succ j => simp only [push, tail, Fin.cases_succ]

def split (A : Type) (k : ℕ) : Tuple A (k+1) ≃ Tuple A k × A × A where
  toFun x := (tail x, x (0,false), x (0,true))
  invFun v := push v.1 v.2.1 v.2.2
  left_inv := push_tail
  right_inv := by rintro ⟨x,a,b⟩; simp

theorem tail_update_zero (x : Tuple A (k+1)) (b : Bool) (t : A) :
    tail (update x (0,b) t) = tail x := by
  funext i
  simp [tail]

theorem tail_update_succ (x : Tuple A (k+1)) (i : Fin k) (b : Bool) (t : A) :
    tail (update x (i.succ,b) t) = update (tail x) (i,b) t := by
  funext ⟨j,c⟩
  by_cases h : (j,c) = (i,b)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [tail]
  · have h' : (j.succ,c) ≠ (i.succ,b) := by simpa only [Ne, Prod.mk.injEq, Fin.succ_inj] using h
    simp only [tail, update_of_ne h, update_of_ne h']

end Tuples

section Products

variable {K R Z : Type} [Field K] [Ring R] [Algebra K R]

/-- The elementary transformation I+tN. -/
def shear (N : R) (t : K) : R := 1 + t • N

theorem shear_add (N : R) (hN : N * N = 0) (s t : K) :
    shear N s * shear N t = shear N (s+t) := by
  simp only [shear, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hN,
    smul_zero, add_smul]
  abel_nf

@[simp] theorem shear_zero (N : R) : shear N (0 : K) = 1 := by simp [shear]

def action (K : Type) [Field K] [Algebra K R] (N : R) (hN : N * N = 0) : Action K R where
  shift t y := y * shear N t
  zero y := by rw [shear_zero, mul_one]
  add t s y := by rw [mul_assoc, shear_add N hN]

/-- The matrix of the unitary indexed by a nonzero parameter. -/
def forward (N B : R) (a : Kˣ) : R := shear N (-(a : K)) * shear B (a : K)⁻¹

/-- The matrix of its adjoint. -/
def backward (N B : R) (a : Kˣ) : R := shear B (-(a : K)⁻¹) * shear N (a : K)

theorem backward_forward (N B : R) (hN : N * N = 0) (a b : Kˣ) :
    backward N B a * forward N B b =
      shear B (-(a : K)⁻¹) * shear N ((a : K) - b) * shear B (b : K)⁻¹ := by
  rw [backward, forward, ← mul_assoc, mul_assoc (shear B _), shear_add N hN, sub_eq_add_neg]

/-- Products of k adjoint-forward pairs. -/
def matrix (N B : R) : (k : ℕ) → Tuple Kˣ k → R
  | 0, _ => 1
  | k+1, x => matrix N B k (tail x) *
      (backward N B (x (0,false)) * forward N B (x (0,true)))

theorem matrix_push (N B : R) {k : ℕ} (x : Tuple Kˣ k) (a b : Kˣ) :
    matrix N B (k+1) (push x a b) = matrix N B k x * (backward N B a * forward N B b) := by
  simp only [matrix, tail_push, push_left, push_right]

/-- On every coordinate line a word is of the form U+aV+a⁻¹W. -/
def Laurent (f : Kˣ → R) : Prop :=
  ∃ U V W : R, ∀ a : Kˣ, f a = U + (a : K) • V + (a : K)⁻¹ • W

theorem Laurent.left {f : Kˣ → R} (hf : Laurent f) (A : R) : Laurent (fun t ↦ A * f t) := by
  obtain ⟨U,V,W,h⟩ := hf
  refine ⟨A*U, A*V, A*W, fun t ↦ ?_⟩
  simp only [h, mul_add, mul_smul_comm]

theorem Laurent.right {f : Kˣ → R} (hf : Laurent f) (A : R) : Laurent (fun t ↦ f t * A) := by
  obtain ⟨U,V,W,h⟩ := hf
  refine ⟨U*A, V*A, W*A, fun t ↦ ?_⟩
  simp only [h, add_mul, smul_mul_assoc]

theorem laurent_forward (N B : R) : Laurent (forward (K := K) N B) := by
  refine ⟨1 - N * B, -N, B, fun a ↦ ?_⟩
  simp only [forward, shear, add_mul, mul_add, one_mul, mul_one]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul, inv_mul_cancel₀ a.ne_zero,
    neg_smul, one_smul, smul_neg]
  abel

theorem laurent_backward (N B : R) : Laurent (backward (K := K) N B) := by
  refine ⟨1 - B * N, N, -B, fun a ↦ ?_⟩
  simp only [backward, shear, add_mul, mul_add, one_mul, mul_one]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul, mul_inv_cancel₀ a.ne_zero,
    neg_smul, one_smul, smul_neg]
  abel

theorem laurent_matrix (N B : R) (k : ℕ) (x : Tuple Kˣ k) (i : Index k) :
    Laurent (fun t ↦ matrix N B k (update x i t)) := by
  induction k with
  | zero => exact Fin.elim0 i.1
  | succ k ih =>
    obtain ⟨j,b⟩ := i
    cases j using Fin.cases with
    | zero =>
      cases b
      · simp only [matrix, tail_update_zero, update_self,
          update_of_ne (show ((0 : Fin (k+1)),true) ≠ (0,false) by simp)]
        exact ((laurent_backward _ _).right _).left _
      · simp only [matrix, tail_update_zero, update_self,
          update_of_ne (show ((0 : Fin (k+1)),false) ≠ (0,true) by simp)]
        exact ((laurent_forward _ _).left _).left _
    | succ j =>
      have h (c : Bool) : ((0 : Fin (k+1)), c) ≠ (j.succ, b) := fun e ↦ j.succ_ne_zero (congrArg Prod.fst e).symm
      simp only [matrix, tail_update_succ, update_of_ne (h false), update_of_ne (h true)]
      exact (ih (tail x) (j,b)).right _

/-- Three coefficients for use on scalar lines and at the removable singularity. -/
def quadratic (u v w : K) : K[X] := C u + C v * X + C w * X ^ 2

theorem degree_quadratic (u v w : K) : (quadratic u v w).natDegree ≤ 2 := by
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
  · simp
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; decide)
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])

theorem eval_quadratic (u v w t : K) :
    (quadratic u v w).eval t = u + t * v + t ^ 2 * w := by
  simp only [quadratic, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

theorem Laurent.line {f : Kˣ → R} (hf : Laurent f) (code : R →ₗ[K] (Z → K)) :
    RationalLine 2 (fun a : Kˣ ↦ (a : K)) (fun a ↦ code (f a)) := by
  obtain ⟨U,V,W,h⟩ := hf
  refine ⟨X, by simp, fun t ↦ by simp, fun i ↦ ?_⟩
  refine ⟨quadratic (code W i) (code U i) (code V i), degree_quadratic _ _ _, fun t ↦ ?_⟩
  simp only [eval_quadratic, h, eval_X, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  field_simp
  ring

theorem matrix_grid (N B : R) (code : R →ₗ[K] (Z → K)) (k : ℕ) :
    RationalGrid 2 (fun a : Kˣ ↦ (a : K)) (fun x ↦ code (matrix N B k x)) :=
  fun x i ↦ (laurent_matrix N B k x i).line code

theorem action_line (N : R) (hN : N * N = 0) (code : R →ₗ[K] (Z → K)) (y : R) :
    RationalLine 1 id (fun t ↦ code ((action K N hN).shift t y)) := by
  refine ⟨1, by simp, fun t ↦ by simp, fun i ↦ ?_⟩
  refine ⟨C (code y i) + C (code (y * N) i) * X, natDegree_add_le_of_degree_le
    (by simp) ((natDegree_C_mul_le _ _).trans (by simp)), fun t ↦ ?_⟩
  simp only [action, shear, id_eq, mul_add, mul_one, mul_smul_comm, map_add, map_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, eval_add, eval_mul, eval_C, eval_X, eval_one,
    one_mul]
  ring

end Products

end Odd4.Finite.Word
