module

public import Odd4.Finite.Domination

/-!
# Tensor products of the seminorm inequalities

We allow an arbitrary labelling e of the product space, so the lemma applies
both to Chinese remainder coordinates and to an ancillary finite set.
After the first unitary U has been chosen, the seminorm tested on the second
factor is the entire sum over modulations of U. The second unitary is therefore
independent of the first modulation parameter.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset

variable {X Y Z T R : Type}

def tensor (e : X ≃ Y × Z) (A : Op Y) (B : Op Z) : Op X :=
  Matrix.of fun i j ↦ A (e i).1 (e j).1 * B (e i).2 (e j).2

theorem tensor_apply (e : X ≃ Y × Z) (A : Op Y) (B : Op Z) (i j : X) :
    tensor e A B i j = A (e i).1 (e j).1 * B (e i).2 (e j).2 := rfl

theorem tensor_star (e : X ≃ Y × Z) (A : Op Y) (B : Op Z) :
    star (tensor e A B) = tensor e (star A) (star B) := by
  ext i j
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, tensor_apply, star_mul]
  exact mul_comm _ _

theorem tensor_add_left (e : X ≃ Y × Z) (A A' : Op Y) (B : Op Z) :
    tensor e (A + A') B = tensor e A B + tensor e A' B := by
  ext
  simp only [tensor_apply, Matrix.add_apply, add_mul]

theorem tensor_add_right (e : X ≃ Y × Z) (A : Op Y) (B B' : Op Z) :
    tensor e A (B + B') = tensor e A B + tensor e A B' := by
  ext
  simp only [tensor_apply, Matrix.add_apply, mul_add]

theorem tensor_smul_left (e : X ≃ Y × Z) (a : ℂ) (A : Op Y) (B : Op Z) :
    tensor e (a • A) B = a • tensor e A B := by
  ext
  simp only [tensor_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem tensor_smul_right (e : X ≃ Y × Z) (a : ℂ) (A : Op Y) (B : Op Z) :
    tensor e A (a • B) = a • tensor e A B := by
  ext
  simp only [tensor_apply, Matrix.smul_apply, smul_eq_mul]
  exact mul_left_comm _ _ _

def tensorTest (e : X ≃ Y × Z) (H : Seminorm ℂ (Op X)) (B : Op Z) : Seminorm ℂ (Op Y) :=
  Seminorm.of (fun A ↦ H (tensor e A B))
    (fun A A' ↦ by rw [tensor_add_left]; exact map_add_le_add H _ _)
    (fun a A ↦ by rw [tensor_smul_left, map_smul_eq_mul])

def tensorTestSum [Fintype T] (e : X ≃ Y × Z) (H : Seminorm ℂ (Op X))
    (A : T → Op Y) : Seminorm ℂ (Op Z) :=
  Seminorm.of (fun B ↦ ∑ t, H (tensor e (A t) B))
    (fun B B' ↦ by
      rw [← sum_add_distrib]
      exact sum_le_sum fun t _ ↦ by rw [tensor_add_right]; exact map_add_le_add H _ _)
    (fun a B ↦ by simp only [tensor_smul_right, map_smul_eq_mul, mul_sum])

section Products

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem tensor_mul (e : X ≃ Y × Z) (A A' : Op Y) (B B' : Op Z) :
    tensor e A B * tensor e A' B' = tensor e (A*A') (B*B') := by
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [tensor_apply, Equiv.apply_symm_apply, Matrix.mul_apply, sum_mul]
  simp only [mul_sum]
  exact Fintype.sum_congr _ _ fun u ↦ Fintype.sum_congr _ _ fun v ↦ mul_mul_mul_comm _ _ _ _

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem tensor_one (e : X ≃ Y × Z) : tensor e 1 1 = 1 := by
  ext i j
  simp only [tensor_apply, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · have hn : ¬ ((e i).1 = (e j).1 ∧ (e i).2 = (e j).2) :=
      fun he ↦ h (e.injective (Prod.ext he.1 he.2))
    rw [ite_eq_right h]
    by_cases h₁ : (e i).1 = (e j).1
    · rw [ite_eq_right (show (e i).2 ≠ (e j).2 from fun h₂ ↦ hn ⟨h₁,h₂⟩), mul_zero]
    · rw [ite_eq_right h₁, zero_mul]

theorem tensor_pow (e : X ≃ Y × Z) (A : Op Y) (B : Op Z) (k : ℕ) :
    tensor e A B ^ k = tensor e (A^k) (B^k) := by
  induction k with
  | zero => simp only [pow_zero, tensor_one]
  | succ k ih => rw [pow_succ, ih, tensor_mul, pow_succ, pow_succ]

theorem tensor_unitary (e : X ≃ Y × Z) {A : Op Y} {B : Op Z}
    (ha : A ∈ unitary (Op Y)) (hb : B ∈ unitary (Op Z)) :
    tensor e A B ∈ unitary (Op X) := by
  rw [Unitary.mem_iff, tensor_star, tensor_mul, tensor_mul, Unitary.star_mul_self_of_mem ha,
    Unitary.star_mul_self_of_mem hb, Unitary.mul_star_self_of_mem ha,
    Unitary.mul_star_self_of_mem hb, tensor_one]
  exact ⟨rfl,rfl⟩

variable [Fintype T] [Fintype R]

theorem Dominated.product (e : X ≃ Y × Z) {A : Op Y} {B : Op Z}
    {M : T → Op Y} {N : R → Op Z} {C D : ℝ} (hA : Dominated A M C)
    (hB : Dominated B N D) (hC : 0 ≤ C) :
    Dominated (tensor e A B) (fun t : T × R ↦ tensor e (M t.1) (N t.2)) (C * D) := by
  intro H
  obtain ⟨U, hu, h₁⟩ := hA (tensorTest e H B)
  obtain ⟨V, hv, h₂⟩ := hB (tensorTestSum e H (fun t ↦ U * M t))
  refine ⟨tensor e U V, tensor_unitary e hu hv, ?_⟩
  rw [Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card T : ℝ), mul_assoc]
  refine (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (Fintype.card R))).trans ?_
  rw [mul_left_comm (Fintype.card R : ℝ)]
  refine (mul_le_mul_of_nonneg_left h₂ hC).trans_eq ?_
  rw [← mul_assoc, Fintype.sum_prod_type_right]
  simp only [tensor_mul]
  rfl

end Products

theorem Dominated.reparam [Fintype X] [DecidableEq X] [Fintype T] [Fintype R]
    {A : Op X} {M : T → Op X} {N : R → Op X} {C : ℝ} (h : Dominated A M C)
    (e : T ≃ R) (he : ∀ t, N (e t) = M t) : Dominated A N C := by
  intro H
  obtain ⟨U,hU,hu⟩ := h H
  refine ⟨U,hU,?_⟩
  rw [← Fintype.card_congr e, ← Equiv.sum_comp e]
  simp only [he]
  exact hu

end Odd4.Finite
