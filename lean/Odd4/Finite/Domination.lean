module

public import Odd4.Finite.Average
public import Odd4.Finite.Specialize
public import Odd4.Finite.Kernel
public import Mathlib.Algebra.Star.Unitary

/-!
# A matrix inequality stable under tensor products

Test the moment against any complex seminorm H on matrices. The unitary
selected on the right can depend on H, and it is fixed for the entire sum of
modulations. Earlier pairs in the product can be included by precomposing H
with left multiplication by a unitary.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset Function

abbrev Op (X : Type) := Matrix X X ℂ

variable {X T J : Type} [Fintype X] [DecidableEq X]

/-- Average over all right modulations of a single unitary, in every seminorm. -/
def Dominated [Fintype T] (A : Op X) (M : T → Op X) (C : ℝ) : Prop :=
  ∀ H : Seminorm ℂ (Op X), ∃ U ∈ unitary (Op X),
    (Fintype.card T : ℝ) * H A ≤ C * ∑ t, H (U * M t)

theorem Dominated.left_mean [Fintype T] [Fintype J] [Nonempty J] {A : Op X} {M : T → Op X}
    {C : ℝ} (h : Dominated A M C) (n : ℕ) (hn : Fintype.card J ≤ n)
    (U : J → Op X) (hU : ∀ j, U j ∈ unitary (Op X)) :
    Dominated ((((n : ℂ)⁻¹) • ∑ j, U j) * A) M C := by
  intro H
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun j ↦ H (U j * A)) univ_nonempty
  have hh : H ((((n : ℂ)⁻¹) • ∑ j, U j) * A) ≤ H (U j * A) := by
    rw [Matrix.smul_mul, sum_mul, map_smul_eq_mul, norm_inv, Complex.norm_natCast]
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos.trans_le hn)
    rw [inv_mul_le_iff₀ hn0]
    refine (map_sum_le_sum H _ _).trans ((sum_le_sum (fun i _ ↦ hj i (mem_univ _))).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (apply_nonneg _ _)
  obtain ⟨V, hV, he⟩ := h (H.comp (LinearMap.mulLeft ℂ (U j)))
  refine ⟨U j * V, (unitary _).mul_mem (hU j) hV, ?_⟩
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Fintype.card T))).trans ?_
  simpa only [Seminorm.comp_apply, LinearMap.mulLeft_apply, mul_assoc] using he

namespace Word

variable {K Y : Type} [Field K]

/-- The unitary word with the same parameter order as Word.matrix. -/
def operator (U : Kˣ → Op X) : (k : ℕ) → Tuple Kˣ k → Op X
  | 0, _ => 1
  | k+1, x => operator U k (tail x) * (star (U (x (0,false))) * U (x (0,true)))

theorem operator_push (U : Kˣ → Op X) {k : ℕ} (x : Tuple Kˣ k) (a b : Kˣ) :
    operator U (k+1) (push x a b) = operator U k x * (star (U a) * U b) := by
  simp only [operator, tail_push, push_left, push_right]

theorem operator_unitary (U : Kˣ → Op X) (hU : ∀ a, U a ∈ unitary (Op X))
    (k : ℕ) (x : Tuple Kˣ k) : operator U k x ∈ unitary (Op X) := by
  induction k with
  | zero => exact (unitary _).one_mem
  | succ k ih =>
    exact (unitary _).mul_mem (ih _) ((unitary _).mul_mem (Unitary.star_mem (hU _)) (hU _))

variable [Fintype K] [DecidableEq K]

def mean (U : Kˣ → Op X) : Op X := (Fintype.card K : ℂ)⁻¹ • ∑ a, U a

omit [DecidableEq X] in
theorem mean_gram (U : Kˣ → Op X) :
    star (mean U) * mean U = ((Fintype.card K : ℂ) ^ 2)⁻¹ •
      ∑ z : Kˣ × Kˣ, star (U z.1) * U z.2 := by
  simp only [mean, star_smul, star_inv₀, star_natCast, star_sum, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← mul_inv, sq, Fintype.sum_prod_type]
  rw [sum_mul]
  simp only [mul_sum]

theorem moment_sum (U : Kˣ → Op X) (k : ℕ) :
    (star (mean U) * mean U) ^ k =
      ((Fintype.card K : ℂ) ^ (k * 2))⁻¹ • ∑ x, operator U k x := by
  induction k with
  | zero =>
    let : Unique (Tuple Kˣ 0) := uniqueOfSubsingleton (fun _ ↦ 1)
    rw [pow_zero, Fintype.sum_unique]
    simp [operator]
  | succ k ih =>
    rw [pow_succ, ih, mean_gram, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← mul_inv, ← pow_add, Nat.succ_mul, ← Equiv.sum_comp (split Kˣ k).symm,
      Fintype.sum_prod_type (α₁ := Tuple Kˣ k), sum_mul]
    refine congrArg (fun Y : Op X ↦ ((Fintype.card K : ℂ) ^ (k*2+2))⁻¹ • Y) ?_
    refine Fintype.sum_congr _ _ fun x ↦ ?_
    rw [mul_sum]
    exact Fintype.sum_congr _ _ fun z ↦ (operator_push U x z.1 z.2).symm

theorem pad (U : Kˣ → Op X) (hU : ∀ a, U a ∈ unitary (Op X)) (M : K → Op X)
    {C : ℝ} {k n : ℕ} (hk : k ≤ n)
    (h : Dominated ((star (mean U) * mean U) ^ k) M C) :
    Dominated ((star (mean U) * mean U) ^ n) M C := by
  induction n, hk using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    have hs : Fintype.card (Kˣ × Kˣ) ≤ Fintype.card K ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_units, sq]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    rw [pow_succ']
    have hstep := ih.left_mean _ hs (fun z ↦ star (U z.1) * U z.2)
      (fun z ↦ (unitary _).mul_mem (Unitary.star_mem (hU _)) (hU _))
    rw [Nat.cast_pow, ← mean_gram] at hstep
    exact hstep

/-- Suffices to count one suffix. The seminorm of a word with final modulation
must be determined by its label after the corresponding right action. -/
theorem dominate {S : Box.Action K Y} {k : ℕ} {w : Tuple Kˣ k → Y}
    {E : Finset (Tuple Kˣ k)} {B C : ℕ}
    (hc : Box.Resolved S w E B C (Fintype.card K ^ (k * 2)))
    (U : Kˣ → Op X) (hU : ∀ a, U a ∈ unitary (Op X))
    (M : K → Op X) (hM : M 0 = 1)
    (he : ∀ (H : Seminorm ℂ (Op X)) a b s t, S.shift s (w a) = S.shift t (w b) →
      H (operator U k a * M s) = H (operator U k b * M t)) :
    Dominated ((star (mean U) * mean U) ^ k) M ((B : ℝ) + C) := by
  intro H
  obtain ⟨a, ha⟩ := hc.max_average (fun a t ↦ H (operator U k a * M t))
    (fun _ _ ↦ apply_nonneg _ _) (he H)
  simp only [hM, mul_one, Nat.cast_pow] at ha
  refine ⟨operator U k a, operator_unitary U hU _ _, ?_⟩
  rw [moment_sum, map_smul_eq_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_left_comm]
  have hpos : 0 < (Fintype.card K : ℝ) ^ (k * 2) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  rw [inv_mul_le_iff₀ hpos]
  refine (mul_le_mul_of_nonneg_left (map_sum_le_sum H _ _) (Nat.cast_nonneg _)).trans ?_
  exact ha.trans_eq (by ring)

end Word

end Odd4.Finite
