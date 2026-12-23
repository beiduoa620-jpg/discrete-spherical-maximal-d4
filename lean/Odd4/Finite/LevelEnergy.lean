module

public import Odd4.Finite.Moment
public import Odd4.Finite.Composite

/-!
# Joint level-set energy

The input here is an arbitrary function on a finite space X. Averaging the
matrix coefficient over the character parameter reduces its square to
the sum of squared pairings on disjoint level sets. In the application X
is a product. Only its first coordinate is acted on by the graph matrix.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset ZMod
open scoped Matrix

variable {d : ℕ} [NeZero d] {X : Type} [Fintype X] [DecidableEq X]

def levelMod (Q : X → ZMod d) (t : ZMod d) : Op X :=
  Matrix.diagonal fun x ↦ stdAddChar (t * Q x)

theorem level_mod_pair (Q : X → ZMod d) (f g : X → ℂ) (t : ZMod d) :
    pairing g (levelMod Q t *ᵥ f) =
      ∑ s, stdAddChar (t * s) * ∑ x with Q x = s, (star g x) * f x := by
  rw [← sum_fibre univ Q (fun x ↦ star g x * f x) (fun s ↦ stdAddChar (t * s))]
  simp only [pairing, dotProduct, levelMod, Matrix.mulVec_diagonal]
  exact Fintype.sum_congr _ _ fun x ↦ mul_left_comm _ _ _

theorem level_mod_square (Q : X → ZMod d) (f g : X → ℂ) {M : ℝ}
    (hf : ∀ s, (∑ x with Q x = s, ‖f x‖ ^ 2) ≤ M ^ 2) :
    (∑ t, ‖pairing g (levelMod Q t *ᵥ f)‖ ^ 2) ≤
      (d : ℝ) * ((∑ x, ‖g x‖ ^ 2) * M ^ 2) := by
  let c (s : ZMod d) := ∑ x with Q x = s, star g x * f x
  have he : (∑ t, ‖pairing g (levelMod Q t *ᵥ f)‖ ^ 2) = (d : ℝ) * ∑ s, ‖c s‖ ^ 2 := by
    simp only [level_mod_pair]
    exact char_energy id Function.injective_id c
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← sum_fiberwise univ Q (fun x ↦ ‖g x‖ ^ 2), sum_mul]
  refine sum_le_sum fun s _ ↦ ?_
  refine (norm_sum_mul_sq_le _ (star g) f).trans ?_
  simp only [Pi.star_apply, norm_star]
  exact mul_le_mul_of_nonneg_left (hf s) (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem level_mod_sum (Q : X → ZMod d) (f g : X → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ s, (∑ x with Q x = s, ‖f x‖ ^ 2) ≤ M ^ 2) :
    (∑ t, ‖pairing g (levelMod Q t *ᵥ f)‖) ≤
      (d : ℝ) * (Real.sqrt (∑ x, ‖g x‖ ^ 2) * M) := by
  apply (sq_le_sq₀ (sum_nonneg (fun _ _ ↦ norm_nonneg _)) (by positivity)).mp
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod d ↦ (1 : ℝ))
    (fun t ↦ ‖pairing g (levelMod Q t *ᵥ f)‖)
  simp only [one_mul, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (level_mod_square Q f g hf)
    (Nat.cast_nonneg d)).trans_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  ring

theorem Dominated.coefficient_le {A : Op X} {Q : X → ZMod d} {C : ℝ}
    (h : Dominated A (levelMod Q) C) (hC : 0 ≤ C) (f : X → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ s, (∑ x with Q x = s, ‖f x‖ ^ 2) ≤ M ^ 2) :
    coefficient f A ≤ C * (Real.sqrt (∑ x, ‖f x‖ ^ 2) * M) := by
  obtain ⟨U, hu, he⟩ := h (coefficient f)
  have hs (t : ZMod d) : coefficient f (U * levelMod Q t) =
      ‖pairing (star U *ᵥ f) (levelMod Q t *ᵥ f)‖ := by
    rw [coefficient_apply, pairing_adj, star_star, Matrix.mulVec_mulVec]
  simp only [hs, ZMod.card] at he
  have hh := level_mod_sum Q f (star U *ᵥ f) hM hf
  rw [unitary_energy (Unitary.star_mem hu)] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (d : ℝ) from Nat.cast_pos.mpr (NeZero.pos _))
  exact he.trans ((mul_le_mul_of_nonneg_left hh hC).trans_eq (mul_left_comm _ _ _))

theorem Dominated.energy {V : Op X} {Q : X → ZMod d} {k : ℕ} {C : ℝ}
    (h : Dominated ((star V * V)^(k+1)) (levelMod Q) C) (hC : 0 ≤ C)
    (f : X → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ s, (∑ x with Q x = s, ‖f x‖ ^ 2) ≤ M ^ 2) :
    (∑ x, ‖(V *ᵥ f) x‖ ^ 2) ^ (k+1) ≤ C *
      ((∑ x, ‖f x‖ ^ 2) ^ k * Real.sqrt (∑ x, ‖f x‖ ^ 2) * M) := by
  refine (moment_power V f k).trans ?_
  exact (mul_le_mul_of_nonneg_left (h.coefficient_le hC f hM hf)
    (pow_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) k)).trans_eq (by ring)

section Ancillary

variable {Z : Type} [Fintype Z] [DecidableEq Z]

omit [Fintype X] [Fintype Z] in
theorem tensor_identity_mod (e : X ≃ Vec d × Z) (Q : Vec d → ZMod d) (t : ZMod d) :
    tensor e (modulation Q t) 1 = levelMod (fun x ↦ Q (e x).1) t := by
  ext x y
  simp only [tensor_apply, modulation, levelMod, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst y
    simp
  · rw [ite_eq_right hxy]
    by_cases h₁ : (e x).1 = (e y).1
    · have h₂ : (e x).2 ≠ (e y).2 := fun he ↦ hxy (e.injective (Prod.ext h₁ he))
      rw [ite_eq_right h₂, mul_zero]
    · rw [ite_eq_right h₁, zero_mul]

/-- No assumption on the dependence of the input on the auxiliary variable. -/
theorem Dominated.ancillary (e : X ≃ Vec d × Z) {Q : Vec d → ZMod d} {A : Op (Vec d)}
    {C : ℝ} (h : Dominated A (modulation Q) C) :
    Dominated (tensor e A 1) (levelMod (fun x ↦ Q (e x).1)) C := by
  intro H
  obtain ⟨U, hU, he⟩ := h (tensorTest e H 1)
  refine ⟨tensor e U 1, tensor_unitary e hU (unitary _).one_mem, ?_⟩
  simp only [← tensor_identity_mod e Q, tensor_mul, mul_one]
  exact he

theorem Dominated.graph_energy (e : X ≃ Vec d × Z) {Q : Vec d → ZMod d}
    {C : ℝ} (h : Dominated ((star (graph Q) * graph Q)^81) (modulation Q) C) (hC : 0 ≤ C)
    (f : X → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ s, (∑ x with Q (e x).1 = s, ‖f x‖ ^ 2) ≤ M ^ 2) :
    (∑ x, ‖(tensor e (graph Q) 1 *ᵥ f) x‖ ^ 2) ^ 81 ≤ C *
      ((∑ x, ‖f x‖ ^ 2) ^ 80 * Real.sqrt (∑ x, ‖f x‖ ^ 2) * M) := by
  have hd : Dominated ((star (tensor e (graph Q) 1) * tensor e (graph Q) 1)^81)
      (levelMod (fun x ↦ Q (e x).1)) C := by
    rw [tensor_star, star_one, tensor_mul, mul_one, tensor_pow, one_pow]
    exact h.ancillary e
  exact hd.energy (k := 80) hC f hM hf

end Ancillary

end Odd4.Finite
