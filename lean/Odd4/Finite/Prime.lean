module

public import Odd4.Finite.Phases

/-!
# Domination for the graph of a quadratic over a prime field

The 81 coordinates of the conjugation endomorphisms give a suffix of at most
81 pairs to which the counting estimate applies. Full words have the same
bound, because all earlier pairs are unitary and their total weight is at most
one. The resulting bound is uniform over all complex seminorms on matrices.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset

theorem Dominated.mono {X T : Type} [Fintype X] [DecidableEq X] [Fintype T]
    {A : Op X} {M : T → Op X} {C C' : ℝ} (h : Dominated A M C) (hle : C ≤ C') :
    Dominated A M C' := by
  intro H
  obtain ⟨U,hU,he⟩ := h H
  exact ⟨U,hU,he.trans (mul_le_mul_of_nonneg_right hle (sum_nonneg fun _ _ ↦ apply_nonneg _ _))⟩

namespace Word

/-- A uniform cost for word length n. -/
def cost (n : ℕ) : ℝ :=
  (Box.errorCost (2*n) (testDegree n) : ℝ) + Box.orbitCost (2*n) (testDegree n) + 1

theorem one_le_cost (n : ℕ) : 1 ≤ cost n := by
  unfold cost
  exact le_add_of_nonneg_left (by positivity)

theorem forward_backward {K R : Type} [Field K] [Ring R] [Algebra K R] {N B : R}
    (hN : N * N = 0) (hB : B * B = 0) (a : Kˣ) :
    forward N B a * backward N B a = 1 := by
  rw [forward, backward, ← mul_assoc, mul_assoc (shear N _), shear_add B hB, add_neg_cancel,
    shear_zero, mul_one, shear_add N hN, neg_add_cancel, shear_zero]

end Word

namespace Phase

variable {p : ℕ} [Fact p.Prime]

theorem covariant_word {P : Vec p → ZMod p} {A : End p} (hA : A * A = 0)
    (hp : 2 < p) (hm : ∀ s, Covariant (modulation P s) (Word.shear A s))
    (k : ℕ) (a : Word.Tuple (ZMod p)ˣ k) :
    Covariant (Word.operator (singlePhase P) k a) (Word.matrix A (B p) k a) := by
  have hf (t : (ZMod p)ˣ) : Covariant (singlePhase P t) (Word.forward A (B p) t) :=
    (hm _).mul (covariant_propagation hp t)
  have hb (t : (ZMod p)ˣ) : Covariant (star (singlePhase P t)) (Word.backward A (B p) t) :=
    (hf t).adjoint (singlePhase_unitary hp P t) (Word.forward_backward hA (B_sq p) t)
  induction k with
  | zero => exact Covariant.one p
  | succ k ih => exact (ih _).mul ((hb _).mul (hf _))

theorem dominate_graph {P : Vec p → ZMod p} {A : End p} (hA : A * A = 0)
    (hp : 2 < p) (hm : ∀ s, Covariant (modulation P s) (Word.shear A s))
    (n : ℕ) (hd : 81 ≤ n) (hsize : Word.threshold n < p) :
    Dominated ((star (graph P) * graph P) ^ n) (modulation P) (Word.cost n) := by
  let S := Word.action (ZMod p) A hA
  have hdim : Fintype.card (Fin 81) ≤ n := by rwa [Fintype.card_fin]
  have hl : Word.threshold n < Fintype.card (ZMod p) := by rwa [ZMod.card]
  obtain ⟨k, hk, E, he⟩ := Word.counting A (B p) hA (code p).toLinearMap
    (code p).injective n hdim hl
  let w := Word.matrix (K := ZMod p) A (B p) k
  let U := Word.operator (singlePhase P) k
  have hu (a) : U a ∈ unitary (Op (Vec p)) :=
    Word.operator_unitary _ (singlePhase_unitary hp P) _ a
  have hc (a) (s) : Covariant (U a * modulation P s) (S.shift s (w a)) :=
    (covariant_word hA hp hm k a).mul (hm s)
  rw [graph_eq_mean]
  refine Word.pad (singlePhase P) (singlePhase_unitary hp P) _ hk ?_
  refine Dominated.mono (Word.dominate he _ (singlePhase_unitary hp P)
    _ (modulation_zero P) ?_) (le_add_of_nonneg_right zero_le_one)
  intro H a b s t hst
  have hh : S.shift s (w a) = S.shift t (w b) := hst
  have hb := hc b t
  rw [← hh] at hb
  exact (hc a s).seminorm hb ((unitary _).mul_mem (hu a) (modulation_unitary P s))
    ((unitary _).mul_mem (hu b) (modulation_unitary P t)) H

end Phase

/-- One-prime estimate, in the form that can be iterated on arbitrary inputs. -/
theorem graph_domination {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hsize : Word.threshold 81 < p) {P : Vec p → ZMod p} (hP : IsQuadratic P) :
    Dominated ((star (graph P) * graph P) ^ 81) (modulation P) (Word.cost 81) := by
  obtain ⟨G,l,he⟩ := hP.midpoint hp
  exact Phase.dominate_graph (Phase.N_sq G l) hp (Phase.covariant_modulation P G l he)
    81 le_rfl hsize

end Odd4.Finite
