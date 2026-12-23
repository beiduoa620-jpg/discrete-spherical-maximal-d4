module

public import Odd4.RationalMaps.Degree
public import Mathlib.Tactic.Ring

/-!
# Divided differences without division

For each polynomial F and each fixed point x we construct polynomials Hᵢ
with F(y)−F(x)=∑ᵢ Hᵢ(y)(yᵢ−xᵢ). Their values at x are the formal partial
derivatives of F. Using the identity for F·Xⱼ gives the induction step.
-/

@[expose] public section

noncomputable section

namespace Odd4.RationalMaps

open Finset MvPolynomial

variable {m p : ℕ} [Fact p.Prime]

theorem degree_summands (a : Fin m →₀ ℕ) (c : ZMod p) (P : Poly m p)
    (ha : a ∉ P.support) (hc : c ≠ 0) :
    (monomial a c).totalDegree ≤ (monomial a c + P).totalDegree ∧
    P.totalDegree ≤ (monomial a c + P).totalDegree := by
  constructor
  · rw [totalDegree_monomial a hc]
    apply le_totalDegree
    rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, ite_eq_left rfl,
      notMem_support_iff.mp ha, add_zero]
    exact hc
  · apply totalDegree_le_of_support_subset
    intro b hb
    have h : a ≠ b := fun he ↦ ha (he.symm ▸ hb)
    rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, ite_eq_right h, zero_add]
    exact mem_support_iff.mp hb

/-- The degree bound by deg F is sufficient for a constant independent of p. -/
theorem divided (x : Space m p) (P : Poly m p) :
    ∃ H : Fin m → Poly m p,
      (∀ i, (H i).totalDegree ≤ P.totalDegree) ∧
      (∀ i, eval x (H i) = eval x (pderiv i P)) ∧
      ∀ y, eval y P - eval x P = ∑ i, eval y (H i) * (y i - x i) := by
  induction P using MvPolynomial.induction_on'' with
  | C c =>
    refine ⟨fun _ ↦ 0, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
  | monomial_add a c P ha hc ih im =>
    obtain ⟨H,hH,hxH,hyH⟩ := ih
    obtain ⟨G,hG,hxG,hyG⟩ := im
    obtain ⟨hd,hf⟩ := degree_summands a c P ha hc
    refine ⟨fun i ↦ G i + H i, fun i ↦ ?_, fun i ↦ ?_, fun y ↦ ?_⟩
    · exact (totalDegree_add _ _).trans (max_le ((hG i).trans hd) ((hH i).trans hf))
    · simp only [map_add, hxG, hxH]
    · simp only [map_add, add_mul, sum_add_distrib, ← hyG y, ← hyH y]
      ring
  | mul_X P j ih =>
    by_cases hP : P = 0
    · subst P
      exact ⟨fun _ ↦ 0, by simp, by simp, by simp⟩
    obtain ⟨H,hH,hxH,hyH⟩ := ih
    let G (i : Fin m) := H i * X j + if j = i then C (eval x P) else 0
    refine ⟨G, fun i ↦ ?_, fun i ↦ ?_, fun y ↦ ?_⟩
    · rw [totalDegree_mul_of_isDomain hP (X_ne_zero _), totalDegree_X]
      unfold G
      apply (totalDegree_add _ _).trans
      apply max_le
      · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; exact Nat.add_le_add_right (hH _) 1)
      · split <;> simp
    · by_cases h : j = i
      · subst i
        simp only [G, ite_true, pderiv_mul, pderiv_X_self, mul_one, map_add,
          map_mul, eval_X, eval_C, hxH]
      · simp only [G, ite_eq_right h, add_zero, pderiv_mul, pderiv_X_of_ne h, mul_zero,
          map_mul, eval_X, hxH]
    · have ht (i : Fin m) : eval y (G i) * (y i - x i) =
          y j * (eval y (H i) * (y i - x i)) +
            if j = i then eval x P * (y i - x i) else 0 := by
        by_cases h : j = i <;> simp [G,h] <;> ring
      simp only [map_mul, eval_X, ht, sum_add_distrib, ← mul_sum, ← hyH y, sum_ite_eq,
        mem_univ, ite_true]
      ring

end Odd4.RationalMaps
