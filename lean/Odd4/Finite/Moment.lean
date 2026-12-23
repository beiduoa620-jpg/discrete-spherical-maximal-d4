module

public import Odd4.Finite.Domination
public import Odd4.Finite.Fibres

/-!
# Positive moments of the Gram matrix

We prove the power inequality in (11.12) using only finite Cauchy–Schwarz.
Even and odd moments are squared norms of two explicit sequences of vectors.
Applying Cauchy–Schwarz to successive vectors gives log-convexity without
a spectral theorem and without dividing by possibly zero moments.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset
open scoped Matrix ComplexConjugate

theorem log_convex_power (m : ℕ → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hc : ∀ i, m (i+1) ^ 2 ≤ m i * m (i+2)) (k : ℕ) :
    m 1 ^ (k+1) ≤ m 0 ^ k * m (k+1) := by
  have ratio (i : ℕ) : m 1 * m i ≤ m 0 * m (i+1) := by
    induction i with
    | zero => exact le_of_eq (mul_comm _ _)
    | succ i ih =>
      by_cases hz : m i = 0
      · have ha := hc i
        rw [hz, zero_mul] at ha
        have he := sq_eq_zero_iff.mp (le_antisymm ha (sq_nonneg _))
        rw [he, mul_zero]
        exact mul_nonneg (hm _) (hm _)
      · apply le_of_mul_le_mul_left _ ((hm i).lt_of_ne (Ne.symm hz))
        calc
          _ = m (i+1) * (m 1 * m i) := by ring
          _ ≤ m (i+1) * (m 0 * m (i+1)) := mul_le_mul_of_nonneg_left ih (hm _)
          _ = m 0 * m (i+1)^2 := by ring
          _ ≤ m 0 * (m i * m (i+2)) := mul_le_mul_of_nonneg_left (hc i) (hm _)
          _ = _ := by ring
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (m 1) (k+1)]
    refine (mul_le_mul_of_nonneg_left ih (hm _)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (ratio (k+1)) (pow_nonneg (hm 0) k)).trans_eq
      (by rw [← mul_assoc, ← pow_succ])

variable {X₀ : Type} [Fintype X₀]

/-- The ordinary complex inner product, conjugate-linear in its first variable. -/
def pairing (f g : X₀ → ℂ) : ℂ := dotProduct (star f) g

theorem pairing_self (f : X₀ → ℂ) : pairing f f = ((∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [pairing, dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
    Complex.sq_norm, ← Complex.mul_conj]
  exact Fintype.sum_congr _ _ fun x ↦ mul_comm _ _

theorem norm_pairing_self (f : X₀ → ℂ) : ‖pairing f f‖ = ∑ x, ‖f x‖ ^ 2 := by
  rw [pairing_self, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)]

theorem pairing_cauchy (f g : X₀ → ℂ) :
    ‖pairing f g‖ ^ 2 ≤ (∑ x, ‖f x‖ ^ 2) * ∑ x, ‖g x‖ ^ 2 := by
  simpa only [pairing, dotProduct, Pi.star_apply, norm_star] using
    norm_sum_mul_sq_le univ (star f) g

theorem pairing_adj (A : Op X₀) (f g : X₀ → ℂ) :
    pairing (A *ᵥ f) g = pairing f (star A *ᵥ g) := by
  rw [pairing, pairing, Matrix.star_mulVec, Matrix.star_eq_conjTranspose,
    Matrix.dotProduct_mulVec]

theorem pairing_add (f g h : X₀ → ℂ) : pairing f (g+h) = pairing f g + pairing f h :=
  dotProduct_add _ _ _

theorem pairing_smul (a : ℂ) (f g : X₀ → ℂ) : pairing f (a • g) = a * pairing f g :=
  dotProduct_smul _ _ _

variable [DecidableEq X₀]

theorem unitary_energy {U : Op X₀} (hU : U ∈ unitary (Op X₀)) (f : X₀ → ℂ) :
    (∑ x, ‖(U *ᵥ f) x‖ ^ 2) = ∑ x, ‖f x‖ ^ 2 := by
  rw [← norm_pairing_self, ← norm_pairing_self f, pairing_adj, Matrix.mulVec_mulVec,
    Unitary.star_mul_self_of_mem hU, Matrix.one_mulVec]

/-- Absolute matrix coefficient as a seminorm on all matrices. -/
def coefficient (f : X₀ → ℂ) : Seminorm ℂ (Op X₀) :=
  Seminorm.of (fun A ↦ ‖pairing f (A *ᵥ f)‖)
    (fun A B ↦ by rw [Matrix.add_mulVec, pairing_add]; exact norm_add_le _ _)
    (fun a A ↦ by rw [Matrix.smul_mulVec, pairing_smul, norm_mul])

omit [DecidableEq X₀] in
theorem coefficient_apply (f : X₀ → ℂ) (A : Op X₀) :
    coefficient f A = ‖pairing f (A *ᵥ f)‖ := rfl

theorem moment_even_pair (V : Op X₀) (f : X₀ → ℂ) (k l : ℕ) :
    pairing (((star V * V)^k) *ᵥ f) (((star V * V)^l) *ᵥ f) =
      pairing f (((star V * V)^(k+l)) *ᵥ f) := by
  rw [pairing_adj, star_pow, star_mul, star_star, Matrix.mulVec_mulVec, ← pow_add]

theorem moment_odd_pair (V : Op X₀) (f : X₀ → ℂ) (k l : ℕ) :
    pairing (V *ᵥ ((star V * V)^k *ᵥ f)) (V *ᵥ ((star V * V)^l *ᵥ f)) =
      pairing f (((star V * V)^(k+l+1)) *ᵥ f) := by
  rw [pairing_adj, Matrix.mulVec_mulVec _ (star V) V, Matrix.mulVec_mulVec,
    ← pow_succ', moment_even_pair, Nat.add_assoc]

theorem moment_logconvex (V : Op X₀) (f : X₀ → ℂ) (i : ℕ) :
    coefficient f ((star V * V)^(i+1)) ^ 2 ≤
      coefficient f ((star V * V)^i) * coefficient f ((star V * V)^(i+2)) := by
  obtain ⟨k,hk⟩ : ∃ k, i = k + k ∨ i = k + k + 1 := ⟨i / 2, by omega⟩
  rcases hk with rfl | rfl
  · have he := pairing_cauchy ((star V * V)^k *ᵥ f) ((star V * V)^(k+1) *ᵥ f)
    rw [← norm_pairing_self, ← norm_pairing_self, moment_even_pair, moment_even_pair,
      moment_even_pair, show k + (k+1) = k+k+1 by omega,
      show (k+1) + (k+1) = k+k+2 by omega] at he
    exact he
  · have he := pairing_cauchy (V *ᵥ ((star V * V)^k *ᵥ f))
      (V *ᵥ ((star V * V)^(k+1) *ᵥ f))
    rw [← norm_pairing_self, ← norm_pairing_self, moment_odd_pair, moment_odd_pair,
      moment_odd_pair, show k + (k+1) + 1 = k+k+1+1 by omega,
      show (k+1) + (k+1) + 1 = k+k+1+2 by omega] at he
    exact he

theorem moment_power (V : Op X₀) (f : X₀ → ℂ) (k : ℕ) :
    (∑ x, ‖(V *ᵥ f) x‖ ^ 2) ^ (k+1) ≤
      (∑ x, ‖f x‖ ^ 2) ^ k * coefficient f ((star V * V)^(k+1)) := by
  have h := log_convex_power (fun i ↦ coefficient f ((star V * V)^i))
    (fun _ ↦ apply_nonneg _ _) (moment_logconvex V f) k
  have h₀ : coefficient f 1 = ∑ x, ‖f x‖ ^ 2 := by
    rw [coefficient_apply, Matrix.one_mulVec, norm_pairing_self]
  have h₁ : coefficient f (star V * V) = ∑ x, ‖(V *ᵥ f) x‖ ^ 2 := by
    rw [coefficient_apply, ← Matrix.mulVec_mulVec, ← pairing_adj, norm_pairing_self]
  rw [pow_one, h₁, pow_zero, h₀] at h
  exact h

end Odd4.Finite
