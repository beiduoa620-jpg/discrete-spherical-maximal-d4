module

public import Odd4.Low.MaxRows
import Mathlib.Tactic.Positivity

/-!
# Summing all lifts at one exact order

The criterion `RowBound` isolates the analytic estimate needed after the
split into a power of two and an odd part. The estimate below allows the
upper cutoff and the scalar coefficients to vary with the output point.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

variable {X Γ : Type*} [Fintype Γ]

def RowBound (E : Finset X) (z : X → Γ → ℂ) (K : ℝ) : Prop :=
  ∀ (u v : ℕ) [NeZero u] [NeZero v] (a : Γ → Vec u) (b : Γ → Vec v) (t : ℕ),
    t ∣ v → ∑ x ∈ E, rowMax a b (z x) t ^ 2 ≤ (1 / ((u : ℝ) * v)) ^ 2 * K

variable {s v M : ℕ} [NeZero s] [NeZero v] {E : Finset X} {n D : X → ℕ}
  {c : X → ℂ} {K : ℝ}

theorem order_energy (j : ℕ) (hv : Odd v) (hs : s = 2 ^ j * v)
    (z : X → Exact s → ℂ) (hn : ∀ x ∈ E, n x ≠ 0)
    (hc : ∀ x ∈ E, ‖c x‖ ≤ 1 / rho (n x)) (hD : ∀ x ∈ E, D x ≤ M)
    (hK : 0 ≤ K) (hz : RowBound E z K) :
    ∑ x ∈ E, ‖c x * orderRows (z x) (n x) (D x)‖ ^ 2 ≤
      (4 * min (Real.sqrt v.divisors.card) (harmonicMass (M / s)) / s) ^ 2 * K := by
  let m := min (Real.sqrt v.divisors.card) (harmonicMass (M / s))
  have hm : 0 ≤ m := le_min (Real.sqrt_nonneg _) (harmonicMass_nonneg _)
  let w (k : ℕ) := (2 * m) * (1 / ((↑(2 ^ (j + k) : ℕ) : ℝ) * v))
  let g (k : ℕ) (x : X) := c x * ∑ d ∈ oddLifts s (D x) k,
    denomRow (z x) (n x) (s * (2 ^ k * d))
  have hw (k : ℕ) (_ : k ∈ range (M + 1)) : 0 ≤ w k := by dsimp only [w]; positivity
  have hsum : ∑ k ∈ range (M + 1), w k ≤ 4 * m / s := by
    dsimp only [w]
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_inverse_two_mul j (M + 1) hs)
      (by positivity : 0 ≤ 2 * m)).trans_eq ?_
    ring
  have hg (k : ℕ) (_ : k ∈ range (M + 1)) :
      ∑ x ∈ E, ‖g k x‖ ^ 2 ≤ w k ^ 2 * K := by
    obtain ⟨a, b, hab⟩ := exists_odd_rows j k hv hs
    let I (x : X) := oddLifts s (D x) k
    have hI : ∀ x ∈ E, ∀ d ∈ I x,
        Odd d ∧ d ≤ M / s ∧ (2 ^ (j + k)).Coprime (v * d) := by
      intro x hx d hd
      obtain ⟨ho, hle, hcp⟩ := oddLifts_bound j k hv d hd
      exact ⟨ho, hle.trans (Nat.div_le_div_right (hD x hx)), hcp⟩
    have he (x : X) (hx : x ∈ E) :
        g k x = c x * ∑ d ∈ I x, liftRow a b (z x) (n x) d := by
      exact congrArg (c x * ·) (sum_congr rfl fun d hd => hab _ _ _ (hI x hx d hd).1)
    rw [sum_congr rfl (fun x hx => congrArg (fun u : ℂ => ‖u‖ ^ 2) (he x hx))]
    dsimp only [w, m]
    rw [mul_pow _ (1 / _), mul_assoc]
    rcases le_total (Real.sqrt v.divisors.card) (harmonicMass (M / s)) with h | h
    · rw [min_eq_left h]
      exact lift_uniform_energy hv a b z I hI hn hc (hz _ _ a b)
    · rw [min_eq_right h]
      exact lift_harmonic_energy hv a b z I hI hn hc (hz _ _ a b)
  calc
    _ = ∑ x ∈ E, ‖∑ k ∈ range (M + 1), g k x‖ ^ 2 := by
      refine sum_congr rfl fun x hx => ?_
      dsimp only [g]
      rw [orderRows_split (hD x hx), mul_sum]
    _ ≤ _ := (Large.sum_weighted E _ w g K hw hg).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hw) hsum 2) hK)

theorem order_energy_uniform (j : ℕ) (hv : Odd v) (hs : s = 2 ^ j * v)
    (z : X → Exact s → ℂ) (hn : ∀ x ∈ E, n x ≠ 0)
    (hc : ∀ x ∈ E, ‖c x‖ ≤ 1 / rho (n x)) (D : X → ℕ)
    (hK : 0 ≤ K) (hz : RowBound E z K) :
    ∑ x ∈ E, ‖c x * orderRows (z x) (n x) (D x)‖ ^ 2 ≤
      (4 * Real.sqrt v.divisors.card / s) ^ 2 * K := by
  refine (order_energy j hv hs z hn hc (D := D) (M := E.sup D)
    (fun _ hx => le_sup hx) hK hz).trans ?_
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ 2) hK
  · exact div_nonneg (mul_nonneg (by norm_num)
      (le_min (Real.sqrt_nonneg _) (harmonicMass_nonneg _))) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) (Nat.cast_nonneg _)

end Odd4.Low
