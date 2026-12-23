module

public import Odd4.Large.Blocks

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Large

/-!
# Transfer from a finite estimate

We allow an explicit power of `J R = 1 + ⌊log₂ R⌋`. For the large
denominators the norm cost is at most `transferCost A * J R ^ 24 / q`.
Only the exponent 24, not the size of the absolute constant, matters in
the choice of prime factors used later.
-/

open Odd4.Low Odd4.Recovery Odd4.Finite

def transferCost (A : ℝ) : ℝ := 16 * 16 * 9 ^ 6 * A * tailCost

theorem transferCost_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ transferCost A :=
  mul_nonneg (by positivity) tailCost_nonneg

theorem local_scalar {R n : ℕ} (hr : 0 < R) (hn : Admissible n) (hlo : R ^ 2 ≤ n) :
    ‖((R : ℂ) ^ 2 * ((sphere n).card : ℂ))⁻¹‖ ≤ ((R : ℝ) ^ 4)⁻¹ := by
  rw [norm_inv, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  apply inv_anti₀ (by positivity : (0 : ℝ) < (R : ℝ) ^ 4)
  have hh : (R : ℝ) ^ 2 ≤ (sphere n).card := by
    have hc := sphere_lower n hn
    exact_mod_cast (show R ^ 2 ≤ (sphere n).card by omega)
  exact (show (R : ℝ)^4 = R ^ 2 * (R : ℝ)^2 by ring).le.trans
    (mul_le_mul_of_nonneg_left hh (sq_nonneg _))

variable {R q : ℕ} {W : Weights} {A : ℝ} {n : Point → ℕ} {E : Finset Point}
  {F : Point → ℂ} {K : ℝ}

/-- The normalisation of `D` supplies the fourth power in the denominator. -/
theorem normalize (hW : WeightLaws W A) (hR : 64 ≤ R) (hq : 0 < q) (hq' : q ≤ 2 * R)
    (hE : ∀ x ∈ E, InBox R x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x ≤ 4 * R ^ 2)
    (h : Controls E (pad R) (weightKernel W R q n) F K) :
    ∑ x ∈ E, ‖D W R q (n x) F x‖ ^ 2 ≤ ((R : ℝ) ^ 4)⁻¹ ^ 2 * K := by
  have hr : 0 < R := by omega
  apply le_trans _ (mul_le_mul_of_nonneg_left (h F (fun _ _ => le_rfl)) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨had, hlo, hhi⟩ := hn x hx
  rw [D_local hW hR hq hq' (hE x hx) hhi, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (local_scalar hr had hlo) 2) (sq_nonneg _)

theorem transfer_algebra (hR : 0 < R) (hq : 0 < q) (hq' : q ≤ 2 * R) (hK : 0 ≤ K) :
    ((R : ℝ) ^ 4)⁻¹ ^ 2 * ((16 * A * (J R : ℝ) ^ 12 * tailCost) ^ 2 *
      (((labels R).card : ℝ) ^ 3 * ((q : ℝ) ^ 6 * K))) ≤
      (transferCost A * (J R : ℝ) ^ 24 / q) ^ 2 * K := by
  have hr : 0 < (R : ℝ) := by positivity
  have hq0 : 0 < (q : ℝ) := by positivity
  have hratio : (q : ℝ) ^ 8 ≤ (2 * (R : ℝ)) ^ 8 :=
    pow_le_pow_left₀ hq0.le (by exact_mod_cast hq') _
  have hl := pow_le_pow_left₀ (by positivity) (labels_card R) 3
  calc
    _ ≤ ((R : ℝ) ^ 4)⁻¹ ^ 2 * ((16 * A * (J R : ℝ) ^ 12 * tailCost) ^ 2 *
        ((9 ^ 4 * (J R : ℝ) ^ 8) ^ 3 * ((q : ℝ) ^ 6 * K))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl
              (by positivity)) (sq_nonneg _)) (sq_nonneg _)
    _ = ((q : ℝ)^8 / (2 * (R : ℝ))^8) *
        ((transferCost A * (J R : ℝ) ^ 24 / q) ^ 2 * K) := by
          unfold transferCost
          field_simp
          ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hratio)

/-- The finite-group hypothesis can vary with the input, as in (6.4). -/
theorem transfer [NeZero q] (hW : WeightLaws W A)
    (hR : 64 ≤ R) (hq : smallCut R < q) (hq' : q ≤ 2 * R)
    (hE : ∀ x ∈ E, InBox R x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x ≤ 4 * R ^ 2)
    (h : BlockBound R q E n F K) :
    ∑ x ∈ E, ‖D W R q (n x) F x‖ ^ 2 ≤
      (transferCost A * (J R : ℝ) ^ 24 / q) ^ 2 * K := by
  have hq0 : 0 < q := by omega
  exact (normalize hW hR hq0 hq' hE hn
    (controls_weight hW hR hq hq' hE (h.full hq hE))).trans
      (transfer_algebra (by omega) hq0 hq' h.nonneg)

end Odd4.Large
