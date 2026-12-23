module

public import Odd4.Averages
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Large

/-!
# Squared estimates for finite sums of operators

These elementary inequalities are used for the telescoping coordinate
phases, the frequency sum, and the denominator sum. The coefficients can
depend on the output point. Only a uniform majorant enters the bound.
-/

variable {X Y I : Type*}

/-- Weighted Cauchy–Schwarz, allowing zero weights. -/
theorem weighted_point (S : Finset I) (w : I → ℝ) (h : I → ℂ) (r : I → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hr : ∀ i ∈ S, ‖h i‖ ^ 2 ≤ w i * r i)
    (hr0 : ∀ i ∈ S, 0 ≤ r i) :
    ‖∑ i ∈ S, h i‖ ^ 2 ≤ (∑ i ∈ S, w i) * (∑ i ∈ S, r i) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans
    (sum_sq_le_sum_mul_sum_of_sq_le_mul S hw hr0 hr)

theorem sum_energy_le (E : Finset X) (S : Finset I) (w : I → ℝ) (g : I → X → ℂ)
    (r : I → X → ℝ) (b : I → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hr0 : ∀ i ∈ S, ∀ x ∈ E, 0 ≤ r i x)
    (hp : ∀ i ∈ S, ∀ x ∈ E, ‖g i x‖ ^ 2 ≤ w i * r i x)
    (hb : ∀ i ∈ S, ∑ x ∈ E, r i x ≤ b i) :
    ∑ x ∈ E, ‖∑ i ∈ S, g i x‖ ^ 2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, b i := by
  calc
    _ ≤ ∑ x ∈ E, (∑ i ∈ S, w i) * ∑ i ∈ S, r i x :=
      sum_le_sum fun x hx => weighted_point S w (fun i => g i x) (fun i => r i x)
        hw (fun i hi => hp i hi x hx) (fun i hi => hr0 i hi x hx)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm (s := E)]
      exact mul_le_mul_of_nonneg_left (sum_le_sum hb) (sum_nonneg hw)

/-- If each `g i` has squared energy at most `w i ^ 2 * K`, the sum has
squared energy at most `(∑ i, w i) ^ 2 * K`. -/
theorem sum_weighted (E : Finset X) (S : Finset I) (w : I → ℝ)
    (g : I → X → ℂ) (K : ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hb : ∀ i ∈ S, ∑ x ∈ E, ‖g i x‖ ^ 2 ≤ w i ^ 2 * K) :
    ∑ x ∈ E, ‖∑ i ∈ S, g i x‖ ^ 2 ≤ (∑ i ∈ S, w i) ^ 2 * K := by
  let r : I → X → ℝ := fun i x => ‖g i x‖ ^ 2 / w i
  rw [sq, mul_assoc, show (∑ i ∈ S, w i) * K = ∑ i ∈ S, w i * K from sum_mul ..]
  refine sum_energy_le E S w g r (fun i => w i * K) hw ?_ ?_ ?_
  · exact fun i hi x _ => div_nonneg (sq_nonneg _) (hw i hi)
  · intro i hi x hx
    dsimp only [r]
    rcases (hw i hi).eq_or_lt with h | h
    · have hz := (single_le_sum (f := fun y => ‖g i y‖ ^ 2)
        (fun y _ => sq_nonneg _) hx).trans (hb i hi)
      simpa only [← h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] using hz
    · rw [mul_div_cancel₀ _ h.ne']
  · intro i hi
    dsimp only [r]
    rw [← sum_div]
    rcases (hw i hi).eq_or_lt with h | h
    · rw [← h, div_zero, zero_mul]
    · rw [div_le_iff₀ h]
      exact (hb i hi).trans_eq (by ring)

theorem sum_constant (E : Finset X) (S : Finset I) (g : I → X → ℂ)
    (K : ℝ) (hb : ∀ i ∈ S, ∑ x ∈ E, ‖g i x‖ ^ 2 ≤ K) :
    ∑ x ∈ E, ‖∑ i ∈ S, g i x‖ ^ 2 ≤ (S.card : ℝ) ^ 2 * K := by
  simpa only [sum_const, nsmul_eq_mul, mul_one] using
    sum_weighted E S (fun _ => 1) g K (fun _ _ => zero_le_one)
      (fun i hi => by simpa only [one_pow, one_mul] using hb i hi)

theorem two_term_bound (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- The hypothesis is stable under all pointwise contractions of the input. -/
def Controls (E : Finset X) (S : Finset Y) (M : X → Y → ℂ) (F : Y → ℂ) (K : ℝ) : Prop :=
  ∀ g : Y → ℂ, (∀ y ∈ S, ‖g y‖ ≤ ‖F y‖) →
    ∑ x ∈ E, ‖∑ y ∈ S, M x y * g y‖ ^ 2 ≤ K

theorem Controls.nonneg {E : Finset X} {S : Finset Y} {M : X → Y → ℂ} {F : Y → ℂ}
    {K : ℝ} (h : Controls E S M F K) : 0 ≤ K :=
  (sum_nonneg (fun _ _ => sq_nonneg _)).trans (h F (fun _ _ => le_rfl))

theorem Controls.scale {E : Finset X} {S : Finset Y} {M : X → Y → ℂ} {F : Y → ℂ}
    {K : ℝ} (h : Controls E S M F K) (g : Y → ℂ) {c : ℝ} (hc : 0 < c)
    (hg : ∀ y ∈ S, ‖g y‖ ≤ c * ‖F y‖) :
    ∑ x ∈ E, ‖∑ y ∈ S, M x y * g y‖ ^ 2 ≤ c ^ 2 * K := by
  have hb := h (fun y => g y / (c : ℂ)) (by
    intro y hy
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, div_le_iff₀ hc, mul_comm]
    exact hg y hy)
  simp only [← mul_div_assoc, ← sum_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc, div_pow] at hb
  exact (div_le_iff₀ (sq_pos_of_pos hc)).mp hb |>.trans_eq (mul_comm _ _)

end Odd4.Large
