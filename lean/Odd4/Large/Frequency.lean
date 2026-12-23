module

public import Odd4.Large.Local
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Large

/-!
# Summing the phases at a large denominator

For `q > R/J²`, the inverse relative scale is at most `J²`. The
sixth-power decay absorbs the fourth power from the four telescoping
steps. We record the resulting polynomial loss in `J` explicitly.
-/

open Odd4.Low Odd4.Recovery

def tailCost : ℝ := ∑' t : ℤ, 1 / time t ^ 2

theorem tail_summable : Summable (fun t : ℤ => 1 / time t ^ 2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  have h' := (summable_nat_add_iff 1).mpr h
  apply Summable.of_nat_of_neg
  · simpa [time, add_comm] using h'
  · simpa [time, add_comm] using h'

theorem tailCost_nonneg : 0 ≤ tailCost := tsum_nonneg fun _ => by positivity

theorem J_ge_one (R : ℕ) : (1 : ℝ) ≤ J R := by
  exact_mod_cast (show 1 ≤ J R by unfold J; omega)

theorem cut_lt_mul {R q : ℕ} (hq : smallCut R < q) :
    R < q * J R ^ 2 := by
  have hj : 0 < J R := by unfold J; omega
  exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < J R ^ 2)).mp hq

theorem time_le {R q : ℕ} (hr : 0 < R) (hq : smallCut R < q) (t : ℤ) :
    time t ≤ (J R : ℝ) ^ 2 * (1 + q * |(t : ℝ)| / R) := by
  have r : 0 < (R : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ (J R : ℝ) ^ 2 := one_le_pow₀ (J_ge_one R)
  have h2 : (R : ℝ) ≤ q * (J R : ℝ) ^ 2 := by exact_mod_cast (cut_lt_mul hq).le
  rw [time, mul_add, mul_one]
  refine add_le_add h1 ?_
  rw [← mul_div_assoc, le_div_iff₀ r]
  nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg (t : ℝ))]

theorem freq_cost {W : Weights} {A : ℝ} (hW : WeightLaws W A)
    {R q : ℕ} (hR : 64 ≤ R) (hq : smallCut R < q) (hq' : q ≤ 2 * R) :
    ∑ t ∈ freq R, ‖W.H R q t‖ * (16 * time t ^ 4) ≤
      16 * A * (J R : ℝ) ^ 12 * tailCost := by
  have h0 : 0 < R := by omega
  have h1 : 0 < q := by omega
  have hA : 0 ≤ A := zero_le_one.trans hW.one_le
  calc
    _ ≤ ∑ t ∈ freq R, 16 * A * (J R : ℝ) ^ 12 * (1 / time t ^ 2) := by
      refine sum_le_sum fun t ht => ?_
      have hpos := time_pos t
      apply (mul_le_mul_of_nonneg_right (hW.decay R q hR h1 hq' t ht)
        (by positivity : 0 ≤ 16 * time t ^ 4)).trans
      have hpow := pow_le_pow_left₀ hpos.le (time_le h0 hq t) 6
      rw [mul_pow, ← pow_mul] at hpow
      rw [div_mul_eq_mul_div, ← mul_div_assoc, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      exact (by convert mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 16 * A) using 1 <;> ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (tail_summable.sum_le_tsum _ (fun _ _ => by positivity))
        (by positivity)

theorem controls_weight {W : Weights} {A : ℝ} (hW : WeightLaws W A)
    {R q : ℕ} (hR : 64 ≤ R) (hq : smallCut R < q) (hq' : q ≤ 2 * R)
    {n : Point → ℕ} {E : Finset Point} (hE : ∀ x ∈ E, InBox R x)
    {F : Point → ℂ} {K : ℝ} (h : Controls E (pad R) (charKernel q n) F K) :
    Controls E (pad R) (weightKernel W R q n) F
      ((16 * A * (J R : ℝ) ^ 12 * tailCost) ^ 2 * K) := by
  intro g hg
  let u (t : ℤ) (x : Point) :=
    W.H R q t * ∑ y ∈ pad R, charKernel q n x y *
      phase R t (Q (x - y) - n x) * g y
  let cost (t : ℤ) := ‖W.H R q t‖ * (16 * time t ^ 4)
  have h0 (t : ℤ) (_ : t ∈ freq R) : 0 ≤ cost t := by unfold cost; positivity
  have hu (t : ℤ) (_ : t ∈ freq R) :
      ∑ x ∈ E, ‖u t x‖ ^ 2 ≤ cost t ^ 2 * K := by
    dsimp only [u, cost]
    simp only [norm_mul (W.H R q t), mul_pow, ← mul_sum, mul_assoc]
    have hb := h.phase (by omega : 0 < R) hE (pad_cube R) t n g hg
    simp only [mul_pow, mul_assoc] at hb
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have heq (x : Point) :
      (∑ y ∈ pad R, weightKernel W R q n x y * g y) = ∑ t ∈ freq R, u t x := by
    simp only [weightKernel, hW.expand R q hR (by omega) hq', u, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  simp_rw [heq]
  exact (sum_weighted E (freq R) cost u K h0 hu).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg h0)
      (freq_cost hW hR hq hq') _) h.nonneg)

end Odd4.Large
