module

public import Odd4.Low.CommonWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The common-weight approximation on a finite quotient

Subtract each denominator's principal contribution before summing in `q`.
Both the coefficient `W.c R` and the time cutoff are independent of the
rational frequency. Only the upper bound on the denominator depends on `t`.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

variable {R q N : ℕ} [NeZero N] {W : Weights} {A : ℝ}

def finiteL (W : Weights) (R n : ℕ) (f : Vec N → ℂ) (x : Vec N) : ℂ :=
  ∑ q ∈ Icc 1 (smallCut R), finiteD W R q n f x

def principal (W : Weights) (R n : ℕ) (f : Vec N → ℂ) (x : Vec N) : ℂ :=
  scaleCoeff R n * W.c R * ∑ t ∈ freq R,
    phase R t (-(n : ℤ)) * ∑ q ∈ Icc 1 (active R t), qOn R q t n f x

def commonError (W : Weights) (R q n : ℕ) (f : Vec N → ℂ) (x : Vec N) : ℂ :=
  scaleCoeff R n * ∑ t ∈ freq R,
    weightError W R q t * phase R t (-(n : ℤ)) * qOn R q t n f x

theorem principal_sum (W : Weights) (R n : ℕ) (f : Vec N → ℂ) (x : Vec N) :
    principal W R n f x =
      ∑ q ∈ Icc 1 (smallCut R), scaleCoeff R n * ∑ t ∈ freq R,
        (if q ≤ active R t then W.c R else 0) * phase R t (-(n : ℤ)) * qOn R q t n f x := by
  unfold principal
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have hs : Icc 1 (active R t) = (Icc 1 (smallCut R)).filter (fun q => q ≤ active R t) := by
    ext q
    simp only [mem_filter, mem_Icc]
    have := active_le (R := R) (t := t)
    omega
  rw [hs, sum_filter]
  refine sum_congr rfl fun q _ => ?_
  split <;> ring

theorem finiteL_sub_principal (hW : WeightLaws W A) (hR : 64 ≤ R)
    (n : ℕ) (f : Vec N → ℂ) (x : Vec N) :
    finiteL W R n f x - principal W R n f x =
      ∑ q ∈ Icc 1 (smallCut R), commonError W R q n f x := by
  rw [finiteL, principal_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hq₁, hq₂⟩ := mem_Icc.mp hq
  have : NeZero q := ⟨by omega⟩
  rw [finiteD_eq_sum hW hR hq₁ (by have := smallCut_le R; omega),
    commonError, ← mul_sub, ← sum_sub_distrib]
  simp only [weightError, sub_mul]

def comparisonFactor (A : ℝ) := 324 * A * gridCost

theorem comparisonFactor_nonneg (hA : 0 ≤ A) : 0 ≤ comparisonFactor A :=
  mul_nonneg (mul_nonneg (by norm_num) hA) gridCost_pos.le

theorem commonError_energy (hW : WeightLaws W A)
    (hR : 64 ≤ R) (hq : 1 ≤ q) (hq' : q ≤ smallCut R)
    (E : Finset (Vec N)) (n : Vec N → ℕ)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖commonError W R q (n x) f x‖ ^ 2 ≤
      (comparisonFactor A * halfMass / (Real.sqrt q * Real.sqrt R)) ^ 2 *
        ∑ x, ‖f x‖ ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  have hA := zero_lt_one.trans_le hW.one_le
  have hC := comparisonFactor_nonneg hA.le
  have hg := gridCost_pos
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  have hq₁ := Real.sqrt_pos_of_pos hq₀
  have hr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  let w (t : ℤ) := comparisonFactor A / (Real.sqrt q * Real.sqrt R) * halfGain t
  let F (t : ℤ) (x : Vec N) :=
    weightError W R q t * phase R t (-(n x : ℤ)) * qOn R q t (n x) f x
  have hw (t : ℤ) (_ : t ∈ freq R) : 0 ≤ w t :=
    mul_nonneg (by positivity) (halfGain_pos _).le
  have hb (t : ℤ) (ht : t ∈ freq R) :
      ∑ x ∈ E, ‖F t x‖ ^ 2 ≤ w t ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
    have ht₀ := time_pos t
    have ht₁ := gain_pos t
    simp only [F, norm_mul, norm_phase, mul_one, mul_pow, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left (qOn_energy hR q t E n f) (sq_nonneg _)).trans ?_
    rw [← mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2)
      (sum_nonneg (fun _ _ => sq_nonneg _))
    calc
      _ = (‖weightError W R q t‖ * (1 + q * time t / R) ^ 4) *
          (4 / (q : ℝ) * gridCost * gain t) := by ring
      _ ≤ 81 * A * Real.sqrt ((q : ℝ) * time t / R) * (4 / (q : ℝ) * gridCost * gain t) :=
        mul_le_mul_of_nonneg_right (weightError_bound hW hR hq hq' ht) (by positivity)
      _ = _ := by
        dsimp only [w, comparisonFactor, halfGain]
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul hq₀.le]
        field_simp
        rw [Real.sq_sqrt hq₀.le]
        ring
  have hsum : ∑ t ∈ freq R, w t ≤ comparisonFactor A * halfMass /
      (Real.sqrt q * Real.sqrt R) := by
    dsimp only [w]
    rw [← mul_sum, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_halfGain_le _) hC) (by positivity)
  calc
    _ ≤ ∑ x ∈ E, ‖∑ t ∈ freq R, F t x‖ ^ 2 := by
      refine sum_le_sum fun x hx => ?_
      rw [commonError, norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (scaleCoeff_le_one (hn x hx).1 (hn x hx).2)) 2
    _ ≤ _ := (Large.sum_weighted E _ w F _ hw hb).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hw) hsum _)
        (sum_nonneg (fun _ _ => sq_nonneg _)))

def comparisonCost (A : ℝ) := 2 * comparisonFactor A * halfMass

theorem comparisonCost_nonneg (hA : 0 ≤ A) : 0 ≤ comparisonCost A :=
  mul_nonneg (mul_nonneg (by norm_num) (comparisonFactor_nonneg hA)) halfMass_nonneg

theorem finiteL_comparison (hW : WeightLaws W A) (hR : 64 ≤ R)
    (E : Finset (Vec N)) (n : Vec N → ℕ)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖finiteL W R (n x) f x - principal W R (n x) f x‖ ^ 2 ≤
      (comparisonCost A / (J R : ℝ)) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  let w (q : ℕ) := comparisonFactor A * halfMass / (Real.sqrt q * Real.sqrt R)
  have hC := comparisonFactor_nonneg (zero_le_one.trans hW.one_le)
  have hM := halfMass_nonneg
  have hw (q : ℕ) (_ : q ∈ Icc 1 (smallCut R)) : 0 ≤ w q := by dsimp only [w]; positivity
  have hsum : ∑ q ∈ Icc 1 (smallCut R), w q ≤ comparisonCost A / (J R : ℝ) := by
    calc
      _ = comparisonFactor A * halfMass / Real.sqrt R *
          ∑ q ∈ Icc 1 (smallCut R), 1 / Real.sqrt (q : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun q _ => ?_
        dsimp only [w]
        ring
      _ ≤ comparisonFactor A * halfMass / Real.sqrt R * (2 * Real.sqrt (smallCut R)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_le _) (by positivity)
      _ = comparisonCost A * (Real.sqrt (smallCut R) / Real.sqrt R) := by
        unfold comparisonCost
        ring
      _ ≤ comparisonCost A * (1 / (J R : ℝ)) := mul_le_mul_of_nonneg_left
        (sqrt_smallCut_le (by omega)) (comparisonCost_nonneg (zero_le_one.trans hW.one_le))
      _ = _ := by ring
  simp only [finiteL_sub_principal hW hR]
  refine (Large.sum_weighted E _ w (fun q x => commonError W R q (n x) f x)
    (∑ x, ‖f x‖ ^ 2) hw (fun q hq =>
      commonError_energy hW hR (mem_Icc.mp hq).1 (mem_Icc.mp hq).2 E n hn f)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hw) hsum _)
    (sum_nonneg (fun _ _ => sq_nonneg _))

end Odd4.Low
