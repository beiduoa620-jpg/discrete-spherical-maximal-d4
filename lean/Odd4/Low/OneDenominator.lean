module

public import Odd4.Low.Expansion
public import Odd4.Large.Sums
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One denominator on the finite quotient

At fixed `t` the output phases depend on the pointwise choice of squared
radius, and the quadratic convolution does not. Its estimate has a fourth
power of `1+q*time t/R`. The sixth power of decay of the coefficient absorbs
this loss before summation in `t`.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite ZMod

theorem time_power_summable {b : ℝ} (hb : b < -1) :
    Summable (fun t : ℤ => time t ^ b) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hb)
  rw [summable_int_iff_summable_nat_and_neg]
  simpa only [time, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast,
    Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ), and_self] using h

theorem gain_summable : Summable gain :=
  time_power_summable (by norm_num : (-7 / 4 : ℝ) < -1)

def gainMass : ℝ := ∑' t, gain t
theorem gainMass_nonneg : 0 ≤ gainMass := tsum_nonneg fun t => (gain_pos t).le

theorem sum_gain_le (I : Finset ℤ) : ∑ t ∈ I, gain t ≤ gainMass :=
  gain_summable.sum_le_tsum I (fun t _ => (gain_pos t).le)

variable {N q R : ℕ} [NeZero N]

/-- The choice of `n x` may also vary with the time and denominator. -/
theorem qOn_energy (hR : 64 ≤ R) (q : ℕ) [NeZero q] (t : ℤ)
    (E : Finset (Vec N)) (n : Vec N → ℕ) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖qOn R q t (n x) f x‖ ^ 2 ≤
      (4 / (q : ℝ) * (gridCost * gain t * (1 + q * time t / R) ^ 4)) ^ 2 *
        ∑ x, ‖f x‖ ^ 2 := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let K := (4 / (q : ℝ) ^ 2 * (gridCost * gain t * (1 + q * time t / R) ^ 4)) ^ 2 *
    ∑ x, ‖f x‖ ^ 2
  let g (a : (ZMod q)ˣ) (x : Vec N) :=
    stdAddChar ((n x : ZMod q) * -(a : ZMod q)) * unitOn R t a f x
  have hb (a : (ZMod q)ˣ) (_ : a ∈ univ) : ∑ x ∈ E, ‖g a x‖ ^ 2 ≤ K := by
    simp only [g, norm_mul, AddChar.norm_apply, one_mul]
    exact (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans (unitOn_energy hR t a f)
  simp only [qOn, dite_eq_right (NeZero.ne q)]
  refine (Large.sum_constant E univ g K hb).trans ?_
  rw [card_univ]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (units_card_le q) 2)
    (by dsimp only [K]; positivity : 0 ≤ K)).trans_eq ?_
  dsimp only [K]
  field_simp

theorem weight_amplitude {W : Weights} {A : ℝ} (hW : WeightLaws W A)
    (hR : 64 ≤ R) (hq : 1 ≤ q) (hq' : q ≤ 2 * R)
    {t : ℤ} (ht : t ∈ freq R) :
    ‖W.H R q t‖ * (1 + q * time t / R) ^ 4 ≤ 81 * A := by
  have hA : 0 < A := zero_lt_one.trans_le hW.one_le
  have hr : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hq'' : (q : ℝ) ≤ 2 * R := by exact_mod_cast hq'
  have htime := time_pos t
  have he : 1 + q * time t / R ≤ 3 * (1 + q * |(t : ℝ)| / R) := by
    unfold time
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (abs_nonneg (t : ℝ))]
  have hbase : 1 ≤ 1 + q * |(t : ℝ)| / R := le_add_of_nonneg_right (by positivity)
  refine (mul_le_mul (hW.decay R q hR hq hq' t ht)
    (pow_le_pow_left₀ (by positivity) he 4) (by positivity) (by positivity)).trans ?_
  rw [mul_pow (3 : ℝ), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ = 81 * A * (1 + q * |(t : ℝ)| / R) ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (by decide)) (by positivity)

def denominatorCost (A : ℝ) := 324 * A * gridCost * gainMass

theorem denominatorCost_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ denominatorCost A :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) gridCost_pos.le) gainMass_nonneg

theorem finiteD_energy {W : Weights} {A : ℝ} (hW : WeightLaws W A)
    (hR : 64 ≤ R) (hq : 1 ≤ q) (hq' : q ≤ 2 * R)
    (E : Finset (Vec N)) (n : Vec N → ℕ)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖finiteD W R q (n x) f x‖ ^ 2 ≤
      (denominatorCost A / (q : ℝ)) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  have hA : 0 < A := zero_lt_one.trans_le hW.one_le
  have hg := gridCost_pos
  let w (t : ℤ) := 324 * A * gridCost / (q : ℝ) * gain t
  let F (t : ℤ) (x : Vec N) :=
    W.H R q t * phase R t (-(n x : ℤ)) * qOn R q t (n x) f x
  have hw (t : ℤ) (_ : t ∈ freq R) : 0 ≤ w t :=
    mul_nonneg (by positivity) (gain_pos _).le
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
      _ = (‖W.H R q t‖ * (1 + q * time t / R) ^ 4) *
          (4 / (q : ℝ) * gridCost * gain t) := by ring
      _ ≤ 81 * A * (4 / (q : ℝ) * gridCost * gain t) :=
        mul_le_mul_of_nonneg_right (weight_amplitude hW hR hq hq' ht) (by positivity)
      _ = _ := by dsimp only [w]; ring
  have hsum : ∑ t ∈ freq R, w t ≤ denominatorCost A / (q : ℝ) := by
    dsimp only [w, denominatorCost]
    rw [← mul_sum, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_gain_le _) (by positivity)) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ x ∈ E, ‖∑ t ∈ freq R, F t x‖ ^ 2 := by
      refine sum_le_sum fun x hx => ?_
      rw [finiteD_eq_sum hW hR hq hq', norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (scaleCoeff_le_one (hn x hx).1 (hn x hx).2)) 2
    _ ≤ _ := (Large.sum_weighted E _ w F _ hw hb).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hw) hsum _)
        (sum_nonneg (fun _ _ => sq_nonneg _)))

end Odd4.Low
