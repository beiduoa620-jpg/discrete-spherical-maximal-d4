module

public import Odd4.Large.LocalSums
public import Odd4.Low.Statement
public import Odd4.Geometry.Statement

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Assembly

/-!
# Cutting the input at the two heights used on polynomial pieces

All estimates are local to the padded input box. We define the high
part there, extend it by zero and subtract it from the full input.
This choice keeps the global low-denominator term unchanged.
-/

open Odd4.Large Odd4.Low Odd4.Recovery

variable {R : ℕ} {a M : ℝ} {F : Point → ℝ}

def toC (F : Point → ℝ) (y : Point) : ℂ := F y

@[simp] theorem norm_toC (F : Point → ℝ) (y : Point) : ‖toC F y‖ = |F y| :=
  Complex.norm_real _ |>.trans (Real.norm_eq_abs _)

theorem norm_toC_of_nonneg (hF : ∀ y, 0 ≤ F y) (y : Point) : ‖toC F y‖ = F y := by
  rw [norm_toC, abs_of_nonneg (hF y)]

theorem avgR_nonneg (hF : ∀ y, 0 ≤ F y) (n : ℕ) (x : Point) : 0 ≤ avgR n F x :=
  div_nonneg (sum_nonneg fun _ _ => hF _) (card_sphere_pos _).le

theorem norm_avg_real (hF : ∀ y, 0 ≤ F y) (n : ℕ) (x : Point) :
    ‖avg n (toC F) x‖ = avgR n F x := by
  have he : avg n (toC F) x = (avgR n F x : ℂ) := by
    simp only [avg,avgR,toC,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (avgR_nonneg hF n x)]

theorem avgR_add (F G : Point → ℝ) (n : ℕ) (x : Point) :
    avgR n (F + G) x = avgR n F x + avgR n G x := by
  simp only [avgR, Pi.add_apply, sum_add_distrib,add_div]

theorem L_sub (W : Weights) (R n : ℕ) (F G : Point → ℝ) (x : Point) :
    L W R n (toC (F - G)) x = L W R n (toC F) x - L W R n (toC G) x := by
  simp only [L,D,toC,Pi.sub_apply,Complex.ofReal_sub,mul_sub,sum_sub_distrib]

def high (R : ℕ) (a M : ℝ) (F : Point → ℝ) (y : Point) : ℝ :=
  if y ∈ pad R ∧ M / (R : ℝ) ^ (2-a) < F y then F y else 0

def low (R : ℕ) (a M : ℝ) (F : Point → ℝ) := F - high R a M F

def omitAt (z : Point) (G : Point → ℝ) (y : Point) := if y = z then 0 else G y

lemma high_bounds (hF : ∀ y, 0 ≤ F y) (y : Point) :
    0 ≤ high R a M F y ∧ high R a M F y ≤ F y := by
  unfold high
  split <;> simp [hF]

lemma low_bounds (hF : ∀ y, 0 ≤ F y) (y : Point) :
    0 ≤ low R a M F y ∧ low R a M F y ≤ F y :=
  ⟨sub_nonneg.mpr (high_bounds hF y).2, sub_le_self _ (high_bounds hF y).1⟩

lemma low_small (hM : 0 ≤ M) {y : Point} (hy : y ∈ pad R) :
    low R a M F y ≤ M / (R : ℝ) ^ (2-a) := by
  rw [low, Pi.sub_apply, high]
  split
  · rw [sub_self]
    positivity
  · rename_i h
    rw [sub_zero]
    exact le_of_not_gt fun h' => h ⟨hy,h'⟩

lemma omit_bounds {G : Point → ℝ} (hG : ∀ y, 0 ≤ G y) (z y : Point) :
    0 ≤ omitAt z G y ∧ omitAt z G y ≤ G y := by
  unfold omitAt
  split <;> simp [hG]

lemma high_mass (hr : 0 < R) (hM : 0 < M) (hF : ∀ y, 0 ≤ F y)
    (hf : ∑ y ∈ pad R, F y ^ 2 ≤ M ^ 2) :
    ∑ y ∈ pad R, high R a M F y ≤ (R : ℝ) ^ (2-a) * M := by
  have ht : (0 : ℝ) < (R : ℝ) ^ (2-a) := by positivity
  apply (mul_le_mul_iff_right₀ (div_pos hM ht)).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ y ∈ pad R, F y ^ 2 := by
      apply sum_le_sum
      intro y _
      rw [high]
      split
      · rename_i h
        exact (mul_le_mul_of_nonneg_right h.2.le (hF y)).trans_eq (sq _).symm
      · simp [sq_nonneg]
    _ ≤ M ^ 2 := hf
    _ = _ := by field_simp

lemma energy_smaller {G : Point → ℝ} (hG : ∀ y, 0 ≤ G y ∧ G y ≤ F y)
    (hf : ∑ y ∈ pad R, F y ^ 2 ≤ M ^ 2) :
    ∑ y ∈ pad R, G y ^ 2 ≤ M ^ 2 :=
  (sum_le_sum (fun y _ => pow_le_pow_left₀ (hG y).1 (hG y).2 2)).trans hf

lemma energy_complex {G : Point → ℝ} (hG : ∀ y, 0 ≤ G y ∧ G y ≤ F y)
    (hf : ∑ y ∈ pad R, F y ^ 2 ≤ M ^ 2) :
    ∑ y ∈ pad R, ‖toC G y‖ ^ 2 ≤ M ^ 2 := by
  simpa only [norm_toC,sq_abs] using energy_smaller hG hf

lemma high_zero {y : Point} (hy : y ∉ pad R) : high R a M F y = 0 :=
  ite_eq_right (fun h => hy h.1)


lemma high_L {K : ℝ} {W : Weights}
    (hk : HighInputEstimate W K) (hr : 64 ≤ R) (ha : (1 : ℝ)/4 ≤ a)
    {E : Finset Point} {n : Point → ℕ}
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x < 4 * R ^ 2)
    (hM : 0 < M) (hF : ∀ y, 0 ≤ F y) (hf : ∑ y ∈ pad R, F y ^ 2 ≤ M ^ 2) :
    ∑ x ∈ E, ‖L W R (n x) (toC (high R a M F)) x‖ ^ 2 ≤
      (K / (J R : ℝ)) ^ 2 * M ^ 2 := by
  have hr1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hz (y : Point) (hy : y ∉ pad R) : ‖toC (high R a M F) y‖ = 0 := by
    rw [norm_toC,high_zero hy,abs_zero]
  have hz2 (y : Point) (hy : y ∉ pad R) : ‖toC (high R a M F) y‖ ^ 2 = 0 := by
    rw [hz y hy]; norm_num
  apply hk R hr E n hn _ _ hM.le (summable_of_ne_finset_zero hz2) (summable_of_ne_finset_zero hz)
  · rw [tsum_eq_sum hz2]
    exact energy_complex (high_bounds hF) hf
  · rw [tsum_eq_sum hz]
    have hp : ∀ y, 0 ≤ high R a M F y := fun y => (high_bounds hF y).1
    simp_rw [norm_toC_of_nonneg hp]
    exact (high_mass (by omega) hM hF hf).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) hM.le)

lemma low_level {A : Fin 4 → Point} {l : Point} {c : ℤ}
    (hr : 0 < R) (hM : 0 ≤ M) (hF : ∀ y, 0 ≤ F y)
    (hl : Geometry.LevelBound R A l c a) (s : ℤ) :
    ∑ y ∈ pad R with quad A l c y = s, ‖toC (low R a M F) y‖ ^ 2 ≤
      M ^ 2 / (R : ℝ) ^ (1/8 : ℝ) := by
  have hR : 0 < (R : ℝ) := by positivity
  calc
    _ ≤ ∑ _y ∈ (pad R).filter (fun y => quad A l c y = s),
        (M / (R : ℝ) ^ (2-a)) ^ 2 := by
      apply sum_le_sum
      intro y hy
      rw [norm_toC_of_nonneg (fun z => (low_bounds hF z).1)]
      exact pow_le_pow_left₀ (low_bounds hF y).1 (low_small hM (mem_filter.mp hy).1) _
    _ ≤ (R : ℝ) ^ (4 - 2*a - 1/8 : ℝ) * (M / (R : ℝ) ^ (2-a)) ^ 2 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hl s) (sq_nonneg _)
    _ = _ := by
      rw [div_pow, ← Real.rpow_mul_natCast hR.le, Real.rpow_sub hR,
        show (2-a)*((2 : ℕ) : ℝ) = 4-2*a by push_cast; ring]
      field_simp

lemma omitted_mass (hr : 0 < R) (hM : 0 < M) (hF : ∀ y, 0 ≤ F y)
    (hf : ∑ y ∈ pad R, F y ^ 2 ≤ M ^ 2) (z : Point) :
    ∑ y ∈ pad R, omitAt z (high R a M F) y ≤ (R : ℝ) ^ (2-a) * M :=
  (sum_le_sum fun y _ => (omit_bounds (fun u => (high_bounds hF u).1) z y).2).trans
    (high_mass hr hM hF hf)


end Odd4.Assembly
