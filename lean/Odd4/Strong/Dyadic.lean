module

public import Odd4.Strong.Cut

/-!
# A dyadic layer argument for every real p greater than two

For a finite set of outputs choose a starting height t below half the smallest
positive value and an upper height 2^(N+1)t above every value. After the weak
estimate at the heights 2^i t, each input at y contributes a geometric sum
with ratio 2^(p−2), ending before the height ‖f y‖.
-/

@[expose] public section

noncomputable section

namespace Odd4.Strong

open Finset

variable {t p C : ℝ}

/-- Partial geometric sums are bounded by this factor times their largest term. -/
def factor (p : ℝ) : ℝ := (2 : ℝ) ^ (p-2) / ((2 : ℝ) ^ (p-2) - 1)

def cost (C p : ℝ) : ℝ := 4 ^ p * C * factor p

theorem factor_pos (hp : 2 < p) : 0 < factor p :=
  div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hp)))

theorem factor_step (hp : 2 < p) :
    factor p + (2 : ℝ) ^ (p-2) = factor p * (2 : ℝ) ^ (p-2) := by
  have h : 0 < (2 : ℝ) ^ (p-2) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hp))
  unfold factor
  field_simp
  ring

theorem one_le_factor (hp : 2 < p) : 1 ≤ factor p := by
  have h : 0 < (2 : ℝ) ^ (p-2) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hp))
  exact (one_le_div h).mpr (sub_le_self _ zero_le_one)

theorem cost_nonneg (hC : 0 ≤ C) (hp : 2 < p) : 0 ≤ cost C p :=
  mul_nonneg (mul_nonneg (by positivity) hC) (factor_pos hp).le

def level (t : ℝ) (i : ℕ) : ℝ := 2 ^ i * t

theorem level_pos (ht : 0 < t) (i : ℕ) : 0 < level t i := by unfold level; positivity

@[simp] theorem level_zero (t : ℝ) : level t 0 = t := by simp [level]

theorem level_succ (t : ℝ) (i : ℕ) : level t (i+1) = 2 * level t i := by
  rw [level, level, pow_succ', mul_assoc]

theorem sum_powers (hp : 2 < p) (ht : 0 < t) (N : ℕ) :
    (∑ i ∈ range (N+1), level t i ^ (p-2)) ≤ factor p * level t N ^ (p-2) := by
  induction N with
  | zero =>
    rw [sum_range_one]
    exact le_mul_of_one_le_left (Real.rpow_pos_of_pos (level_pos ht _) _).le (one_le_factor hp)
  | succ n ih =>
    rw [sum_range_succ, level_succ, Real.mul_rpow (by norm_num) (level_pos ht n).le]
    exact (add_le_add_left ih _).trans_eq (by rw [← add_mul, factor_step hp, mul_assoc])

theorem sum_truncated (hp : 2 < p) (ht : 0 < t) {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    (∑ i ∈ range N, if level t i < a then level t i ^ (p-2) else 0) ≤
      factor p * a ^ (p-2) := by
  induction N with
  | zero =>
    rw [range_zero, sum_empty]
    exact mul_nonneg (factor_pos hp).le (Real.rpow_nonneg ha _)
  | succ n ih =>
    by_cases h : level t n < a
    · refine le_trans (b := ∑ i ∈ range (n+1), level t i ^ (p-2)) ?_ ?_
      · refine sum_le_sum fun i _ ↦ ?_
        split
        · exact le_rfl
        · exact (Real.rpow_pos_of_pos (level_pos ht i) _).le
      · exact (sum_powers hp ht n).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (level_pos ht _).le h.le (sub_pos.mpr hp).le) (factor_pos hp).le)
    · rw [sum_range_succ, ite_eq_right h, add_zero]
      exact ih

theorem input_sum (hp : 2 < p) (ht : 0 < t) (f : Point → ℂ) (N : ℕ) (y : Point) :
    (∑ i ∈ range N, level t i ^ (p-2) * ‖high f (level t i) y‖ ^ 2) ≤
      factor p * ‖f y‖ ^ p := by
  simp only [high_sq, mul_ite, mul_zero]
  rw [rpow_split hp (norm_nonneg _), ← mul_assoc]
  simpa only [sum_mul, ite_mul, zero_mul] using
    mul_le_mul_of_nonneg_right (sum_truncated hp ht (norm_nonneg (f y)) N) (sq_nonneg ‖f y‖)

theorem input_tsum (hp : 2 < p) (ht : 0 < t) {f : Point → ℂ}
    (hf : Summable (fun y ↦ ‖f y‖ ^ p)) (N : ℕ) :
    (∑ i ∈ range N, level t i ^ (p-2) * ∑' y, ‖high f (level t i) y‖ ^ 2) ≤
      factor p * ∑' y, ‖f y‖ ^ p := by
  have hs (i : ℕ) := high_summable hp (level_pos ht i) hf
  simpa only [tsum_mul_left] using
    sum_tsum_le (range N) (fun i y ↦ level t i ^ (p-2) * ‖high f (level t i) y‖ ^ 2)
      (fun i _ ↦ (hs i).mul_left _)
      (fun i _ _ ↦ mul_nonneg (Real.rpow_pos_of_pos (level_pos ht i) _).le (sq_nonneg _))
      (fun y ↦ factor p * ‖f y‖ ^ p) (hf.mul_left _)
      (fun y ↦ mul_nonneg (factor_pos hp).le (Real.rpow_nonneg (norm_nonneg _) _))
      (input_sum hp ht f N)

theorem choose_levels (E : Finset Point) (g : Point → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∃ t > 0, ∃ N : ℕ, ∀ x ∈ E, (g x = 0 ∨ 2*t < g x) ∧ g x ≤ 2 * level t N := by
  let S := E.filter fun x ↦ 0 < g x
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha,hmin⟩ := exists_min_image S g hs
    obtain ⟨b,hb,hmax⟩ := exists_max_image S g hs
    have hpa := (mem_filter.mp ha).2
    let t := g a / 4
    have ht : 0 < t := by unfold t; positivity
    obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (g b / t) (show 1 < (2 : ℝ) by norm_num)
    refine ⟨t, ht, N, fun x hx ↦ ?_⟩
    rcases (hg x).eq_or_lt with h | h
    · exact ⟨Or.inl h.symm, h.symm.le.trans (mul_nonneg (by norm_num) (level_pos ht N).le)⟩
    · have hxS : x ∈ S := mem_filter.mpr ⟨hx,h⟩
      have h₁ : 2*t < g x := by unfold t; linarith [hmin _ hxS]
      have h₂ : g x ≤ level t N := (hmax _ hxS).trans ((div_lt_iff₀ ht).mp hN).le
      exact ⟨Or.inr h₁, h₂.trans (le_mul_of_one_le_left (level_pos ht N).le (by norm_num))⟩
  · refine ⟨1,one_pos,0,fun x hx ↦ ?_⟩
    have he : g x = 0 := (hg x).eq_of_not_lt (fun h ↦ hs ⟨x,mem_filter.mpr ⟨hx,h⟩⟩) |>.symm
    simp [he]

theorem cover (hp : 2 < p) (ht : 0 < t) {a : ℝ} (ha : 0 ≤ a)
    (hlo : a = 0 ∨ 2*t < a) (N : ℕ) (hhi : a ≤ 2 * level t N) :
    a ^ p ≤ ∑ i ∈ range N, if 2 * level t i < a then (4 * level t i) ^ p else 0 := by
  have hp0 : 0 < p := by linarith
  induction N with
  | zero =>
    rw [level_zero] at hhi
    have h := hlo.resolve_right (not_lt_of_ge hhi)
    rw [h, Real.zero_rpow hp0.ne', range_zero, sum_empty]
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : 2 * level t n < a
    · rw [ite_eq_left h]
      have he : a ≤ 4 * level t n := by rw [level_succ] at hhi; linarith
      refine (Real.rpow_le_rpow ha he hp0.le).trans (le_add_of_nonneg_left ?_)
      exact sum_nonneg fun i _ ↦ ite_nonneg (Real.rpow_nonneg
        (mul_nonneg (by norm_num) (level_pos ht i).le) _) le_rfl
    · rw [ite_eq_right h, add_zero]
      exact ih (le_of_not_gt h)

end Odd4.Strong
