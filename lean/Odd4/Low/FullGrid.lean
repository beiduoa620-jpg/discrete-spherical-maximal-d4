module

public import Odd4.Low.Sublattice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The complete grid multiplier and the positive maximal estimate

Summing all rational modulations annihilates the offsets outside `sℤ⁴`.
At time zero the remaining kernel is positive and bounded by a cube
average with stride `s`. Its mass is at least one.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite ZMod

def fullGrid (R : ℕ) (t : ℤ) (s : ℕ) [NeZero s] (ξ : RealVec) : ℂ :=
  ∑ b : Vec s, W4 R t (frequency b - ξ)

def gridAct (R : ℕ) (t : ℤ) (s : ℕ) [NeZero s] {N : ℕ} [NeZero N]
    (f : Vec N → ℂ) : Vec N → ℂ :=
  action (fun ξ => fullGrid R t s (frequency ξ)) f

variable {s R N : ℕ} [NeZero s] [NeZero N]

theorem sum_pairPhase (s : ℕ) [NeZero s] (v : Point) :
    ∑ b : Vec s, pairPhase (frequency b) v =
      if reduce s v = 0 then (s : ℂ) ^ 4 else 0 := by
  simp only [pairPhase_frequency, dotProduct_comm _ (reduce s v), sum_char_dot]

theorem fullGrid_eq (R : ℕ) (t : ℤ) (s : ℕ) [NeZero s] (ξ : RealVec) :
    fullGrid R t s ξ = (s : ℂ) ^ 4 * (∑ w ∈ cube (4 * R / s),
      (window R (dilate s w) : ℂ) * phase R t (Q (dilate s w)) *
        pairPhase (-ξ) (dilate s w)) / (R : ℂ) ^ 4 := by
  unfold fullGrid
  simp only [W4_eq, sub_eq_add_neg, pairPhase_add, ← sum_div]
  rw [sum_comm, ← sum_reduce_zero s (4 * R) (fun v =>
    (window R v : ℂ) * phase R t (Q v) * pairPhase (-ξ) v), mul_sum, sum_filter]
  refine congrArg (· / (R : ℂ) ^ 4) (sum_congr rfl fun v _ => ?_)
  rw [← mul_sum, ← sum_mul, sum_pairPhase]
  split <;> ring

theorem gridAct_eq (R : ℕ) (t : ℤ) (s : ℕ) [NeZero s] (f : Vec N → ℂ) (x : Vec N) :
    gridAct R t s f x = (s : ℂ) ^ 4 * (∑ w ∈ cube (4 * R / s),
      (window R (dilate s w) : ℂ) * phase R t (Q (dilate s w)) *
        f (x - stride s N w)) / (R : ℂ) ^ 4 := by
  have he : gridAct R t s f x = ∑ b : Vec s, waveOn R t (frequency b) f x := by
    simpa only [one_mul, gridAct, fullGrid, waveOn] using
      action_sum univ (fun (b : Vec s) (ξ : Vec N) => W4 R t (frequency b - frequency ξ))
        (fun _ => 1) f x
  rw [he]
  simp only [waveOn_eq, ← sum_div, stride_apply]
  rw [sum_comm, ← sum_reduce_zero s (4 * R) (fun v =>
    (window R v : ℂ) * phase R t (Q v) * f (x - reduce N v)), mul_sum, sum_filter]
  refine congrArg (· / (R : ℂ) ^ 4) (sum_congr rfl fun v _ => ?_)
  rw [← sum_mul, ← mul_sum, sum_pairPhase]
  split <;> ring

@[simp] theorem phase_time_zero (R : ℕ) (m : ℤ) : phase R 0 m = 1 := by simp [phase]
@[simp] theorem pairPhase_zero (v : Point) : pairPhase 0 v = 1 := by simp [pairPhase]
@[simp] theorem pairPhase_norm (ξ : RealVec) (v : Point) : ‖pairPhase ξ v‖ = 1 := by
  rw [pairPhase, norm_osc]

theorem fullGrid_mass_lower (hR : 0 < R) (s : ℕ) [NeZero s] :
    1 ≤ ‖fullGrid R 0 s 0‖ := by
  rw [fullGrid_eq]
  simp only [phase_time_zero, mul_one, neg_zero, pairPhase_zero, ← Complex.ofReal_sum]
  rw [norm_div, norm_pow, Complex.norm_natCast, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ =>
      (window_bounds _ _).1), le_div_iff₀ (by positivity), one_mul]
  exact window_lattice_lower _ _

theorem gridAct_pointwise (hs : s ≤ R) (f : Vec N → ℂ) (x : Vec N) (t : ℤ) :
    ‖gridAct R t s f x‖ ≤
      9 ^ 4 * cubeAvg (stride s N) (fun _ => 4 * R / s) (fun y => ‖f y‖) x := by
  have hr := (Nat.pos_of_ne_zero (NeZero.ne s)).trans_le hs
  rw [gridAct_eq, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast, cubeAvg, cubeKernel_sum]
  have ht (w : Point) (_ : w ∈ cube (4 * R / s)) :
      ‖(window R (dilate s w) : ℂ) * phase R t (Q (dilate s w)) * f (x - stride s N w)‖ ≤
        ‖f (x - stride s N w)‖ := by
    rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (window_bounds _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (window_bounds _ _).2
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum ht)) (by positivity))
    (by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (card_cube_real_pos _)]
  have h := mul_le_mul_of_nonneg_right (upper_lattice_card hs)
    (sum_nonneg (s := cube (4 * R / s)) fun w _ => norm_nonneg (f (x - stride s N w)))
  exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))

/-- At time zero the positive kernel controls one term of the maximal
comparison. The same estimate without decay holds for complex times. -/
theorem gridAct_positive_energy (s : ℕ) [NeZero s] (R : Vec N → ℕ)
    (E : Finset (Vec N)) (hs : ∀ x ∈ E, s ≤ R x) (f : Vec N → ℂ) (t : ℤ) :
    ∑ x ∈ E, ‖gridAct (R x) t s f x‖ ^ 2 ≤
      (9 ^ 4 * 34 : ℝ) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  let r (x : Vec N) := 4 * R x / s
  let F (x : Vec N) := ‖f x‖
  let g := cubeAvg (stride s N) r F
  have he (x : Vec N) : g x = cubeAvg (stride s N)
      (fun _ => 4 * R x / s) (fun y => ‖f y‖) x := rfl
  calc
    _ ≤ ∑ x ∈ E, (9 ^ 4 * g x) ^ 2 := by
      refine sum_le_sum fun x hx => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [he]
      exact gridAct_pointwise (hs x hx) f x t
    _ ≤ _ := by
      simp only [mul_pow, ← mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
        (cubeAvg_energy (stride s N) r F (fun _ => norm_nonneg _))

end Odd4.Low
