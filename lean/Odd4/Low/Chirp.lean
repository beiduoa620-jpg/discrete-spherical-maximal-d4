module

public import Odd4.Low.Oscillation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Local finite differences of a quadratic modulation

For the time frequency `t`, each difference on the support of the cutoff
costs at most a constant times `(1 + |t|) / R`. This proof uses only the
geometric progression obtained by taking a difference of the phase.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

def time (t : ℤ) : ℝ := 1 + |(t : ℝ)|
theorem one_le_time (t : ℤ) : 1 ≤ time t := le_add_of_nonneg_right (abs_nonneg _)
theorem time_pos (t : ℤ) : 0 < time t := zero_lt_one.trans_le (one_le_time _)

def slope (R : ℕ) (t : ℤ) : ℝ := (t : ℝ) / (256 * (R : ℝ) ^ 2)
def quadOsc (a : ℝ) (n : ℤ) : ℂ := osc (a * (n : ℝ) ^ 2)
def ratioOsc (a : ℝ) (n : ℤ) : ℂ := osc (a * (2 * (n : ℝ) + 1)) - 1

@[simp] theorem norm_quadOsc (a : ℝ) (n : ℤ) : ‖quadOsc a n‖ = 1 := norm_osc _

theorem step_quadOsc (a : ℝ) :
    step (quadOsc a) = fun n => quadOsc a n * ratioOsc a n := by
  funext n
  rw [step, quadOsc, quadOsc, ratioOsc, mul_sub, mul_one, ← osc_add]
  push_cast
  ring_nf

theorem diff_ratioOsc (a : ℝ) (j : ℕ) (n : ℤ) :
    diff (j + 1) (ratioOsc a) n = (osc (2 * a) - 1) ^ (j + 1) *
      osc (a * (2 * (n : ℝ) + 1)) := by
  have hshift (x : ℤ) :
      osc (a * (2 * ((x + 1 : ℤ) : ℝ) + 1)) =
        osc (2 * a) * osc (a * (2 * (x : ℝ) + 1)) := by
    rw [← osc_add]
    congr 1
    push_cast
    ring
  induction j generalizing n with
  | zero =>
    change ratioOsc a (n + 1) - ratioOsc a n = _
    rw [ratioOsc, ratioOsc, hshift, pow_one]
    ring
  | succ j ih =>
    rw [← step_diff, step, ih, ih, hshift, pow_succ _ (j + 1)]
    ring

private theorem ratio_bound {R : ℕ} (hR : 1 ≤ R) (t n : ℤ)
    (hn : |n| ≤ 6 * (R : ℤ)) :
    ‖ratioOsc (slope R t) n‖ ≤ time t / R := by
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hn' : |(n : ℝ)| ≤ 6 * (R : ℝ) := by exact_mod_cast hn
  have hu : |2 * (n : ℝ) + 1| ≤ 13 * R := by
    rw [abs_le] at hn' ⊢
    constructor <;> linarith
  refine (osc_sub_one_le _).trans ?_
  rw [abs_mul, slope, abs_div, abs_of_pos (by positivity : 0 < 256 * (R : ℝ) ^ 2)]
  calc
    _ ≤ 8 * (|(t : ℝ)| / (256 * (R : ℝ) ^ 2) * (13 * R)) := by gcongr
    _ ≤ time t / R := by
      unfold time
      field_simp
      linarith [abs_nonneg (t : ℝ)]

private theorem ratio_slope_bound {R : ℕ} (hR : 1 ≤ R) (t : ℤ) :
    ‖osc (2 * slope R t) - 1‖ ≤ time t / R * (1 / (R : ℝ)) := by
  refine (osc_sub_one_le _).trans ?_
  rw [abs_mul, Nat.abs_ofNat, slope, abs_div, abs_of_pos (by positivity : 0 < 256 * (R : ℝ) ^ 2)]
  unfold time
  field_simp
  linarith [abs_nonneg (t : ℝ)]

theorem diff_ratio_bound {R : ℕ} (hR : 1 ≤ R) (t : ℤ) (j : ℕ)
    (n : ℤ) (hn : |n| ≤ 6 * (R : ℤ)) :
    ‖diff j (ratioOsc (slope R t)) n‖ ≤ time t / R * (time t / R) ^ j := by
  have ht := time_pos t
  cases j with
  | zero => rw [diff_zero, pow_zero, mul_one]; exact ratio_bound hR t n hn
  | succ j =>
    have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hi : 1 / (R : ℝ) ≤ 1 := div_le_self zero_le_one hr
    have hp : (1 / (R : ℝ)) ^ (j + 1) ≤ time t / R := by
      refine le_trans ?_ (div_le_div_of_nonneg_right (one_le_time t) (Nat.cast_nonneg _))
      rw [pow_succ]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hi)
    rw [diff_ratioOsc, norm_mul, norm_pow, norm_osc, mul_one, mul_comm (time t / R)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (ratio_slope_bound hR t) (j + 1)).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- A fixed large constant bounds the binomial factors through order 64. -/
def diffCost : ℝ := 2 ^ 64
theorem diffCost_one : 1 ≤ diffCost := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
theorem diffCost_pos : 0 < diffCost := zero_lt_one.trans_le diffCost_one

private theorem abs_add_nat_le (n : ℤ) (i : ℕ) : |n + i| ≤ |n| + ↑i := by
  simpa only [Nat.abs_cast] using abs_add_le n (i : ℤ)

theorem diff_quadOsc_bound {R k : ℕ} (hR : 1 ≤ R) (t : ℤ) (hk : k ≤ 64)
    (n : ℤ) (hn : |n| + k ≤ 6 * (R : ℤ)) :
    ‖diff k (quadOsc (slope R t)) n‖ ≤ diffCost ^ k * (time t / R) ^ k := by
  have ht := time_pos t
  have ha : 0 ≤ time t / R := by positivity
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hq : DiffBound (quadOsc (slope R t)) n k (diffCost ^ k) (time t / R) := by
        intro i j hij
        have hn' : |n + ↑i| + ↑j ≤ 6 * (R : ℤ) := by
          have := abs_add_nat_le n i
          omega
        refine (ih j (by omega) (by omega) _ hn').trans ?_
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ diffCost_one (by omega)) (by positivity)
      have hratio : DiffBound (ratioOsc (slope R t)) n k (time t / R) (time t / R) := by
        intro i j hij
        exact diff_ratio_bound hR t j _ (by have := abs_add_nat_le n i; omega)
      rw [diff_succ, step_quadOsc]
      refine (diff_mul_bound (pow_nonneg diffCost_pos.le _) ha ha hq hratio).trans ?_
      rw [mul_pow, pow_succ, pow_succ]
      have h₂ : (2 : ℝ) ^ k ≤ diffCost :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      calc
        _ ≤ diffCost ^ k * (time t / R) * (diffCost * (time t / R) ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (by positivity))
            (mul_nonneg (pow_nonneg diffCost_pos.le _) ha)
        _ = _ := by ring

def spatial1 (R : ℕ) (t n : ℤ) : ℂ := (B R n : ℂ) * quadOsc (slope R t) n

theorem spatial1_zero {R : ℕ} (t : ℤ) {n : ℤ} (hn : 4 * (R : ℤ) < |n|) :
    spatial1 R t n = 0 := by rw [spatial1, B_zero hn, Complex.ofReal_zero, zero_mul]

theorem spatial1_norm_le (R : ℕ) (t n : ℤ) : ‖spatial1 R t n‖ ≤ 1 := by
  rw [spatial1, norm_mul, norm_quadOsc, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (B_bounds R n).1]
  exact (B_bounds R n).2

theorem diff_spatial1_bound {R : ℕ} (hR : 64 ≤ R) (t n : ℤ) :
    ‖diff 64 (spatial1 R t) n‖ ≤ diffCost ^ 64 * (512 * (time t / R)) ^ 64 := by
  have ht := time_pos t
  have hcost := diffCost_pos
  have hr : 0 < R := by omega
  by_cases h : |n| ≤ 4 * (R : ℤ) + 64
  · have hb : DiffBound (fun n => (B R n : ℂ)) n 64 1 (256 * (time t / R)) := by
      intro i j hij
      rw [one_mul]
      refine (diff_B_bound hr (by omega) _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by norm_num) (one_le_time _)) (by positivity)
    have hq : DiffBound (quadOsc (slope R t)) n 64 (diffCost ^ 64) (256 * (time t / R)) := by
      intro i j hij
      have hn' : |n + ↑i| + ↑j ≤ 6 * (R : ℤ) := by
        have := abs_add_nat_le n i
        omega
      refine (diff_quadOsc_bound hr t (by omega : j ≤ 64) _ hn').trans ?_
      exact mul_le_mul (pow_le_pow_right₀ diffCost_one (by omega))
        (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity)
          (by norm_num : (1 : ℝ) ≤ 256)) j) (by positivity) (by positivity)
    refine (diff_mul_bound zero_le_one (by positivity) (by positivity) hb hq).trans_eq ?_
    rw [one_mul, ← mul_assoc, show (2 : ℝ) * 256 = 512 by norm_num]
  · have hz : ∀ x : ℤ, ((4 * R : ℕ) : ℤ) < |x| → spatial1 R t x = 0 :=
      fun _ hx => spatial1_zero _ (by exact_mod_cast hx)
    rw [diff_vanish hz n (by omega), norm_zero]
    positivity

end Odd4.Low
