module

public import Odd4.Low.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite differences of the lattice cutoff

The averaging interval has length comparable to `R`. A forward difference
of its average is a difference of its two endpoint values divided by
that length. Iterating gives explicit bounds through order 64.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset

def step (f : ℤ → ℂ) (n : ℤ) : ℂ := f (n + 1) - f n

def diff : ℕ → (ℤ → ℂ) → ℤ → ℂ
  | 0, f => f
  | k + 1, f => diff k (step f)

@[simp] theorem diff_zero (f : ℤ → ℂ) : diff 0 f = f := rfl
theorem diff_succ (k : ℕ) (f : ℤ → ℂ) : diff (k + 1) f = diff k (step f) := rfl

theorem step_diff (k : ℕ) (f : ℤ → ℂ) : step (diff k f) = diff (k + 1) f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact ih (step f)

theorem diff_shift (k : ℕ) (f : ℤ → ℂ) (h x : ℤ) :
    diff k (fun n => f (n + h)) x = diff k f (x + h) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [← step_diff, ← step_diff]
    simp only [step, ih, add_right_comm x 1 h]

theorem diff_sub (k : ℕ) (f g : ℤ → ℂ) (x : ℤ) :
    diff k (fun n => f n - g n) x = diff k f x - diff k g x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [← step_diff, ← step_diff, ← step_diff]
    simp only [step, ih]
    ring

theorem diff_div (k : ℕ) (f : ℤ → ℂ) (c : ℂ) (x : ℤ) :
    diff k (fun n => f n / c) x = diff k f x / c := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [← step_diff, ← step_diff]
    simp only [step, ih, sub_div]

theorem diff_add (k : ℕ) (f g : ℤ → ℂ) (x : ℤ) :
    diff k (fun n => f n + g n) x = diff k f x + diff k g x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [← step_diff, ← step_diff, ← step_diff]
    simp only [step, ih]
    ring

theorem diff_const_mul (k : ℕ) (f : ℤ → ℂ) (c : ℂ) (x : ℤ) :
    diff k (fun n => c * f n) x = c * diff k f x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [← step_diff, ← step_diff]
    simp only [step, ih, mul_sub]

theorem diff_vanish {R k : ℕ} {f : ℤ → ℂ}
    (hf : ∀ n : ℤ, (R : ℤ) < |n| → f n = 0) :
    ∀ n : ℤ, (R : ℤ) + k < |n| → diff k f n = 0 := by
  induction k with
  | zero => simpa only [diff_zero, Nat.cast_zero, add_zero]
  | succ k ih =>
    intro n hn
    have ha : |n| ≤ |n + 1| + 1 := by simpa using abs_sub (n + 1) (1 : ℤ)
    rw [← step_diff, step, ih (n + 1) (by omega), ih n (by omega), sub_self]

/-- The pointwise hypotheses are required only on the integer interval
from `x` through `x + k`. -/
def DiffBound (f : ℤ → ℂ) (x : ℤ) (k : ℕ) (M α : ℝ) : Prop :=
  ∀ i j : ℕ, i + j ≤ k → ‖diff j f (x + i)‖ ≤ M * α ^ j

theorem diff_mul_bound {k : ℕ} {f g : ℤ → ℂ} {x : ℤ} {A B α : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hα : 0 ≤ α)
    (hf : DiffBound f x k A α) (hg : DiffBound g x k B α) :
    ‖diff k (fun n => f n * g n) x‖ ≤ A * B * (2 * α) ^ k := by
  induction k generalizing f g A B with
  | zero =>
    have hf' := hf 0 0 le_rfl
    have hg' := hg 0 0 le_rfl
    simp only [diff_zero, Nat.cast_zero, add_zero, pow_zero, mul_one] at hf' hg' ⊢
    rw [norm_mul]
    exact mul_le_mul hf' hg' (norm_nonneg _) hA
  | succ k ih =>
    have hprod : step (fun n => f n * g n) =
        fun n => f (n + 1) * step g n + step f n * g n := by
      funext n
      dsimp [step]
      ring
    have hfs : DiffBound (fun n => f (n + 1)) x k A α := by
      intro i j hij
      rw [diff_shift, add_assoc, ← Nat.cast_succ]
      exact hf (i + 1) j (by omega)
    have hgs : DiffBound g x k B α := fun i j hij => hg i j (by omega)
    have hstep {u : ℤ → ℂ} {M : ℝ} (hu : DiffBound u x (k + 1) M α) :
        DiffBound (step u) x k (M * α) α := by
      intro i j hij
      rw [← diff_succ, mul_assoc, ← pow_succ']
      exact hu i (j + 1) (by omega)
    rw [diff_succ, hprod, diff_add]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (ih hA (mul_nonneg hB hα) hfs (hstep hg))
      (ih (mul_nonneg hA hα) hB (hstep hf) hgs)).trans_eq ?_
    rw [pow_succ]
    ring

theorem sum_step_Icc {a b : ℤ} (hab : a ≤ b) (f : ℤ → ℂ) :
    (∑ i ∈ Icc a b, step f i) = f (b + 1) - f a := by
  have hs : ∑ i ∈ Icc a b, f (i + 1) = ∑ i ∈ Icc (a + 1) (b + 1), f i := by
    refine sum_bij (fun i _ => i + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      rw [mem_Icc] at hi ⊢
      omega
    · intro i _ j _ he
      omega
    · intro i hi
      rw [mem_Icc] at hi
      exact ⟨i - 1, mem_Icc.mpr (by omega), by omega⟩
  have ha : Icc a b = insert a (Icc (a + 1) b) := by
    ext i
    simp only [mem_insert, mem_Icc]
    omega
  have hb : Icc (a + 1) (b + 1) = insert (b + 1) (Icc (a + 1) b) := by
    ext i
    simp only [mem_insert, mem_Icc]
    omega
  simp only [step, sum_sub_distrib]
  rw [hs, ha, hb]
  rw [sum_insert (by simp), sum_insert (by simp)]
  ring

/-- Complex notation for the real averaging kernel. -/
def cut (R j : ℕ) (x : ℤ) : ℂ := windowStep R j x

theorem step_cut (R j : ℕ) :
    step (cut R (j + 1)) = fun x =>
      (cut R j (x + (((R / 128 : ℕ) : ℤ) + 1)) - cut R j (x + -((R / 128 : ℕ) : ℤ))) /
        ((shiftBox R).card : ℂ) := by
  funext x
  rw [step, cut, cut, windowStep, windowStep]
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  rw [← sub_div, ← sum_sub_distrib]
  have he (i : ℤ) :
      (windowStep R j (x + 1 + i) : ℂ) - (windowStep R j (x + i) : ℂ) =
        step (fun i => cut R j (x + i)) i := by
    rw [step, add_assoc, add_comm (1 : ℤ) i]
    rfl
  simp only [he]
  rw [shiftBox, sum_step_Icc (by omega)]

theorem diff_cut_bound {j k : ℕ} (R : ℕ) (hk : k ≤ j) (x : ℤ) :
    ‖diff k (cut R j) x‖ ≤ (2 / ((shiftBox R).card : ℝ)) ^ k := by
  induction k generalizing x j with
  | zero =>
    rw [pow_zero, diff_zero, cut, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (windowStep_bounds _ _ _).1]
    exact (windowStep_bounds _ _ _).2
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      have hkj : k ≤ j := by omega
      rw [diff_succ, step_cut, diff_div, diff_sub, diff_shift, diff_shift,
        norm_div, Complex.norm_natCast]
      refine (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
        (add_le_add (ih hkj _) (ih hkj _))) (Nat.cast_nonneg _)).trans_eq ?_
      rw [pow_succ]
      ring

theorem diff_B_bound {k : ℕ} {R : ℕ} (hR : 0 < R) (hk : k ≤ 64) (x : ℤ) :
    ‖diff k (fun n => (B R n : ℂ)) x‖ ≤ (256 / (R : ℝ)) ^ k := by
  refine (diff_cut_bound R hk x).trans (pow_le_pow_left₀ (by positivity) ?_ k)
  rw [div_le_div_iff₀ (shiftBox_card_pos R) (by positivity), shiftBox_card]
  exact_mod_cast (show 2 * R ≤ 256 * (2 * (R / 128) + 1) by omega)

end Odd4.Low
