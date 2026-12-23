module

public import Odd4.Low.Weights

/-!
# Support of the lattice cutoff and the denominator kernels

After `j` averaging steps the interval on which the cutoff is one loses
at most `j * (R / 128)` sites on either side. Its support grows by at
most the same amount.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset

theorem shiftBox_card (R : ℕ) : (shiftBox R).card = 2 * (R / 128) + 1 := by
  rw [shiftBox, Int.card_Icc]
  omega

theorem shiftBox_card_pos (R : ℕ) : 0 < ((shiftBox R).card : ℝ) := by
  exact_mod_cast (show 0 < (shiftBox R).card by rw [shiftBox_card]; omega)

theorem abs_le_shift {R : ℕ} {a : ℤ} (ha : a ∈ shiftBox R) :
    |a| ≤ ((R / 128 : ℕ) : ℤ) := abs_le.mpr (mem_Icc.mp ha)

theorem windowStep_one {R j : ℕ} {y : ℤ}
    (hy : 2 * (|y| + j * ((R / 128 : ℕ) : ℤ)) ≤ 7 * (R : ℤ)) :
    windowStep R j y = 1 := by
  induction j generalizing y with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hy
    rw [windowStep, ite_eq_left hy]
  | succ j ih =>
    rw [windowStep, div_eq_iff (shiftBox_card_pos R).ne', one_mul]
    calc
      _ = ∑ _a ∈ shiftBox R, (1 : ℝ) := by
        refine sum_congr rfl fun a ha => ih ?_
        rw [Nat.cast_succ, add_mul] at hy
        have h := abs_add_le y a
        have h' := abs_le_shift ha
        omega
      _ = _ := by simp

theorem windowStep_zero {R j : ℕ} {y : ℤ}
    (hy : 7 * (R : ℤ) + 2 * j * ((R / 128 : ℕ) : ℤ) < 2 * |y|) :
    windowStep R j y = 0 := by
  induction j generalizing y with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hy
    rw [windowStep, ite_eq_right (not_le.mpr hy)]
  | succ j ih =>
    rw [windowStep, sum_eq_zero, zero_div]
    intro a ha
    rw [Nat.cast_succ, mul_add, add_mul] at hy
    have h : |y| ≤ |y + a| + |a| := by
      simpa only [add_sub_cancel_right] using abs_sub (y + a) a
    have h' := abs_le_shift ha
    apply ih
    omega

theorem windowStep_bounds (R j : ℕ) (y : ℤ) :
    0 ≤ windowStep R j y ∧ windowStep R j y ≤ 1 := by
  induction j generalizing y with
  | zero =>
    rw [windowStep]
    split <;> simp
  | succ j ih =>
    rw [windowStep]
    have hc := shiftBox_card_pos R
    constructor
    · exact div_nonneg (sum_nonneg fun _ _ => (ih _).1) hc.le
    · rw [div_le_iff₀ hc, one_mul]
      refine (sum_le_sum (g := fun _ => (1 : ℝ)) (fun a _ => (ih (y + a)).2)).trans_eq ?_
      simp

theorem B_one {R : ℕ} {y : ℤ} (hy : |y| ≤ 3 * (R : ℤ)) : B R y = 1 := by
  apply windowStep_one
  norm_num
  omega

theorem B_zero {R : ℕ} {y : ℤ} (hy : 4 * (R : ℤ) < |y|) : B R y = 0 := by
  apply windowStep_zero
  norm_num
  omega

theorem B_bounds (R : ℕ) (y : ℤ) : 0 ≤ B R y ∧ B R y ≤ 1 :=
  windowStep_bounds R 64 y

theorem window_one {R : ℕ} {v : Point} (hv : v ∈ cube (3 * R)) : window R v = 1 := by
  unfold window
  refine prod_eq_one fun i _ => B_one ?_
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using abs_le.mpr (mem_cube.mp hv i)

theorem window_zero {R : ℕ} {v : Point} (hv : v ∉ cube (4 * R)) : window R v = 0 := by
  rw [mem_cube] at hv
  obtain ⟨i, hi⟩ := not_forall.mp hv
  refine prod_eq_zero (mem_univ i) (B_zero ?_)
  simpa only [not_le, Nat.cast_mul, Nat.cast_ofNat] using mt abs_le.mp hi

theorem window_bounds (R : ℕ) (v : Point) : 0 ≤ window R v ∧ window R v ≤ 1 := by
  unfold window
  exact ⟨prod_nonneg (fun i _ => (B_bounds R (v i)).1),
    prod_le_one₀ (fun i _ => (B_bounds R (v i)).1) (fun i _ => (B_bounds R (v i)).2)⟩

theorem Q_le_of_mem_cube {r : ℕ} {v : Point} (hv : v ∈ cube r) :
    Q v ≤ 4 * (r : ℤ) ^ 2 := by
  unfold Q
  calc
    _ ≤ ∑ _i : Fin 4, (r : ℤ) ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      have hi := abs_le.mpr (mem_cube.mp hv i)
      simpa using pow_le_pow_left₀ (abs_nonneg (v i)) hi 2
    _ = _ := by simp

theorem mem_cube_of_Q_le {r : ℕ} {v : Point} (hv : Q v ≤ (r : ℤ) ^ 2) :
    v ∈ cube r := by
  rw [mem_cube]
  intro i
  have hi := (sq_le_Q v i).trans hv
  constructor <;> nlinarith [(show (0 : ℤ) ≤ r by exact_mod_cast Nat.zero_le r)]

theorem abs_Q_sub_le {R n : ℕ} {v : Point} (hn : n ≤ 4 * R ^ 2)
    (hv : v ∈ cube (4 * R)) : |Q v - n| ≤ 80 * (R : ℤ) ^ 2 := by
  have hq := Q_le_of_mem_cube hv
  push_cast at hq
  have hn' : (n : ℤ) ≤ 4 * (R : ℤ) ^ 2 := by exact_mod_cast hn
  rw [abs_le]
  constructor <;> nlinarith [Q_nonneg v, sq_nonneg (R : ℤ)]

theorem mem_cube_three_of_h_ne {W : Weights} {A : ℝ} (hW : WeightLaws W A)
    {R q n : ℕ} {v : Point} (hR : 64 ≤ R) (hq : 1 ≤ q) (hq' : q ≤ 2 * R)
    (hn : n ≤ 4 * R ^ 2) (hv : v ∈ cube (4 * R)) (hne : W.h R q (Q v - n) ≠ 0) :
    v ∈ cube (3 * R) := by
  have hm : |Q v - n| < (R : ℤ) ^ 2 := by
    exact lt_of_not_ge fun h => hne (hW.support R q hR hq hq' _ h (abs_Q_sub_le hn hv))
  have hn' : (n : ℤ) ≤ 4 * (R : ℤ) ^ 2 := by exact_mod_cast hn
  apply mem_cube_of_Q_le
  push_cast
  nlinarith [(abs_lt.mp hm).2, sq_nonneg (R : ℤ)]

theorem kernel_eq_of_support {W : Weights} {A : ℝ} (hW : WeightLaws W A)
    {R q n : ℕ} {v : Point} (hR : 64 ≤ R) (hq : 1 ≤ q) (hq' : q ≤ 2 * R)
    (hn : n ≤ 4 * R ^ 2) (hv : v ∈ cube (4 * R)) :
    kernel W R q n v = W.h R q (Q v - n) * ram q (Q v - n) := by
  unfold kernel
  by_cases hz : W.h R q (Q v - n) = 0
  · rw [hz, mul_zero]
  rw [window_one (mem_cube_three_of_h_ne hW hR hq hq' hn hv hz), Complex.ofReal_one, one_mul]

theorem kernel_zero_of_not_mem_three {W : Weights} {A : ℝ} (hW : WeightLaws W A)
    {R q n : ℕ} {v : Point} (hR : 64 ≤ R) (hq : 1 ≤ q) (hq' : q ≤ 2 * R)
    (hn : n ≤ 4 * R ^ 2) (hv : v ∉ cube (3 * R)) : kernel W R q n v = 0 := by
  by_cases hv4 : v ∈ cube (4 * R)
  · have hz : W.h R q (Q v - n) = 0 := by
      by_contra hne
      exact hv (mem_cube_three_of_h_ne hW hR hq hq' hn hv4 hne)
    rw [kernel_eq_of_support hW hR hq hq' hn hv4, hz, zero_mul]
  rw [kernel, window_zero hv4, Complex.ofReal_zero, zero_mul, zero_mul]

end Odd4.Low
