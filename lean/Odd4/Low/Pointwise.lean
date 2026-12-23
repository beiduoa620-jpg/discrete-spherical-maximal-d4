module

public import Odd4.Low.Short
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A pointwise bound for the short operator

At a fixed order we use the uniform coefficient estimate, including the
normalising divisor sum. Each modulated convolution has the same pointwise
majorant. Summation of the orders and times costs five powers of the short
threshold.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

variable {Γ : Type*} [Fintype Γ] {s u v : ℕ} [NeZero s] [NeZero u] [NeZero v]

theorem row_pointwise (a : Γ → Vec u) (b : Γ → Vec v) (z : Γ → ℂ)
    {M : ℝ} (hz : ∀ γ, ‖z γ‖ ≤ M) (x : ZMod u) (r : ZMod v) (t : ℕ) :
    ‖row a b z x r t‖ ≤ (Fintype.card Γ : ℝ) * (4 / ((u : ℝ) * v) * M) := by
  refine (norm_sum_le _ _).trans ?_
  have h (γ : Γ) (_ : γ ∈ univ) :
      ‖C x (a γ) * K r (t : ZMod v) (b γ) * z γ‖ ≤ 4 / ((u : ℝ) * v) * M := by
    rw [norm_mul, norm_mul]
    have hc := mul_le_mul (C_norm_le x (a γ)) (K_norm_le r (t : ZMod v) (b γ))
      (norm_nonneg _) (by positivity)
    rw [div_mul_div_comm, mul_one] at hc
    exact mul_le_mul hc (hz γ) (norm_nonneg _) (by positivity)
  simpa only [card_univ, nsmul_eq_mul] using sum_le_card_nsmul _ _ _ h

theorem orderRows_pointwise (z : Exact s → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hz : ∀ γ, ‖z γ‖ ≤ M) {n : ℕ} (hn : n ≠ 0) {c : ℂ} (hc : ‖c‖ ≤ 1 / rho n)
    (D : ℕ) :
    ‖c * orderRows z n D‖ ≤ 16 * (s : ℝ) ^ 3 * M := by
  have hs := Nat.pos_of_ne_zero (NeZero.ne s)
  obtain ⟨j, v, hv, hsv⟩ := Nat.exists_eq_two_pow_mul_odd hs.ne'
  have hv' : 0 < v := by obtain ⟨l, hl⟩ := hv; omega
  have : NeZero v := ⟨hv'.ne'⟩
  have hstep (k : ℕ) :
      ‖c * ∑ d ∈ oddLifts s D k, denomRow z n (s * (2 ^ k * d))‖ ≤
        (8 * (s : ℝ) ^ 4 * M) * (1 / ((↑(2 ^ (j + k) : ℕ) : ℝ) * v)) := by
    obtain ⟨a, b, hab⟩ := exists_odd_rows j k hv hsv
    have hI := oddLifts_bound (s := s) (D := D) j k hv
    rw [sum_congr rfl (fun d hd => hab z n d (hI d hd).1), norm_mul]
    refine (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div, one_mul]
    have hcard : (Fintype.card (Exact s) : ℝ) ≤ (s : ℝ) ^ 4 := by
      exact_mod_cast exact_card_le s
    refine (coeff_uniform a b z hn hv hI
      ((Fintype.card (Exact s) : ℝ) * (4 / ((↑(2 ^ (j + k) : ℕ) : ℝ) * v) * M))
      (by positivity) (fun x r t _ => row_pointwise a b z hz x r t)).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcard (by positivity)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    ring
  rw [orderRows_split (M := D) le_rfl, mul_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hstep k).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_inverse_two_mul j (D + 1) hsv)
    (by positivity : 0 ≤ 8 * (s : ℝ) ^ 4 * M)).trans_eq ?_
  field_simp
  ring

variable {R N : ℕ} [NeZero N]

def windowMajorant (R : ℕ) (f : Vec N → ℂ) (x : Vec N) : ℝ :=
  (∑ y ∈ cube (4 * R), ‖f (x - reduce N y)‖) / (R : ℝ) ^ 4

omit [NeZero N] in
theorem windowMajorant_nonneg (R : ℕ) (f : Vec N → ℂ) (x : Vec N) :
    0 ≤ windowMajorant R f x := div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)

theorem waveOn_pointwise (R : ℕ) (t : ℤ) (η : RealVec) (f : Vec N → ℂ) (x : Vec N) :
    ‖waveOn R t η f x‖ ≤ windowMajorant R f x := by
  rw [waveOn_eq, norm_div, norm_pow, Complex.norm_natCast, windowMajorant]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  refine sum_le_sum fun y _ => ?_
  simp only [norm_mul, norm_phase, pairPhase, norm_osc, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (window_bounds R y).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (window_bounds R y).2

def shortTimes (R : ℕ) : Finset ℤ := (freq R).filter (fun t => time t ≤ shortLimit R)

theorem shortTimes_card {R : ℕ} (hR : 0 < R) :
    ((shortTimes R).card : ℝ) ≤ 3 * shortLimit R := by
  have h₁ := shortLimit_one hR
  have hs : shortTimes R ⊆ intBox ⌊shortLimit R⌋₊ := by
    intro t ht
    rw [mem_intBox, ← Int.natCast_natAbs, Int.ofNat_le]
    apply Nat.le_floor
    have he := (mem_filter.mp ht).2
    rw [time_natAbs, Nat.cast_add, Nat.cast_one] at he
    linarith
  have h := card_le_card hs
  rw [intBox_card] at h
  have h' : ((shortTimes R).card : ℝ) ≤ 2 * (⌊shortLimit R⌋₊ : ℝ) + 1 := by exact_mod_cast h
  linarith [Nat.floor_le (shortLimit_pos hR).le]

theorem shortOrders_card {R : ℕ} (hR : 0 < R) (t : ℤ) :
    ((shortOrders R t).card : ℝ) ≤ shortLimit R := by
  have hs : shortOrders R t ⊆ Icc 1 ⌊shortLimit R⌋₊ := fun s hs =>
    mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hs).1).1, Nat.le_floor (mem_filter.mp hs).2.2⟩
  have h := card_le_card hs
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (shortLimit_pos hR).le)

theorem shortOn_times (W : Weights) (R n : ℕ) (f : Vec N → ℂ) (x : Vec N) :
    shortOn W R n f x =
      W.c R * ∑ t ∈ shortTimes R, phase R t (-(n : ℤ)) *
        ∑ s ∈ shortOrders R t, scaleCoeff R n * orderOn s R (active R t) t n f x := by
  rw [shortOn, shortTimes, sum_filter, mul_sum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : time t ≤ shortLimit R
  · rw [ite_eq_left ht, ← mul_sum]
    ring
  · have hzero : shortOrders R t = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      exact fun s h => ht (mem_filter.mp h).2.1
    rw [ite_eq_right ht, hzero, sum_empty, mul_zero, mul_zero, mul_zero]

theorem shortOn_pointwise {W : Weights} {A : ℝ} (hW : WeightLaws W A)
    (hR : 64 ≤ R) {n : ℕ} (hn : Admissible n) (hr : R ^ 2 ≤ n)
    (f : Vec N → ℂ) (x : Vec N) :
    ‖shortOn W R n f x‖ ≤ 48 * A * shortLimit R ^ 5 * windowMajorant R f x := by
  have h₀ : 0 < R := by omega
  have hP := shortLimit_pos h₀
  have hM := windowMajorant_nonneg R f x
  have hA := zero_lt_one.trans_le hW.one_le
  have hs (t : ℤ) (s : ℕ) (hs : s ∈ shortOrders R t) :
      ‖scaleCoeff R n * orderOn s R (active R t) t n f x‖ ≤
        16 * shortLimit R ^ 3 * windowMajorant R f x := by
    have hs₁ := (mem_Icc.mp (mem_filter.mp hs).1).1
    have hs₂ := (mem_filter.mp hs).2.2
    have : NeZero s := ⟨by omega⟩
    rw [orderOn_eq]
    refine (orderRows_pointwise _ hM (fun γ => waveOn_pointwise R t _ f x)
      hn.pos.ne' (scaleCoeff_le_rho hn hr) _).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hs₂ 3) (by norm_num)) hM
  have ht (t : ℤ) (_ : t ∈ shortTimes R) :
      ‖phase R t (-(n : ℤ)) *
        ∑ s ∈ shortOrders R t, scaleCoeff R n * orderOn s R (active R t) t n f x‖ ≤
        shortLimit R * (16 * shortLimit R ^ 3 * windowMajorant R f x) := by
    rw [norm_mul, norm_phase, one_mul]
    refine (norm_sum_le _ _).trans ((sum_le_sum (hs t)).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (shortOrders_card h₀ _) (by positivity)
  rw [shortOn_times, norm_mul]
  refine (mul_le_mul (hW.c_bound R hR) ((norm_sum_le _ _).trans (sum_le_sum ht))
    (norm_nonneg _) hA.le).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (shortTimes_card h₀)
    (by positivity)) hA.le).trans_eq ?_
  ring

end Odd4.Low
