module

public import Odd4.Delta.Sampling

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Delta

/-!
# The two cutoffs in the divisor identity

The signed weight is the determinant obtained from `w` and `φ`.
Both functions are even. Their determinant changes sign when the
two positive divisors of a nonzero integer are exchanged.
-/

open scoped ContDiff

def inner : ContDiffBump (0 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
def outer : ContDiffBump (0 : ℝ) := ⟨3/4, 1, by norm_num, by norm_num⟩

def weight (x : ℝ) : ℝ := outer x - inner x
def φ (x : ℝ) : ℂ := inner x
def w (x : ℝ) : ℂ := weight x

theorem inner_zero {x : ℝ} (hx : 1/2 ≤ |x|) : inner x = 0 := by
  apply inner.zero_of_le_dist
  rwa [Real.dist_eq, sub_zero]

theorem outer_one {x : ℝ} (hx : |x| ≤ 3/4) : outer x = 1 := by
  apply outer.one_of_mem_closedBall
  rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero]

theorem weight_nonneg (x : ℝ) : 0 ≤ weight x := by
  unfold weight
  rcases le_total (1/2 : ℝ) |x| with h | h
  · rw [inner_zero h, sub_zero]
    exact outer.nonneg
  · rw [outer_one (by linarith)]
    exact sub_nonneg.mpr inner.le_one

theorem weight_one {x : ℝ} (hx : 1/2 ≤ x) (hy : x ≤ 3/4) : weight x = 1 := by
  have habs : |x| = x := abs_of_nonneg (by linarith)
  rw [weight, outer_one (by rwa [habs]), inner_zero (by rwa [habs]), sub_zero]

@[simp] theorem φ_zero : φ 0 = 1 := by
  have hz : inner 0 = 1 := inner.one_of_mem_closedBall (Metric.mem_closedBall_self inner.rIn_pos.le)
  simp only [φ, hz, Complex.ofReal_one]

@[simp] theorem w_zero : w 0 = 0 := by
  have hz : inner 0 = 1 := inner.one_of_mem_closedBall (Metric.mem_closedBall_self inner.rIn_pos.le)
  simp [w, weight, hz, outer_one (x := 0) (by norm_num)]

@[simp] theorem φ_neg (x : ℝ) : φ (-x) = φ x := by simp only [φ, inner.neg]
@[simp] theorem w_neg (x : ℝ) : w (-x) = w x := by
  simp only [w, weight, inner.neg, outer.neg]

theorem φ_vanish {x : ℝ} (hx : 1 ≤ |x|) : φ x = 0 := by
  simp only [φ, inner_zero (x := x) (by linarith), Complex.ofReal_zero]

theorem w_vanish {x : ℝ} (hx : 1 ≤ |x|) : w x = 0 := by
  have hz : outer x = 0 := by
    apply outer.zero_of_le_dist
    rwa [Real.dist_eq, sub_zero]
  simp [w, weight, hz, inner_zero (x := x) (by linarith)]

theorem norm_φ (x : ℝ) : ‖φ x‖ ≤ 1 := by
  rw [φ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg inner.nonneg]
  exact inner.le_one

theorem norm_w (x : ℝ) : ‖w x‖ ≤ 1 := by
  rw [w, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg x)]
  exact (sub_le_self _ inner.nonneg).trans outer.le_one

theorem both_sample_bounds : ∃ C : ℝ, 1 ≤ C ∧ SampleBounds φ C ∧ SampleBounds w C := by
  have hc : HasCompactSupport φ := by
    apply inner.hasCompactSupport.comp_left
    simp
  have hd : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp inner.contDiff
  have hwc : HasCompactSupport w := by
    have he : w = (fun x : ℝ => (outer x : ℂ)) - φ := by ext x; simp [w, weight, φ]
    rw [he]
    exact (outer.hasCompactSupport.comp_left (show ((0 : ℝ) : ℂ) = 0 by simp)).sub hc
  have hwd : ContDiff ℝ ∞ w :=
    Complex.ofRealCLM.contDiff.comp (outer.contDiff.sub inner.contDiff)
  obtain ⟨A, hA⟩ := sample_bounds hc hd
  obtain ⟨B, hB⟩ := sample_bounds hwc hwd
  refine ⟨max 1 (max A B), le_max_left _ _, hA.mono ?_, hB.mono ?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

def mass (R : ℕ) : ℝ := ∑ d ∈ Icc 1 R, weight ((d : ℝ) / R)
def κ (R : ℕ) : ℝ := R / mass R

theorem mass_lower {R : ℕ} (hR : 64 ≤ R) : (R : ℝ) / 8 ≤ mass R := by
  let I := Icc (R / 2 + 1) (3 * R / 4)
  have hsub : I ⊆ Icc 1 R := by
    intro d hd
    simp only [I, mem_Icc] at hd ⊢
    omega
  have hr : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  calc
    _ ≤ (I.card : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
      have h : R ≤ I.card * 8 := by
        simp only [I, Nat.card_Icc]
        omega
      exact_mod_cast h
    _ = ∑ _d ∈ I, (1 : ℝ) := by simp
    _ = ∑ d ∈ I, weight ((d : ℝ) / R) := by
      refine sum_congr rfl ?_
      intro d hd
      simp only [I, mem_Icc] at hd
      symm
      apply weight_one
      · have h : (R : ℝ) ≤ 2 * d := by exact_mod_cast (show R ≤ 2 * d by omega)
        rw [le_div_iff₀ hr]
        linarith
      · have h : 4 * (d : ℝ) ≤ 3 * R := by exact_mod_cast (show 4 * d ≤ 3 * R by omega)
        rw [div_le_iff₀ hr]
        linarith
    _ ≤ mass R := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => weight_nonneg _)

theorem mass_pos {R : ℕ} (hR : 64 ≤ R) : 0 < mass R :=
  lt_of_lt_of_le (by have : 0 < R := (by omega); positivity) (mass_lower hR)

theorem κ_pos {R : ℕ} (hR : 64 ≤ R) : 0 < κ R :=
  div_pos (by have : 0 < R := (by omega); positivity) (mass_pos hR)

theorem κ_le {R : ℕ} (hR : 64 ≤ R) : κ R ≤ 8 := by
  rw [κ, div_le_iff₀ (mass_pos hR)]
  linarith [mass_lower hR]

theorem κ_mass {R : ℕ} (hR : 64 ≤ R) : κ R * mass R = R :=
  div_mul_cancel₀ _ (mass_pos hR).ne'

def alt (u v : ℝ) : ℂ := w u * φ v - φ u * w v

theorem alt_swap (u v : ℝ) : alt u v = -alt v u := by unfold alt; ring

@[simp] theorem alt_neg (u v : ℝ) : alt u (-v) = alt u v := by simp [alt]
@[simp] theorem alt_abs (u v : ℝ) : alt u |v| = alt u v := by
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, alt_neg]

@[simp] theorem alt_zero (u : ℝ) : alt u 0 = w u := by simp [alt]
theorem alt_left {u : ℝ} (hu : 1 ≤ |u|) (v : ℝ) : alt u v = 0 := by
  simp only [alt, φ_vanish hu, w_vanish hu, zero_mul, sub_zero]
theorem alt_right (u : ℝ) {v : ℝ} (hv : 1 ≤ |v|) : alt u v = 0 := by
  simp only [alt, φ_vanish hv, w_vanish hv, mul_zero, sub_zero]

end Odd4.Delta
