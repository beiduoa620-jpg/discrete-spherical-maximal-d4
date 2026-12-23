module

public import Odd4.Large.Sums
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Large

/-!
# Transferring a phase by telescoping

Suppose an estimate holds for each fixed row of a family of input
multipliers and for the differences between successive rows. The lemma
below allows the row to be selected separately at each output point.
-/

variable {X Y : Type*}

theorem select_step (E : Finset X) (N : ℕ) (r : X → ℕ)
    (hr : ∀ x ∈ E, r x ≤ N) (u : ℕ → X → ℂ)
    {K L : ℝ} (h0 : ∑ x ∈ E, ‖u 0 x‖ ^ 2 ≤ K)
    (hd : ∀ a < N, ∑ x ∈ E, ‖u (a + 1) x - u a x‖ ^ 2 ≤ L) :
    ∑ x ∈ E, ‖u (r x) x‖ ^ 2 ≤ 2 * (K + (N : ℝ) ^ 2 * L) := by
  let g : ℕ → X → ℂ := fun a x => if a < r x then u (a+1) x - u a x else 0
  have he (x : X) (hx : x ∈ E) : u (r x) x = u 0 x + ∑ a ∈ range N, g a x := by
    have ht := sum_range_sub (fun a => u a x) (r x)
    have hfilter : (range N).filter (fun a => a < r x) = range (r x) := by
      ext a
      simp only [mem_filter, mem_range]
      have := hr x hx
      omega
    simp only [g, ← sum_filter, hfilter]
    rw [ht]
    ring
  have hdiff : ∑ x ∈ E, ‖∑ a ∈ range N, g a x‖ ^ 2 ≤ (N : ℝ) ^ 2 * L := by
    conv_rhs => rw [← card_range N]
    refine sum_constant E _ g L ?_
    intro a ha
    apply le_trans _ (hd a (mem_range.mp ha))
    refine sum_le_sum fun x _ => ?_
    dsimp only [g]
    split
    · exact le_rfl
    · simp
  calc
    _ ≤ ∑ x ∈ E, 2 * (‖u 0 x‖ ^ 2 + ‖∑ a ∈ range N, g a x‖ ^ 2) := by
      refine sum_le_sum fun x hx => ?_
      rw [he x hx]
      exact two_term_bound _ _
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add h0 hdiff) (by norm_num)

theorem Controls.rows {E : Finset X} {S : Finset Y} {M : X → Y → ℂ} {F : Y → ℂ}
    {K : ℝ} (h : Controls E S M F K)
    {N : ℕ} (hN : 0 < N) (r : X → ℕ) (hr : ∀ x ∈ E, r x ≤ N)
    (v : ℕ → Y → ℂ) (hv : ∀ y ∈ S, ‖v 0 y‖ ≤ 1)
    {T : ℝ} (hT : 1 ≤ T)
    (hstep : ∀ a < N, ∀ y ∈ S, ‖v (a+1) y - v a y‖ ≤ T / N) :
    Controls E S (fun x y => M x y * v (r x) y) F (4 * T ^ 2 * K) := by
  intro g hg
  let u (a : ℕ) (x : X) := ∑ y ∈ S, M x y * (v a y * g y)
  have h0 : ∑ x ∈ E, ‖u 0 x‖ ^ 2 ≤ K := by
    apply h (fun y => v 0 y * g y)
    intro y hy
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hv y hy)).trans (hg y hy)
  have hd (a : ℕ) (ha : a < N) :
      ∑ x ∈ E, ‖u (a+1) x - u a x‖ ^ 2 ≤ (T / N) ^ 2 * K := by
    have hc : 0 < T / (N : ℝ) := by positivity
    have aux := h.scale (fun y => (v (a+1) y - v a y) * g y) hc (by
      intro y hy
      rw [norm_mul]
      exact mul_le_mul (hstep a ha y hy) (hg y hy) (norm_nonneg _) hc.le)
    simpa only [u, sub_mul, mul_sub, sum_sub_distrib] using aux
  simp only [mul_assoc]
  apply (select_step E N r hr u h0 hd).trans
  have ht : 1 ≤ T ^ 2 := one_le_pow₀ hT
  have hk := h.nonneg
  have hq : (N : ℝ) ^ 2 * ((T / N) ^ 2 * K) = T ^ 2 * K := by
    have hn' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp
  rw [hq]
  nlinarith [mul_le_mul_of_nonneg_right ht hk]

end Odd4.Large
