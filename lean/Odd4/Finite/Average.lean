module

public import Odd4.Finite.Resolution
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Tactic.Positivity

/-!
# From the counting theorem to an average over a single modulation orbit

A nonnegative test is allowed to depend on the word and the modulation,
provided equal conjugation matrices give equal values. The exceptional
parameters are paid for by the zero modulation in the same average.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite.Box

open Finset Function
open scoped Classical

variable {K Y T : Type} [Field K] [Fintype K] [Fintype T] [DecidableEq T]
  {S : Action K Y} {w : T → Y} {E : Finset T} {B C W : ℕ}

omit [Fintype T] [DecidableEq T] in
theorem Action.sum_orbit (S : Action K Y) (w : T → Y) (E : Finset T) (P : Y → ℝ) (t : K) :
    (∑ y ∈ S.orbit E w, P (S.shift t y)) = ∑ y ∈ S.orbit E w, P y := by
  refine sum_bij (fun y _ ↦ S.shift t y) (fun _ hy ↦ S.orbit_closed _ _ _ hy)
    (fun _ _ _ _ he ↦ S.injective t he) ?_ (fun _ _ ↦ rfl)
  intro y hy
  exact ⟨S.shift (-t) y, S.orbit_closed _ _ _ hy, by rw [S.add, neg_add_cancel, S.zero]⟩

omit [Fintype T] [DecidableEq T] in
theorem Action.orbit_mean_le (S : Action K Y) (w : T → Y) (E : Finset T) (P : Y → ℝ)
    (m : ℝ) (hm : ∀ a, (∑ t, P (S.shift t (w a))) ≤ m) :
    (Fintype.card K : ℝ) * (∑ y ∈ S.orbit E w, P y) ≤ (S.orbit E w).card * m := by
  have h (y : Y) (hy : y ∈ S.orbit E w) : (∑ t, P (S.shift t y)) ≤ m := by
    obtain ⟨a, _, u, rfl⟩ := S.mem_orbit.mp hy
    simp only [S.add]
    exact (Equiv.sum_comp (Equiv.addLeft u) (fun t ↦ P (S.shift t (w a)))).trans_le (hm a)
  have he := sum_le_sum h
  rw [sum_comm] at he
  simpa only [S.sum_orbit, sum_const, card_univ, nsmul_eq_mul] using he

theorem Resolved.good (h : Resolved S w E B C W) (P : Y → ℝ) (hP : ∀ y, 0 ≤ P y)
    (m : ℝ) (hm : ∀ a, (∑ t, P (S.shift t (w a))) ≤ m) (hm0 : 0 ≤ m) :
    (Fintype.card K : ℝ) * ∑ a ∈ E, P (w a) ≤ (C : ℝ) * W * m := by
  by_cases hE : E.Nonempty
  · let Ω := S.orbit E w
    have hΩ : 0 < (Ω.card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨w hE.choose, S.orbit_self E w hE.choose_spec⟩)
    have hsum : (∑ a ∈ E, P (w a)) * Ω.card ≤ (C : ℝ) * W * ∑ y ∈ Ω, P y := by
      have hf : ∀ a ∈ E, w a ∈ Ω := fun _ ha ↦ S.orbit_self E w ha
      rw [← sum_fiberwise_of_maps_to (g := w) hf (fun a ↦ P (w a)), sum_mul, mul_sum]
      refine sum_le_sum fun y _ ↦ ?_
      have hconst : (∑ a ∈ E with w a = y, P (w a)) =
          ∑ _a ∈ E with w _a = y, P y :=
        sum_congr rfl fun _ ha ↦ by rw [(mem_filter.mp ha).2]
      rw [hconst, sum_const, nsmul_eq_mul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.2 y) (hP y)
    apply le_of_mul_le_mul_right _ hΩ
    calc
      _ = (Fintype.card K : ℝ) * ((∑ a ∈ E, P (w a)) * Ω.card) := mul_assoc _ _ _
      _ ≤ (Fintype.card K : ℝ) * ((C : ℝ) * W * ∑ y ∈ Ω, P y) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ = (C : ℝ) * W * (Fintype.card K * (∑ y ∈ Ω, P y)) := mul_left_comm _ _ _
      _ ≤ (C : ℝ) * W * (Ω.card * m) :=
        mul_le_mul_of_nonneg_left (S.orbit_mean_le w E P m hm) (by positivity)
      _ = _ := by ring
  · rw [not_nonempty_iff_eq_empty.mp hE, sum_empty, mul_zero]
    positivity

theorem Resolved.average (h : Resolved S w E B C W) (P : Y → ℝ) (hP : ∀ y, 0 ≤ P y)
    (m : ℝ) (hm : ∀ a, (∑ t, P (S.shift t (w a))) ≤ m) (hm0 : 0 ≤ m) :
    (Fintype.card K : ℝ) * ∑ a, P (w a) ≤ ((B : ℝ) + C) * W * m := by
  have hb (a : T) : P (w a) ≤ m := by
    have h₁ := single_le_sum (s := univ) (f := fun t ↦ P (S.shift t (w a)))
      (fun _ _ ↦ hP _) (mem_univ 0)
    rw [S.zero] at h₁
    exact h₁.trans (hm a)
  have hbad : (Fintype.card K : ℝ) * ∑ a ∈ univ \ E, P (w a) ≤ (B : ℝ) * W * m := by
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ hb a) (Nat.cast_nonneg _)).trans ?_
    rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (Fintype.card K : ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.1) hm0
  rw [← sum_sdiff (subset_univ E), mul_add, add_mul, add_mul]
  exact add_le_add hbad (h.good P hP m hm hm0)

/-- The same word a chosen on the right controls the entire left side.
No compactness or choice of a maximizer over an infinite unitary group is needed. -/
theorem Resolved.max_average [Nonempty T] (h : Resolved S w E B C W)
    (H : T → K → ℝ) (hH : ∀ a t, 0 ≤ H a t)
    (he : ∀ a b s t, S.shift s (w a) = S.shift t (w b) → H a s = H b t) :
    ∃ a, (Fintype.card K : ℝ) * (∑ b, H b 0) ≤ ((B : ℝ) + C) * W * ∑ t, H a t := by
  let label (z : T × K) := S.shift z.2 (w z.1)
  let P (y : Y) : ℝ := if hy : ∃ z, label z = y then H hy.choose.1 hy.choose.2 else 0
  have hP (y : Y) : 0 ≤ P y := by
    unfold P
    split
    · exact hH _ _
    · exact le_rfl
  have hp (b : T) (s : K) : P (S.shift s (w b)) = H b s := by
    have hy : ∃ z, label z = S.shift s (w b) := ⟨(b,s), rfl⟩
    rw [show P (S.shift s (w b)) = H hy.choose.1 hy.choose.2 from dite_eq_left hy]
    exact he _ _ _ _ hy.choose_spec
  obtain ⟨a, _, ha⟩ := exists_max_image univ (fun b ↦ ∑ t, H b t) univ_nonempty
  refine ⟨a, ?_⟩
  have h₀ (b : T) : P (w b) = H b 0 := by simpa only [S.zero] using hp b 0
  simp only [← h₀]
  apply h.average P hP _ _ (sum_nonneg fun _ _ ↦ hH _ _)
  intro b
  simp only [hp]
  exact ha b (mem_univ b)

end Odd4.Finite.Box
