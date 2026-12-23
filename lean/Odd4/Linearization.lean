module

public import Odd4.Averages
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section
open Finset

namespace Odd4

/-!
# Eliminating a finite choice of radii

One can pass to a supremum by finite induction before taking the infinite
sum. This keeps exactly the same bound, whether or not the suprema in the
radius variable are attained.
-/

theorem trim_le_trimmedMax {F : Point → ℝ} (h0 : ∀ x, 0 ≤ F x)
    (hF : Summable (fun y => F y ^ 2)) {n : ℕ} (hn : Admissible n) (x : Point) :
    trim n F x ≤ trimmedMax F x :=
  le_ciSup (bdd_trim h0 hF x) ⟨n, hn⟩

theorem trimmedMax_nonneg {F : Point → ℝ} (h0 : ∀ x, 0 ≤ F x)
    (hF : Summable (fun y => F y ^ 2)) (x : Point) :
    0 ≤ trimmedMax F x :=
  (trim_nonneg 1 h0 x).trans (trim_le_trimmedMax h0 hF admissible_one x)

theorem sum_trimmedMax_le {F : Point → ℝ} (h0 : ∀ x, 0 ≤ F x)
    (hF : Summable (fun y => F y ^ 2)) (E : Finset Point) (b : ℝ)
    (hall : ∀ n : Point → ℕ, (∀ x ∈ E, Admissible (n x)) →
      ∑ x ∈ E, trim (n x) F x ^ 2 ≤ b) :
    ∑ x ∈ E, trimmedMax F x ^ 2 ≤ b := by
  induction E using Finset.induction_on generalizing b with
  | empty =>
    simpa using hall (fun _ => 1) (fun _ _ => admissible_one)
  | @insert x E hx ih =>
    rw [sum_insert hx]
    have hstep (k : ℕ) (hk : Admissible k) :
        trim k F x ^ 2 ≤ b - ∑ y ∈ E, trimmedMax F y ^ 2 := by
      apply le_sub_comm.mp
      apply ih
      intro n hn
      let m : Point → ℕ := fun y => if y = x then k else n y
      have hm : ∀ y ∈ insert x E, Admissible (m y) := by
        intro y hy
        by_cases h : y = x
        · simpa [m, h] using hk
        · simpa [m, h] using hn y ((mem_insert.mp hy).resolve_left h)
      have h := hall m hm
      rw [sum_insert hx] at h
      have hsum : ∑ y ∈ E, trim (m y) F y ^ 2 = ∑ y ∈ E, trim (n y) F y ^ 2 := by
        apply sum_congr rfl
        intro y hy
        have hyx : y ≠ x := fun he => hx (he ▸ hy)
        simp [m, hyx]
      rw [hsum, show m x = k by simp [m]] at h
      exact le_sub_iff_add_le'.mpr h
    have : Nonempty {k // Admissible k} := ⟨⟨1, admissible_one⟩⟩
    have hb := (sq_nonneg _).trans (hstep 1 admissible_one)
    have hsup : trimmedMax F x ≤ Real.sqrt (b - ∑ y ∈ E, trimmedMax F y ^ 2) :=
      ciSup_le fun k => Real.le_sqrt_of_sq_le (hstep k.val k.property)
    apply le_sub_iff_add_le.mp
    exact (pow_le_pow_left₀ (trimmedMax_nonneg h0 hF x) hsup 2).trans_eq (Real.sq_sqrt hb)

/-- The finite estimate (2.1) and the full strong estimate (1.4) have the
same constants. -/
theorem linearizedTrim_iff_trimmedStrong (C : ℝ) :
    LinearizedTrim C ↔ TrimmedStrong C := by
  constructor
  · intro h F h0 hF
    have hfin (E : Finset Point) : ∑ x ∈ E, trimmedMax F x ^ 2 ≤ C * energy F :=
      sum_trimmedMax_le h0 hF E _ (h F h0 hF E)
    have hsum := summable_of_sum_le (f := fun x => trimmedMax F x ^ 2)
      (fun _ => sq_nonneg _) hfin
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩
  · intro h F h0 hF E n hn
    obtain ⟨hsum, hb⟩ := h F h0 hF
    refine le_trans ?_ ((hsum.sum_le_tsum E (fun _ _ => sq_nonneg _)).trans hb)
    exact sum_le_sum (fun x hx =>
      pow_le_pow_left₀ (trim_nonneg _ h0 x) (trim_le_trimmedMax h0 hF (hn x hx) x) 2)

/-- The pointwise deletion inequality (1.3), in a form allowing an arbitrary
majorant at every input point except one. -/
theorem trim_le_avgR_except {F G : Point → ℝ} (h0 : ∀ y, 0 ≤ F y)
    (hg : ∀ y, 0 ≤ G y) (z : Point) (h : ∀ y, y ≠ z → F y ≤ G y)
    (n : ℕ) (x : Point) : trim n F x ≤ avgR n G x := by
  unfold trim avgR
  apply div_le_div_of_nonneg_right _ (card_sphere_pos n).le
  apply sub_le_iff_le_add.mpr
  calc
    ∑ v ∈ sphere n, F (x - v)
        ≤ ∑ v ∈ sphere n, (G (x - v) + if v = x - z then largest n F x else 0) := by
          apply sum_le_sum
          intro v hv
          by_cases he : v = x - z
          · rw [ite_eq_left he]
            exact (le_largest _ _ _ _ hv).trans (le_add_of_nonneg_left (hg _))
          · rw [ite_eq_right he, add_zero]
            exact h _ (fun h' => he (by rw [← h', sub_sub_cancel]))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq']
      split
      · exact le_rfl
      · exact add_le_add_right (largest_nonneg n h0 x) _

end Odd4
