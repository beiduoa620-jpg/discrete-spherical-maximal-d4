module

public import Odd4.Low.LocalRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The localised operator, uniformly in the dyadic scale

The masks for all orders of one band have disjoint supports. Applying
Cauchy–Schwarz in the order variable and summing their masses gains
`1 / root4 S`. We add this geometric series, then the summable time
majorant. Both sums can be restricted to common finite index sets.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite

variable {N S : ℕ} [NeZero N] {E : Finset (Vec N)}
  {k n : Vec N → ℕ} {W : Weights} {A : ℝ}

theorem local_band_energy (hW : WeightLaws W A) (hS : 0 < S)
    {I : Finset ℕ} (hI : ∀ s ∈ I, S ≤ s ∧ s < 2 * S)
    (t : ℤ) (hR : ∀ x ∈ E, 64 ≤ 2 ^ k x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ (2 ^ k x) ^ 2 ≤ n x) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖∑ s ∈ I, localPiece W k n f t s x‖ ^ 2 ≤
      (localBandCost A * halfGain t * (1 / root4 S)) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have hsub : I ⊆ Ico S (2 * S) := fun s hs => mem_Ico.mpr (hI s hs)
  have hcard : (I.card : ℝ) ≤ S := by
    have h := card_le_card hsub
    rw [Nat.card_Ico, show 2 * S - S = S by omega] at h
    exact_mod_cast h
  have hs (s : ℕ) (hs : s ∈ I) : ∑ x ∈ E, ‖localPiece W k n f t s x‖ ^ 2 ≤
      (localBandCost A * halfGain t * (root4 S / S)) ^ 2 * maskMass s f := by
    have : NeZero s := ⟨(hS.trans_le (hI s hs).1).ne'⟩
    exact localPiece_energy hW hS (hI s hs).1 (hI s hs).2 t hR hn f
  have hS₀ : (0 : ℝ) < S := by exact_mod_cast hS
  have h₄ := root4_pos hS₀
  have he : (S : ℝ) * (root4 S / S) ^ 2 = (1 / root4 S) ^ 2 := by
    field_simp
    rw [root4_four hS₀.le]
  calc
    _ ≤ ∑ x ∈ E, (I.card : ℝ) * ∑ s ∈ I, ‖localPiece W k n f t s x‖ ^ 2 := by
      refine sum_le_sum fun x _ => ?_
      simpa only [sum_const, nsmul_eq_mul, mul_one] using
        Large.weighted_point I (fun _ => 1) (fun s => localPiece W k n f t s x)
          (fun s => ‖localPiece W k n f t s x‖ ^ 2) (fun _ _ => zero_le_one)
          (fun _ _ => by rw [one_mul]) (fun _ _ => sq_nonneg _)
    _ ≤ (S : ℝ) * ((localBandCost A * halfGain t * (root4 S / S)) ^ 2 *
        ∑ x, ‖f x‖ ^ 2) := by
      rw [← mul_sum, sum_comm (s := E)]
      refine mul_le_mul hcard ?_ (sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sq_nonneg _) hS₀.le
      refine (sum_le_sum hs).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (maskMass_band hI hS f) (sq_nonneg _)
    _ = _ := by rw [mul_pow _ (root4 S / S), mul_pow _ (1 / root4 S), ← he]; ring

theorem sum_inv_root4_pow_le (M : ℕ) :
    ∑ j ∈ range M, 1 / root4 (2 ^ j) ≤ forwardCost := by
  refine le_trans ?_ (sum_inv_root8_pow_le M)
  refine sum_le_sum fun j _ => div_le_div_of_nonneg_left zero_le_one
    (root8_pos (by positivity)) ?_
  rw [← root8_sq]
  exact le_self_pow₀ (one_le_root8 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) (by decide)

theorem local_time_energy (hW : WeightLaws W A) (M : ℕ) (t : ℤ)
    (hR : ∀ x ∈ E, 64 ≤ 2 ^ k x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ (2 ^ k x) ^ 2 ≤ n x) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖∑ s ∈ Icc 1 M, localPiece W k n f t s x‖ ^ 2 ≤
      (localBandCost A * halfGain t * forwardCost) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  let I (j : ℕ) := (Icc 1 M).filter (fun s => s.log2 = j)
  let F (j : ℕ) (x : Vec N) := ∑ s ∈ I j, localPiece W k n f t s x
  let w (j : ℕ) := localBandCost A * halfGain t * (1 / root4 (2 ^ j))
  have hL := localBandCost_nonneg (zero_le_one.trans hW.one_le)
  have hg := halfGain_pos t
  have hm (s) (hs : s ∈ Icc 1 M) : s.log2 ∈ range (J M) := log_in_J (mem_Icc.mp hs).2
  have hw (j : ℕ) (_ : j ∈ range (J M)) : 0 ≤ w j :=
    mul_nonneg (mul_nonneg hL hg.le) (div_nonneg zero_le_one (root4_nonneg _))
  have hsum : ∑ j ∈ range (J M), w j ≤ localBandCost A * halfGain t * forwardCost := by
    dsimp only [w]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv_root4_pow_le _) (by positivity)
  have hb (j : ℕ) (_ : j ∈ range (J M)) :
      ∑ x ∈ E, ‖F j x‖ ^ 2 ≤ w j ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
    have hI (s : ℕ) (hs : s ∈ I j) : 2 ^ j ≤ s ∧ s < 2 * 2 ^ j :=
      log_band (mem_Icc.mp (mem_filter.mp hs).1).1 (mem_filter.mp hs).2
    simpa only [F, w, Nat.cast_pow, Nat.cast_ofNat] using
      local_band_energy hW (by positivity) hI t hR hn f
  calc
    _ = ∑ x ∈ E, ‖∑ j ∈ range (J M), F j x‖ ^ 2 := by
      refine sum_congr rfl fun x _ => ?_
      dsimp only [F, I]
      rw [sum_fiberwise_of_maps_to hm]
    _ ≤ _ := (Large.sum_weighted E _ w F _ hw hb).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hw) hsum 2)
        (sum_nonneg fun _ _ => sq_nonneg _))

theorem localOn_sum (W : Weights) (k n : Vec N → ℕ) (f : Vec N → ℂ) (x : Vec N)
    {M : ℕ} {I : Finset ℤ} (hM : 2 ^ k x ≤ M) (hI : shortTimes (2 ^ k x) ⊆ I) :
    localOn W (2 ^ k x) (n x) f x =
      ∑ t ∈ I, ∑ s ∈ Icc 1 M, localPiece W k n f t s x := by
  let R := 2 ^ k x
  have htime (t : ℤ) (ht : t ∈ shortTimes R) :
      W.c R * (phase R t (-(n x : ℤ)) *
        ∑ s ∈ shortOrders R t, scaleCoeff R (n x) * localOrder s R (active R t) t (n x) f x) =
        ∑ s ∈ Icc 1 M, localPiece W k n f t s x := by
    have hs : shortOrders R t ⊆ Icc 1 M := by
      intro s hs
      obtain ⟨hs₁, hs₂⟩ := mem_Icc.mp (mem_filter.mp hs).1
      exact mem_Icc.mpr ⟨hs₁, hs₂.trans (active_le.trans ((smallCut_le R).trans hM))⟩
    rw [mul_sum, mul_sum]
    refine sum_subset_zero_on_sdiff hs ?_ ?_
    · intro s h
      rw [localPiece, ite_eq_right (fun he => (mem_sdiff.mp h).2 he.2)]
    · intro s h
      rw [localPiece, ite_eq_left (And.intro ht h)]
      simp only [R, mul_assoc]
  rw [localOn, mul_sum]
  refine sum_subset_zero_on_sdiff hI ?_ htime
  intro t ht
  exact sum_eq_zero fun _ _ => by
    rw [localPiece, ite_eq_right (fun he => (mem_sdiff.mp ht).2 he.1)]

def localCost (A : ℝ) := localBandCost A * forwardCost * halfMass
theorem localCost_nonneg (hA : 0 ≤ A) : 0 ≤ localCost A :=
  mul_nonneg (mul_nonneg (localBandCost_nonneg hA) forwardCost_pos.le) halfMass_nonneg

theorem localOn_maximal (hW : WeightLaws W A)
    (hR : ∀ x ∈ E, 64 ≤ 2 ^ k x)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ (2 ^ k x) ^ 2 ≤ n x) (f : Vec N → ℂ) :
    ∑ x ∈ E, ‖localOn W (2 ^ k x) (n x) f x‖ ^ 2 ≤
      localCost A ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  let M := E.sup (fun x => 2 ^ k x)
  let I := E.biUnion (fun x => shortTimes (2 ^ k x))
  let F (t : ℤ) (x : Vec N) := ∑ s ∈ Icc 1 M, localPiece W k n f t s x
  let w (t : ℤ) := localBandCost A * halfGain t * forwardCost
  have hc := localBandCost_nonneg (zero_le_one.trans hW.one_le)
  have hw (t : ℤ) (_ : t ∈ I) : 0 ≤ w t :=
    mul_nonneg (mul_nonneg hc (halfGain_pos _).le) forwardCost_pos.le
  have hsum : ∑ t ∈ I, w t ≤ localCost A := by
    dsimp only [w, localCost]
    rw [← sum_mul, ← mul_sum, mul_right_comm]
    exact mul_le_mul_of_nonneg_left (sum_halfGain_le I) (mul_nonneg hc forwardCost_pos.le)
  calc
    _ = ∑ x ∈ E, ‖∑ t ∈ I, F t x‖ ^ 2 := by
      refine sum_congr rfl fun x hx => ?_
      have hM : 2 ^ k x ≤ M := le_sup (f := fun y => 2 ^ k y) hx
      have hI : shortTimes (2 ^ k x) ⊆ I := fun _ ht => mem_biUnion.mpr ⟨x, hx, ht⟩
      rw [localOn_sum W k n f x hM hI]
    _ ≤ _ := (Large.sum_weighted E I w F _ hw
      (fun t _ => local_time_energy hW M t hR hn f)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hw) hsum 2)
        (sum_nonneg fun _ _ => sq_nonneg _))

end Odd4.Low
