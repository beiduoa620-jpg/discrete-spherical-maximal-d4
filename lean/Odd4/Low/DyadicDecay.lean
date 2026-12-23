module

public import Odd4.Low.Scales
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Summing a difference estimate along dyadic scales

At scale parameter `u`, the difference vanishes linearly at zero. It
also decays as `gain t / (1 + u / time t)^2`. The resulting square
bound is summable at both ends, with `halfGain t` as the norm cost.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset

def dyadicWeight (u : ℝ) : ℝ := if u ≤ 1 then Real.sqrt u else 1 / u

theorem dyadicWeight_nonneg (u : ℝ) : 0 ≤ dyadicWeight u := by
  unfold dyadicWeight
  split
  · exact Real.sqrt_nonneg _
  · next h => exact div_nonneg zero_le_one (by linarith)

private theorem small_decay_sq {T g u y : ℝ} (hT : 0 < T) (hg : 1 / T ^ 2 ≤ g)
    (hy : 0 ≤ y) (h₁ : y ≤ u) (h₂ : y ≤ g) :
    y ^ 2 ≤ (Real.sqrt T * g) ^ 2 * Real.sqrt u := by
  have hg₀ := hy.trans h₂
  have h₃ : Real.sqrt g ≤ T * g := by
    rw [Real.sqrt_le_iff, mul_pow]
    refine ⟨mul_nonneg hT.le hg₀, ?_⟩
    have htg : 1 ≤ T ^ 2 * g := by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hg
    rw [sq g, ← mul_assoc]
    exact le_mul_of_one_le_left hg₀ htg
  calc
    _ = y * Real.sqrt y * Real.sqrt y := by rw [mul_assoc, Real.mul_self_sqrt hy, sq]
    _ ≤ g * (T * g) * Real.sqrt u :=
      mul_le_mul (mul_le_mul h₂ ((Real.sqrt_le_sqrt h₂).trans h₃)
        (Real.sqrt_nonneg _) hg₀) (Real.sqrt_le_sqrt h₁) (Real.sqrt_nonneg _)
        (mul_nonneg hg₀ (mul_nonneg hT.le hg₀))
    _ = _ := by rw [mul_pow, Real.sq_sqrt hT.le]; ring

theorem dyadic_decay_sq {C y u : ℝ} (t : ℤ) (hC : 0 < C) (hu : 0 ≤ u)
    (hy : 0 ≤ y) (hnear : y ≤ C * u)
    (hfar : y ≤ C * gain t / (1 + u / time t) ^ 2) :
    y ^ 2 ≤ (C * halfGain t) ^ 2 * dyadicWeight u := by
  have ht := time_pos t
  have hg := gain_pos t
  unfold dyadicWeight
  split
  · have hy' : y / C ≤ gain t := by
      rw [div_le_iff₀ hC, mul_comm]
      exact hfar.trans (div_le_self (by positivity)
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
    have h := small_decay_sq ht (inv_sq_le_gain t) (div_nonneg hy hC.le)
      ((div_le_iff₀ hC).mpr (by rw [mul_comm]; exact hnear)) hy'
    rw [div_pow, div_le_iff₀ (by positivity)] at h
    refine h.trans_eq ?_
    unfold halfGain
    ring
  · next h =>
    have hu' : 0 < u := by linarith
    have hpow : u / time t ≤ ((1 + u / time t) ^ 2) ^ 2 := by
      rw [← pow_mul]
      exact (le_add_of_nonneg_left zero_le_one).trans
        (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) (by decide))
    refine (pow_le_pow_left₀ hy hfar 2).trans ?_
    rw [div_pow]
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hpow).trans_eq ?_
    rw [halfGain, mul_pow C, mul_pow C, mul_pow _ (gain t), Real.sq_sqrt ht.le]
    field_simp

theorem sqrt_two_gt : 1 < Real.sqrt 2 := by
  have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
  rwa [Real.sqrt_one] at h

theorem sqrt_two_pow (k : ℕ) : Real.sqrt (2 ^ k) = Real.sqrt 2 ^ k := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm]

private theorem dyadic_small_sum {δ : ℝ} (_hδ : 0 ≤ δ) (I : Finset ℕ)
    (hI : ∀ k ∈ I, 2 ^ k * δ ≤ 1) :
    ∑ k ∈ I, Real.sqrt (2 ^ k * δ) ≤ Real.sqrt 2 / (Real.sqrt 2 - 1) := by
  have hr := sub_pos.mpr sqrt_two_gt
  rcases I.eq_empty_or_nonempty with he | hi
  · rw [he, sum_empty]
    positivity
  let M := I.max' hi
  have hs : I ⊆ range (M + 1) := fun k hk => mem_range.mpr
    (Nat.lt_succ_of_le (le_max' _ _ hk))
  have he (k : ℕ) : Real.sqrt (2 ^ k * δ) = Real.sqrt 2 ^ k * Real.sqrt δ := by
    rw [Real.sqrt_mul (by positivity), sqrt_two_pow]
  have hm : Real.sqrt 2 ^ M * Real.sqrt δ ≤ 1 := by
    rw [← he M]
    exact (Real.sqrt_le_sqrt (hI M (max'_mem I hi))).trans_eq Real.sqrt_one
  simp only [he]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  rw [← sum_mul, geom_sum_eq sqrt_two_gt.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr,
    pow_succ]
  nlinarith [Real.sqrt_nonneg δ, mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg 2)]

private theorem dyadic_large_sum {δ : ℝ} (_hδ : 0 ≤ δ) (I : Finset ℕ)
    (hI : ∀ k ∈ I, 1 < 2 ^ k * δ) :
    ∑ k ∈ I, 1 / (2 ^ k * δ) ≤ 2 := by
  rcases I.eq_empty_or_nonempty with he | hi
  · simp [he]
  let m := I.min' hi
  have hm := hI m (min'_mem I hi)
  have hle (k) (hk : k ∈ I) : m ≤ k := min'_le I k hk
  have hk (k : ℕ) (hk : k ∈ I) :
      1 / (2 ^ k * δ) ≤ (1 / 2 : ℝ) ^ (k - m) := by
    rw [div_pow, one_pow]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have he : (2 : ℝ) ^ (k - m) * (2 ^ m * δ) = 2 ^ k * δ := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hle k hk)]
    exact (le_mul_of_one_le_right (by positivity) hm.le).trans_eq he
  have hinj : Set.InjOn (fun k => k - m) I := by
    intro k hk l hl h
    have := hle k hk
    have := hle l hl
    dsimp only at h
    omega
  have hsub : I.image (fun k => k - m) ⊆ range (I.max' hi + 1) := by
    intro i hi'
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi'
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le k m).trans (le_max' _ _ hk)))
  refine (sum_le_sum hk).trans ?_
  rw [← sum_image (f := fun j => (1 / 2 : ℝ) ^ j) hinj]
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (sum_two_neg_pow_le _)

def dyadicCost : ℝ := Real.sqrt 2 / (Real.sqrt 2 - 1) + 2

theorem dyadicCost_pos : 0 < dyadicCost :=
  add_pos (div_pos (by positivity) (sub_pos.mpr sqrt_two_gt)) (by norm_num)

theorem sum_dyadicWeight {δ : ℝ} (hδ : 0 ≤ δ) (I : Finset ℕ) :
    ∑ k ∈ I, dyadicWeight (2 ^ k * δ) ≤ dyadicCost := by
  let P (k : ℕ) := 2 ^ k * δ ≤ 1
  have he : ∑ k ∈ I, dyadicWeight (2 ^ k * δ) =
      (∑ k ∈ I with P k, Real.sqrt (2 ^ k * δ)) + ∑ k ∈ I with ¬ P k, 1 / (2 ^ k * δ) := by
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    dsimp only [dyadicWeight, P]
    split <;> simp_all
  rw [he]
  exact add_le_add (dyadic_small_sum hδ _ (fun _ hk => (mem_filter.mp hk).2))
    (dyadic_large_sum hδ _ (fun _ hk => lt_of_not_ge (mem_filter.mp hk).2))

end Odd4.Low
