module

public import Odd4.Geometry.Incidence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# First moment from the integer incidence counts

On ordinary inputs use the pointwise count and the prescribed sum of
the input. On the exceptional subset use Cauchy–Schwarz and the second
moment instead. A factor of two fits in the gap between the exponents
`151/40` and `19/5`.
-/

@[expose] public section

namespace Odd4.Geometry

open Finset

variable {P R : ℕ} {E Y : Finset Point} {n : Point → ℕ}

namespace Budget

variable (p : Budget P R)
include p

lemma real_one : 1 ≤ (R : ℝ) := by exact_mod_cast p.oneR

lemma real_pos : 0 < (R : ℝ) := by exact_mod_cast p.posR

lemma loss {k : ℕ} (hk : k ≤ 800) :
    (P : ℝ)^k ≤ (R : ℝ)^(1/100 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : 100 ≠ 0) (by positivity)
  rw [← pow_mul,← Real.rpow_mul_natCast (by positivity)]
  norm_num
  exact_mod_cast p.pow_le (le_trans (Nat.mul_le_mul_right 100 hk) (by decide))

lemma real_bound {N k j : ℕ} {a : ℝ} (hk : k ≤ 800) (ha : 1/100 + (j : ℝ) ≤ a)
    (h : N ≤ P^k * R^j) : (N : ℝ) ≤ (R : ℝ)^a := by
  calc
    _ ≤ (P : ℝ)^k * (R : ℝ)^j := by exact_mod_cast h
    _ ≤ (R : ℝ)^(1/100 : ℝ) * (R : ℝ)^j :=
      mul_le_mul_of_nonneg_right (p.loss hk) (by positivity)
    _ = (R : ℝ)^(1/100 + (j : ℝ)) := by rw [Real.rpow_add p.real_pos,Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le p.real_one ha

lemma good_bound {N : ℕ} (h : N^2 ≤ P^800 * R^5) :
    (N : ℝ) ≤ (R : ℝ)^(51/20 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),← Nat.cast_pow]
  exact p.real_bound (by decide : 800 ≤ 800) (j := 5) (by norm_num) h

lemma moment_bound {N : ℕ} (h : N ≤ P^800 * R^7 * R.sqrt) :
    (N : ℝ) ≤ ((R : ℝ)^(151/40 : ℝ))^2 := by
  have hs : (R.sqrt : ℝ) ≤ (R : ℝ)^(1/2 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    exact_mod_cast Nat.sqrt_le' R
  have hb : (↑(P^800 * R^7 : ℕ) : ℝ) ≤ (R : ℝ)^(141/20 : ℝ) :=
    p.real_bound (k := 800) (j := 7) (by decide) (by norm_num) le_rfl
  calc
    _ ≤ (↑(P^800 * R^7 : ℕ) : ℝ) * (R.sqrt : ℝ) := by exact_mod_cast h
    _ ≤ (R : ℝ)^(141/20 : ℝ) * (R : ℝ)^(1/2 : ℝ) :=
      mul_le_mul hb hs (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add p.real_pos,← Real.rpow_mul_natCast p.real_pos.le]
      norm_num

lemma twice_le (M : ℝ) (hM : 0 ≤ M) :
    (R : ℝ)^(151/40 : ℝ) * M + (R : ℝ)^(151/40 : ℝ) * M ≤
      (R : ℝ)^(19/5 : ℝ) * M := by
  have ht : (2 : ℝ) ≤ (R : ℝ)^(1/100 : ℝ) :=
    (show (2 : ℝ) ≤ P by exact_mod_cast p.two).trans (by simpa using p.loss (by decide : 1 ≤ 800))
  rw [← two_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hM
  calc
    _ ≤ (R : ℝ)^(1/100 : ℝ) * (R : ℝ)^(151/40 : ℝ) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = (R : ℝ)^((1/100 : ℝ) + 151/40) := (Real.rpow_add p.real_pos _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le p.real_one (by norm_num)

end Budget

theorem low_estimate (p : Budget P R)
    (h : ∀ y ∈ Y, (centers E n y).card ≤ P^305 * R^2)
    (g : Point → ℝ) (M : ℝ) (hM : 0 ≤ M) (hg : ∀ y, 0 ≤ g y)
    (h₁ : ∑ y ∈ Y, g y ≤ (R : ℝ)^(2-1/4 : ℝ) * M) :
    (∑ y ∈ Y, ((centers E n y).card : ℝ) * g y) ≤ (R : ℝ)^(19/5 : ℝ) * M := by
  calc
    _ ≤ ∑ y ∈ Y, (R : ℝ)^(81/40 : ℝ) * g y := by
      exact sum_le_sum (fun y hy => mul_le_mul_of_nonneg_right
        (p.real_bound (k := 305) (j := 2) (by decide) (by norm_num) (h _ hy)) (hg y))
    _ = (R : ℝ)^(81/40 : ℝ) * ∑ y ∈ Y, g y := (Finset.mul_sum _ _ _).symm
    _ ≤ (R : ℝ)^(81/40 : ℝ) * ((R : ℝ)^(2-1/4 : ℝ) * M) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← Real.rpow_add p.real_pos]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le p.real_one (by norm_num)) hM

theorem high_estimate (p : Budget P R) (h : HighCounts P R E Y n) :
    ∃ z : Point, ∀ (g : Point → ℝ) (M : ℝ), 0 ≤ M → (∀ y, 0 ≤ g y) → g z = 0 →
      (∑ y ∈ Y, (g y)^2) ≤ M^2 → (∑ y ∈ Y, g y) ≤ (R : ℝ)^(2-9/10 : ℝ) * M →
      (∑ y ∈ Y, ((centers E n y).card : ℝ) * g y) ≤ (R : ℝ)^(19/5 : ℝ) * M := by
  obtain ⟨z,W,hw,hpoint,hmoment⟩ := h
  refine ⟨z, ?_⟩
  intro g M hM hg hz h₂ h₁
  let I (y : Point) := ((centers E n y).card : ℝ)
  have hgood : (∑ y ∈ Y \ W, I y * g y) ≤ (R : ℝ)^(151/40 : ℝ) * M := by
    calc
      _ ≤ ∑ y ∈ Y \ W, (R : ℝ)^(51/20 : ℝ) * g y := by
        apply sum_le_sum
        intro y hy
        by_cases he : y = z
        · simp [he,hz]
        · obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
          exact mul_le_mul_of_nonneg_right (p.good_bound (hpoint y hy he hn)) (hg y)
      _ = (R : ℝ)^(51/20 : ℝ) * ∑ y ∈ Y \ W, g y := (Finset.mul_sum _ _ _).symm
      _ ≤ (R : ℝ)^(51/20 : ℝ) * ((R : ℝ)^(2-9/10 : ℝ) * M) :=
        mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg sdiff_subset
          (fun y _ _ => hg y)).trans h₁) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc,← Real.rpow_add p.real_pos]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le p.real_one (by norm_num)) hM
  have hbad : (∑ y ∈ W, I y * g y) ≤ (R : ℝ)^(151/40 : ℝ) * M := by
    have hI : (∑ y ∈ W, (I y)^2) ≤ ((R : ℝ)^(151/40 : ℝ))^2 := by
      simpa only [I,Nat.cast_sum,Nat.cast_pow] using p.moment_bound hmoment
    have hg₂ : (∑ y ∈ W, (g y)^2) ≤ M^2 :=
      (sum_le_sum_of_subset_of_nonneg hw (fun y _ _ => sq_nonneg (g y))).trans h₂
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq W I g).trans
      (mul_le_mul hI hg₂ (sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))
  rw [← sum_sdiff hw]
  exact (add_le_add hgood hbad).trans (p.twice_le M hM)

end Odd4.Geometry
