module

public import Odd4.Cover.Extraction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

/-!
# Covering the active indices at an integer height

For `R ≥ 1` and `H ≥ max 2 (R.log2+1)`, we obtain at most `H^169`
quadratic polynomials and at most `R^(3/4) H^6000` uncovered indices.
This also implies the earlier exponent `9/10`. The natural-number
inequalities defining the active set clear both denominators in the
step and degree conditions.
-/

@[expose] public section

namespace Odd4.Cover

open Finset Odd4.Recovery Polynomial

/-- Right neighbors with a step strictly greater than `R/H`. -/
def neighbors (R H : ℕ) (I : Finset ℤ) (f : ℤ → ℤ) (i : ℤ) : Finset ℤ :=
  I.filter fun j => (R : ℤ) < (H : ℤ)*(j-i) ∧ j-i ∣ f j - f i

/-- The left abscissas having at least `R/H^12` right neighbors. -/
def active (R H : ℕ) (I : Finset ℤ) (f : ℤ → ℤ) : Finset ℤ :=
  I.filter fun i => R ≤ H^12 * (neighbors R H I f i).card

variable {R H L : ℕ} {I : Finset ℤ} {f : ℤ → ℤ}

private lemma active_card (hI : I ⊆ Icc 0 (R : ℤ)) :
    (active R H I f).card ≤ R+1 := by
  refine (card_filter_le _ _).trans ((card_le_card hI).trans ?_)
  rw [Int.card_Icc]
  omega

private lemma fourth_scale_cube (hl : L^4 ≤ 16*R) :
    (L : ℝ)^3 ≤ 8 * (R : ℝ)^(3/4 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
  have he : ((3/4 : ℝ) * (↑(4 : ℕ) : ℝ)) = (↑(3 : ℕ) : ℝ) := by norm_num
  rw [he, Real.rpow_natCast, ← pow_mul, mul_comm (3 : ℕ) 4, pow_mul]
  calc
    _ ≤ (16 * (R : ℝ))^3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl) _
    _ = _ := by ring

private lemma final_error (hH : 2 ≤ H) (hL : 0 < L) (hl : L^4 ≤ 16*R) :
    (↑((H^12)^494 * L^3 + 1 : ℕ) : ℝ) ≤
      (R : ℝ)^(3/4 : ℝ) * (H : ℝ)^6000 := by
  have hp : 1 ≤ (H^12)^494 * L^3 := by
    exact Nat.mul_pos (by positivity) (by positivity)
  have he : (↑((H^12)^494 * L^3 + 1 : ℕ) : ℝ) ≤ 2 * (((H : ℝ)^12)^494 * (L : ℝ)^3) :=
    by exact_mod_cast (show (H^12)^494 * L^3 + 1 ≤ 2*((H^12)^494 * L^3) by omega)
  have h16 : (16 : ℝ) ≤ (H : ℝ)^4 :=
    (by norm_num : (16 : ℝ) ≤ 2^4).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hH) _)
  calc
    _ ≤ 2 * (((H : ℝ)^12)^494 * (L : ℝ)^3) := he
    _ ≤ 2 * (((H : ℝ)^12)^494 * (8 * (R : ℝ)^(3/4 : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (fourth_scale_cube hl) (by positivity)) (by positivity)
    _ = (R : ℝ)^(3/4 : ℝ) * (16 * ((H : ℝ)^12)^494) := by ring
    _ ≤ (R : ℝ)^(3/4 : ℝ) * ((H : ℝ)^4 * ((H : ℝ)^12)^494) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h16 (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ H by omega)) (by decide)) (by positivity)

/-- A stronger quantitative covering statement at integer heights. -/
theorem cover_three_quarters (hR : 0 < R) (hH : 2 ≤ H) (hJ : R.log2 + 1 ≤ H)
    (hI : I ⊆ Icc 0 (R : ℤ)) (hf : ∀ i ∈ I, |f i| ≤ 4 * (R : ℤ)^2) :
    ∃ P : Finset ℚ[X], P.card ≤ H^169 ∧ (∀ p ∈ P, p.natDegree ≤ 2) ∧
      ((missed (active R H I f) f P).card : ℝ) ≤ (R : ℝ)^(3/4 : ℝ) * (H : ℝ)^6000 := by
  obtain ⟨L,hL,hr,hr'⟩ := fourth_scale hR
  let B := H^12
  have hB : 16 ≤ B :=
    le_trans (by decide : 16 ≤ 2^12) (Nat.pow_le_pow_left hH 12)
  have hb : 1 ≤ B := by omega
  have hhb : H ≤ B := by
    simpa using pow_le_loss (by omega : 1 ≤ H) (by decide : 1 ≤ 12)
  have hex : ∃ P : Finset ℚ[X], P.card ≤ H*B^14 ∧ (∀ p ∈ P, p.natDegree ≤ 2) ∧
      (missed (active R H I f) f P).card ≤ B^494 * L^3 + 1 := by
    by_cases hlarge : B^4 ≤ R
    · have hwin : I ⊆ window (B*R) := by
        intro i hi
        obtain ⟨hi₀,hiR⟩ := mem_Icc.mp (hI hi)
        rw [mem_window,abs_of_nonneg hi₀]
        exact hiR.trans (by exact_mod_cast Nat.le_mul_of_pos_left R hb)
      have hsize (i : ℤ) (hi : i ∈ I) : Size B R 1 2 (f i) := by
        unfold Size
        rw [pow_one]
        exact (hf i hi).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show 4 ≤ B by omega)) (sq_nonneg _))
      have hdeg (i : ℤ) (hi : i ∈ active R H I f) :
          R ≤ B * (partners B R I f i).card := by
        refine (mem_filter.mp hi).2.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
        intro j hj
        obtain ⟨hj,hstep,hd⟩ := mem_filter.mp hj
        have hp : 0 < j-i :=
          pos_of_mul_pos_right (lt_of_le_of_lt (Int.natCast_nonneg R) hstep) (by positivity)
        exact mem_partners.mpr ⟨hj,hstep.le.trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hhb) hp.le),hd⟩
      have h := extraction hB hlarge hL hr hr' hwin hsize (filter_subset _ _) hdeg
      apply h.cover (by positivity)
      have hlt : R < 2^H := lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) hJ)
      exact (active_card hI).trans (le_trans hlt (Nat.le_add_left _ _))
    · refine ⟨∅,by simp,by simp,?_⟩
      rw [missed_empty]
      have hbound : R ≤ B^494 * L^3 :=
        (le_of_not_ge hlarge).trans ((pow_le_loss hb (by decide : 4 ≤ 494)).trans
          (Nat.le_mul_of_pos_right _ (pow_pos hL 3)))
      exact (active_card hI).trans (Nat.add_le_add_right hbound 1)
  obtain ⟨P,hc,hdeg,he⟩ := hex
  refine ⟨P,?_,hdeg,?_⟩
  · exact hc.trans (by unfold B; rw [← pow_mul,← pow_succ'])
  · unfold B at he
    exact (Nat.cast_le.mpr he).trans (final_error hH hL hr')

/-- The earlier 9/10 estimate with integer height. -/
theorem chain (hR : 0 < R) (hH : 2 ≤ H) (hJ : R.log2 + 1 ≤ H)
    (hI : I ⊆ Icc 0 (R : ℤ)) (hf : ∀ i ∈ I, |f i| ≤ 4 * (R : ℤ)^2) :
    ∃ P : Finset ℚ[X], P.card ≤ H^6000 ∧ (∀ p ∈ P, p.natDegree ≤ 2) ∧
      ((missed (active R H I f) f P).card : ℝ) ≤ (R : ℝ)^(9/10 : ℝ) * (H : ℝ)^6000 := by
  obtain ⟨P,hc,hdeg,he⟩ := cover_three_quarters hR hH hJ hI hf
  refine ⟨P,hc.trans (pow_le_loss (by omega) (by decide)),hdeg,he.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R from hR)) (by norm_num))
    (by positivity)

end Odd4.Cover
