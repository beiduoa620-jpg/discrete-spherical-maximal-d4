module

public import Odd4.Cover.Integer

/-!
# Quadratic covering on a line

The active indices use the strict gap and degree conditions in
Proposition 8.1. Rounding the height up to the next integer increases
the allowable set of right neighbors and reduces the required degree.
Thus the integer-height covering theorem also supplies a covering for
real heights. The theorem `real_cover` proves the exponent `3/4`
in the revised Proposition 8.1. We also retain the corollary with
exponent `9/10` and the particular height of the original manuscript.
-/

@[expose] public section

noncomputable section

namespace Odd4.Cover

open Finset Polynomial

/-- The admissible right neighbors in Proposition 8.1. -/
def realNeighbors (R : ℕ) (H : ℝ) (I : Finset ℤ) (f : ℤ → ℤ) (i : ℤ) : Finset ℤ :=
  I.filter fun j => (R : ℝ)/H < (j : ℝ)-i ∧ j-i ∣ f j - f i

/-- The set `I_*` of indices on the line. -/
def realActive (R : ℕ) (H : ℝ) (I : Finset ℤ) (f : ℤ → ℤ) : Finset ℤ :=
  I.filter fun i => (R : ℝ) / H^12 ≤ ((realNeighbors R H I f i).card : ℝ)

/-- At a dyadic scale `R=2^k` this is precisely the paper's height
`(k+1)² exp((k+1)^(3/4))`. -/
def paperHeight (R : ℕ) : ℝ :=
  let J : ℝ := (R.log2 : ℝ) + 1
  J^2 * Real.exp (J^(3/4 : ℝ))

theorem paperHeight_dyadic (k : ℕ) :
    paperHeight (2^k) = ((k : ℝ)+1)^2 * Real.exp (((k : ℝ)+1)^(3/4 : ℝ)) := by
  simp [paperHeight,Nat.log2_two_pow]

variable {R : ℕ} {H : ℝ} {I : Finset ℤ} {f : ℤ → ℤ}

lemma realActive_subset (hH : 0 < H) :
    realActive R H I f ⊆ active R ⌈H⌉₊ I f := by
  have hceil := Nat.le_ceil H
  intro i hi
  obtain ⟨hi,hdeg⟩ := mem_filter.mp hi
  have hsub : realNeighbors R H I f i ⊆ neighbors R ⌈H⌉₊ I f i := by
    intro j hj
    obtain ⟨hj,hgap,hdiv⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj,?_,hdiv⟩
    have hd : 0 < (j : ℝ)-i := lt_of_le_of_lt (div_nonneg (by positivity) hH.le) hgap
    have h : (R : ℝ) < (⌈H⌉₊ : ℝ) * ((j : ℝ)-i) :=
      ((div_lt_iff₀' hH).mp hgap).trans_le (mul_le_mul_of_nonneg_right hceil hd.le)
    exact_mod_cast h
  refine mem_filter.mpr ⟨hi,?_⟩
  have hcount : (R : ℝ) ≤ (⌈H⌉₊ : ℝ)^12 * ((neighbors R ⌈H⌉₊ I f i).card : ℝ) := by
    refine ((div_le_iff₀' (by positivity : 0 < H^12)).mp hdeg).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ hH.le hceil _)
      (Nat.cast_le.mpr (card_le_card hsub)) (by positivity) (by positivity)
  exact_mod_cast hcount

lemma missed_mono {S T : Finset ℤ} (h : S ⊆ T) (P : Finset ℚ[X]) :
    missed S f P ⊆ missed T f P := filter_subset_filter _ h

private lemma ceil_power (hH : 2 ≤ H) (k : ℕ) :
    (⌈H⌉₊ : ℝ)^k ≤ H^(2*k) := by
  have h₀ : 0 ≤ H := by linarith
  have hceil : (⌈H⌉₊ : ℝ) ≤ H^2 := (Nat.ceil_lt_add_one h₀).le.trans (by nlinarith)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) hceil _

/-- Proposition 8.1 with explicit constants and real height H. -/
theorem real_cover (hR : 0 < R) (hH : 2 ≤ H) (hJ : (R.log2 : ℝ) + 1 ≤ H)
    (hI : I ⊆ Icc 0 (R : ℤ)) (hf : ∀ i ∈ I, |f i| ≤ 4 * (R : ℤ)^2) :
    ∃ P : Finset ℚ[X], (P.card : ℝ) ≤ H^338 ∧ (∀ p ∈ P, p.natDegree ≤ 2) ∧
      ((missed (realActive R H I f) f P).card : ℝ) ≤ (R : ℝ)^(3/4 : ℝ) * H^12000 := by
  have hc : 2 ≤ ⌈H⌉₊ := by exact_mod_cast hH.trans (Nat.le_ceil H)
  have hj : R.log2 + 1 ≤ ⌈H⌉₊ := by exact_mod_cast hJ.trans (Nat.le_ceil H)
  obtain ⟨P,hp,hdeg,he⟩ := cover_three_quarters hR hc hj hI hf
  refine ⟨P,?_,hdeg,?_⟩
  · have h := ceil_power hH 169
    rw [show 2*169 = 338 by decide] at h
    exact (by exact_mod_cast hp : (P.card : ℝ) ≤ (⌈H⌉₊ : ℝ)^169).trans h
  · have h := ceil_power hH 6000
    rw [show 2*6000 = 12000 by decide] at h
    have hsub := missed_mono (f := f) (realActive_subset (R := R) (I := I) (f := f)
      (by linarith : 0 < H)) P
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (he.trans (mul_le_mul_of_nonneg_left h (by positivity)))

private lemma height_lower (R : ℕ) :
    2 ≤ paperHeight R ∧ (R.log2 : ℝ) + 1 ≤ paperHeight R := by
  let J : ℝ := (R.log2 : ℝ)+1
  have hj : 1 ≤ J := by unfold J; simp
  have hx : 1 ≤ J^(3/4 : ℝ) := Real.one_le_rpow hj (by norm_num)
  have he : 2 ≤ Real.exp (J^(3/4 : ℝ)) :=
    le_trans (by linarith only [hx]) (Real.add_one_le_exp _)
  change 2 ≤ J^2 * Real.exp (J^(3/4 : ℝ)) ∧ J ≤ J^2 * Real.exp (J^(3/4 : ℝ))
  have hj' : J ≤ J^2 := by nlinarith
  exact ⟨he.trans (le_mul_of_one_le_left (by positivity) (hj.trans hj')),
    hj'.trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith))⟩

/-- The earlier exponent 9/10 with the dyadic height from Section 2.
The result follows from the sharper covering in `real_cover`. -/
theorem paper_chain (hR : 0 < R)
    (hI : I ⊆ Icc 0 (R : ℤ)) (hf : ∀ i ∈ I, |f i| ≤ 4 * (R : ℤ)^2) :
    ∃ P : Finset ℚ[X], (P.card : ℝ) ≤ (paperHeight R)^12000 ∧
      (∀ p ∈ P, p.natDegree ≤ 2) ∧
      ((missed (realActive R (paperHeight R) I f) f P).card : ℝ) ≤
        (R : ℝ)^(9/10 : ℝ) * (paperHeight R)^12000 := by
  obtain ⟨hH,hJ⟩ := height_lower R
  obtain ⟨P,hc,hdeg,he⟩ := real_cover hR hH hJ hI hf
  refine ⟨P,hc.trans (pow_le_pow_right₀ (by linarith) (by decide)),hdeg,he.trans ?_⟩
  have hp : 0 ≤ paperHeight R := by linarith
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R from hR)) (by norm_num))
    (by positivity)

end Odd4.Cover
