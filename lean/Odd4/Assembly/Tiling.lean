module

public import Odd4.Assembly.Box

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Assembly

/-!
# Returning to the lattice

The quotient in each coordinate is Euclidean division, including for
negative coordinates. A point of the padded box based at Rb has quotient
within three of b in every coordinate. This gives an overlap of at most
7^4 at each scale.
-/

open Odd4.Large Odd4.Recovery Odd4.Low Odd4.Sieve

variable {R B : ℕ} {A K : ℝ} {E : Finset Point} {x y b : Point}
  {F : Point → ℝ} {n : Point → ℕ}

def corner (R : ℕ) (b : Point) : Point := fun i => b i * R

def translate {α : Type*} (c : Point) (f : Point → α) (z : Point) := f (c + z)

def padded (R : ℕ) (b : Point) :=
  (pad R).image (fun z => corner R b + z)

theorem origin_box (hr : 0 < R) (hb : block R x = b) :
    InBox R (x - corner R b) := by
  subst b
  have hr' : (0 : ℤ) < R := by positivity
  intro i
  change 0 ≤ x i - x i / R * R ∧ x i - x i / R * R < (R : ℤ)
  rw [mul_comm, ← Int.emod_def]
  exact ⟨Int.emod_nonneg _ hr'.ne',Int.emod_lt_of_pos _ hr'⟩

theorem padded_block (hr : 0 < R) (hy : y ∈ padded R b) :
    block R y - b ∈ cube 3 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  have hr' : (0 : ℤ) < R := by positivity
  apply mem_cube.mpr
  intro i
  have h := mem_pad.mp hz i
  change -(↑(3 : ℕ) : ℤ) ≤ ((b i * (R : ℤ) + z i) / R - b i) ∧
    ((b i * (R : ℤ) + z i) / R - b i) ≤ (↑(3 : ℕ) : ℤ)
  rw [add_comm (b i * (R : ℤ)), Int.add_mul_ediv_right _ _ hr'.ne',add_sub_cancel_right]
  have h1 : (-3 : ℤ) ≤ z i / R := (Int.le_ediv_iff_mul_le hr').mpr (by simpa using h.1)
  have h2 : z i / R < 4 := (Int.ediv_lt_iff_lt_mul hr').mpr h.2
  omega

theorem overlap_card (hr : 0 < R) (S : Finset Point) (y : Point) :
    (S.filter (fun b => y ∈ padded R b)).card ≤ 7 ^ 4 := by
  have hi : (S.filter (fun b => y ∈ padded R b)).card ≤ (cube 3).card := by
    apply card_le_card_of_injOn (fun b => block R y - b)
    · intro b hb
      exact padded_block hr (mem_filter.mp hb).2
    · exact sub_right_injective.injOn
  simpa [card_cube] using hi

theorem overlap (hr : 0 < R) (S : Finset Point) (hf : Summable fun y => F y ^ 2) :
    ∑ b ∈ S, ∑ y ∈ padded R b, F y ^ 2 ≤ (7 : ℝ) ^ 4 * energy F := by
  let U := S.biUnion (padded R)
  have he (b : Point) (hb : b ∈ S) :
      ∑ y ∈ padded R b, F y ^ 2 = ∑ y ∈ U, if y ∈ padded R b then F y ^ 2 else 0 := by
    rw [← sum_filter]
    have hu : U.filter (· ∈ padded R b) = padded R b := by
      ext y
      rw [mem_filter, and_iff_right_of_imp]
      exact fun hy => mem_biUnion.mpr ⟨b,hb,hy⟩
    rw [hu]
  rw [sum_congr rfl he, sum_comm]
  calc
    _ ≤ ∑ y ∈ U, (7 : ℝ) ^ 4 * F y ^ 2 := by
      apply sum_le_sum
      intro y _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap_card hr S y) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun _ _ => sq_nonneg _))
        (by positivity)

theorem translate_trim (c z : Point) (n : Point → ℕ) (F : Point → ℝ) :
    trim (translate c n z) (translate c F) z = trim (n (c+z)) F (c+z) := by
  simp only [trim,largest,translate,add_sub_assoc]

theorem translate_base (c z : Point) (R : ℕ) (n : Point → ℕ) (F : Point → ℝ) :
    base R (translate c n) (translate c F) z = base R n F (c+z) := by
  simp only [base,L,D,toC,translate,add_sub_assoc]

theorem pad_energy (R : ℕ) (b : Point) (F : Point → ℝ) :
    ∑ z ∈ pad R, translate (corner R b) F z ^ 2 = ∑ y ∈ padded R b, F y ^ 2 := by
  rw [padded,sum_image (add_right_injective _).injOn]
  rfl


theorem shifted_box (hW : WeightLaws Delta.weights A)
    (hk : HighInputEstimate Delta.weights K) (h : Ready A R B)
    (hb : ∀ x ∈ E, block R x = b)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x < 4 * R ^ 2)
    (hF : ∀ y, 0 ≤ F y) :
    ∑ x ∈ E, trim (n x) F x ^ 2 ≤
      4 * (∑ x ∈ E, base R n F x ^ 2) +
        boxCost A K * (rate R ^ 2 * ∑ y ∈ padded R b, F y ^ 2) := by
  let c := corner R b
  let X := E.image fun x => x - c
  let Z := ∑ y ∈ padded R b, F y ^ 2
  have hZ : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
  have hx : ∀ z ∈ X, InBox R z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact origin_box h.reg.pos (hb x hx)
  have hn' : ∀ z ∈ X, Admissible (translate c n z) ∧
      R ^ 2 ≤ translate c n z ∧ translate c n z < 4 * R ^ 2 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simpa only [translate,add_sub_cancel] using hn x hx
  have hT := box_estimate hW hk h hx hn' (Real.sqrt_nonneg Z)
    (show ∀ z, 0 ≤ translate c F z from fun _ => hF _)
    ((pad_energy R b F).trans (Real.sq_sqrt hZ).symm).le
  have hi : Set.InjOn (fun x => x - c) ↑E := fun _ _ _ _ h => sub_left_inj.mp h
  unfold X at hT
  rw [sum_image hi,sum_image hi,Real.sq_sqrt hZ] at hT
  simpa only [translate_trim,translate_base,add_sub_cancel] using hT

theorem tiled (hW : WeightLaws Delta.weights A)
    (hk : HighInputEstimate Delta.weights K) (h : Ready A R B)
    (hn : ∀ x ∈ E, Admissible (n x) ∧ R ^ 2 ≤ n x ∧ n x < 4 * R ^ 2)
    (hF : ∀ y, 0 ≤ F y) (hf : Summable fun y => F y ^ 2) :
    ∑ x ∈ E, trim (n x) F x ^ 2 ≤
      4 * (∑ x ∈ E, base R n F x ^ 2) +
        boxCost A K * (rate R ^ 2 * (7 ^ 4 * energy F)) := by
  let S := E.image (block R)
  have hm : ∀ x ∈ E, block R x ∈ S := fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm]
  let X := fun b => E.filter (fun x => block R x = b)
  calc
    _ ≤ ∑ b ∈ S, (4 * (∑ x ∈ X b, base R n F x ^ 2) +
        boxCost A K * (rate R ^ 2 * ∑ y ∈ padded R b, F y ^ 2)) := by
      refine sum_le_sum fun b _ => ?_
      exact shifted_box hW hk h (fun _ hx => (mem_filter.mp hx).2)
        (fun x hx => hn x (mem_filter.mp hx).1) hF
    _ ≤ _ := by
      unfold X
      rw [sum_add_distrib,← mul_sum, sum_fiberwise_of_maps_to hm,← mul_sum,← mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (overlap h.reg.pos S hf) (sq_nonneg _))
          (boxCost_nonneg _ _)) _


end Odd4.Assembly
