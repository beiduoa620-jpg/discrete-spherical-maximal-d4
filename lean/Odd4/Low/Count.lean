module

public import Odd4.Low.Nearby
import Mathlib.Tactic.Positivity

/-!
# Counting rational frequencies in cubes

For a general denominator set a translation by the integer part of `s*ξ`
puts all possible numerators in one lattice cube. For a dyadic interval
of primitive denominators this argument combines with `count_small`.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset

private def gridShift (ξ : Fin 4 → ℝ) (p : GridPoint) : GridPoint :=
  (p.1, fun i => p.2 i - ⌊(p.1 : ℝ) * ξ i⌋)

private theorem gridShift_injective (ξ : Fin 4 → ℝ) :
    Function.Injective (gridShift ξ) := by
  rintro ⟨s, b⟩ ⟨s', b'⟩ he
  have hs : s = s' := congrArg Prod.fst he
  subst s'
  refine Prod.ext rfl (funext fun i => ?_)
  have hi := congrFun (congrArg Prod.snd he) i
  change b i - ⌊(s : ℝ) * ξ i⌋ = b' i - ⌊(s : ℝ) * ξ i⌋ at hi
  exact sub_left_injective hi

theorem count_grid {D : Finset ℕ} {U : ℕ} {δ : ℝ} {ξ : Fin 4 → ℝ}
    {P : Finset GridPoint} (hδ : 0 ≤ δ)
    (hP : ∀ p ∈ P, p.1 ∈ D ∧ p.1 ≤ U ∧ Near ξ δ p) :
    (P.card : ℝ) ≤ D.card * (2 * (U : ℝ) * δ + 5) ^ 4 := by
  let r := ⌈(U : ℝ) * δ + 1⌉₊
  have hmaps : Set.MapsTo (gridShift ξ) P (↑(D ×ˢ cube r) : Set GridPoint) := by
    intro p hp
    obtain ⟨hs, hu, hn⟩ := hP p hp
    refine mem_product.mpr ⟨hs, mem_cube.mpr (fun i => abs_le.mp ?_)⟩
    have hu' : (p.1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hu
    have hdist := abs_le.mp ((hn i).trans (mul_le_mul_of_nonneg_right hu' hδ))
    have hr : (U : ℝ) * δ + 1 ≤ r := Nat.le_ceil _
    have hf := Int.floor_le ((p.1 : ℝ) * ξ i)
    have hf' := Int.lt_floor_add_one ((p.1 : ℝ) * ξ i)
    have hi : |(p.2 i : ℝ) - (⌊(p.1 : ℝ) * ξ i⌋ : ℝ)| ≤ r := by
      rw [abs_le]
      constructor <;> linarith
    change |p.2 i - ⌊(p.1 : ℝ) * ξ i⌋| ≤ (r : ℤ)
    exact_mod_cast hi
  have hc := card_le_card_of_injOn _ hmaps (gridShift_injective ξ).injOn
  rw [card_product, card_cube] at hc
  have hc' : (P.card : ℝ) ≤ (D.card : ℝ) * (2 * (r : ℝ) + 1) ^ 4 := by exact_mod_cast hc
  refine hc'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 4)
    (Nat.cast_nonneg _))
  have hr : (r : ℝ) < (U : ℝ) * δ + 1 + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

theorem count_large {S : ℕ} {δ : ℝ} {ξ : Fin 4 → ℝ} {P : Finset GridPoint}
    (hδ : 0 < δ) (hSδ : 1 ≤ 32 * (S : ℝ) * δ)
    (hP : ∀ p ∈ P, S ≤ p.1 ∧ p.1 < 2 * S ∧ Near ξ δ p) :
    (P.card : ℝ) ≤ 20625 * (S : ℝ) ^ 2 * δ * (1 + S * δ) ^ 3 := by
  have hc := count_grid (P := P) (ξ := ξ) (D := Ico S (2 * S)) (U := 2 * S)
    hδ.le (fun p hp =>
      ⟨mem_Ico.mpr ⟨(hP p hp).1, (hP p hp).2.1⟩, (hP p hp).2.1.le, (hP p hp).2.2⟩)
  rw [Nat.card_Ico, show 2 * S - S = S by omega] at hc
  push_cast at hc
  have hrad : 2 * (2 * (S : ℝ)) * δ + 5 ≤ 5 * (1 + S * δ) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg S : (0 : ℝ) ≤ S) hδ.le]
  have hlin : 1 + S * δ ≤ 33 * (S : ℝ) * δ := by linarith
  calc
    _ ≤ (S : ℝ) * (5 * (1 + S * δ)) ^ 4 :=
      hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrad 4)
        (Nat.cast_nonneg _))
    _ = 625 * S * (1 + S * δ) ^ 3 * (1 + S * δ) := by ring
    _ ≤ 625 * S * (1 + S * δ) ^ 3 * (33 * S * δ) :=
      mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = _ := by ring

/-- The unweighted estimate in Section 5.1, for arbitrary finite subsets. -/
theorem count_nearby {S : ℕ} {δ : ℝ} {ξ : Fin 4 → ℝ} {P : Finset GridPoint}
    (hS : 0 < S) (hδ : 0 < δ)
    (hP : ∀ p ∈ P, S ≤ p.1 ∧ p.1 < 2 * S ∧ Near ξ δ p)
    (hprim : ∀ p ∈ P, Primitive p) :
    (P.card : ℝ) ≤ 1 + 20625 * (S : ℝ) ^ 2 * δ * (1 + S * δ) ^ 3 := by
  rcases le_total (32 * (S : ℝ) * δ) 1 with hs | hs
  · refine (count_small hS hδ hs hP hprim).trans (add_le_add_right ?_ _)
    have h1 : (1 : ℝ) ≤ (1 + S * δ) ^ 3 :=
      one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ 20625 * (S : ℝ) ^ 2 * δ := by gcongr; norm_num
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h1
  · exact (count_large hδ hs hP).trans (le_add_of_nonneg_left zero_le_one)

end Odd4.Low
