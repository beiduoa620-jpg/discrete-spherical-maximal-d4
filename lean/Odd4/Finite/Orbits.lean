module

public import Odd4.Finite.Extension

/-!
# Counting a union of modulation orbits

A relation controls an output coordinate at every point where its chosen
coefficient is nonzero. On an orbit meeting this visible set, the line
bound leaves at least half the points visible. Counting visible translates
gives an upper bound for the entire union of the orbits.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite.Box

open Finset Function
open scoped Classical

variable {K Y A Z I : Type} [Field K] [Fintype K]

/-- Right multiplication by an additive one-parameter family. -/
structure Action (K Y : Type) [Field K] where
  shift : K → Y → Y
  zero : ∀ y, shift 0 y = y
  add : ∀ t s y, shift t (shift s y) = shift (s+t) y

namespace Action

variable (M : Action K Y)

omit [Fintype K] in
theorem injective (t : K) : Injective (M.shift t) := by
  intro x y h
  have he := congrArg (M.shift (-t)) h
  rwa [M.add, M.add, add_neg_cancel, M.zero, M.zero] at he

def orbit (E : Finset A) (w : A → Y) : Finset Y :=
  (E ×ˢ (univ : Finset K)).image fun z ↦ M.shift z.2 (w z.1)

theorem mem_orbit {E : Finset A} {w : A → Y} {y : Y} :
    y ∈ M.orbit E w ↔ ∃ a ∈ E, ∃ t, M.shift t (w a) = y := by
  simp only [orbit, mem_image, Prod.exists, mem_product, mem_univ, and_true]
  grind

theorem orbit_self (E : Finset A) (w : A → Y) {a : A} (ha : a ∈ E) :
    w a ∈ M.orbit E w := M.mem_orbit.mpr ⟨a, ha, 0, M.zero _⟩

theorem orbit_closed (E : Finset A) (w : A → Y) (t : K) {y : Y} (hy : y ∈ M.orbit E w) :
    M.shift t y ∈ M.orbit E w := by
  obtain ⟨a, ha, s, rfl⟩ := M.mem_orbit.mp hy
  exact M.mem_orbit.mpr ⟨a, ha, s+t, (M.add _ _ _).symm⟩

theorem card_le_visible (S : Finset Y) (hs : ∀ t y, y ∈ S → M.shift t y ∈ S)
    (V : Y → Prop) (hv : ∀ y ∈ S,
      2 * (univ.filter fun t ↦ ¬ V (M.shift t y)).card ≤ Fintype.card K) :
    S.card ≤ 2 * (S.filter V).card := by
  have h₁ (y : Y) (hy : y ∈ S) :
      Fintype.card K ≤ 2 * (∑ t, if V (M.shift t y) then 1 else 0 : ℕ) := by
    rw [sum_boole, Nat.cast_id]
    have hcard := card_filter_add_card_filter_not (s := univ) (fun t ↦ V (M.shift t y))
    rw [card_univ] at hcard
    have h := hv y hy
    omega
  have h₂ (t : K) :
      (∑ y ∈ S, if V (M.shift t y) then 1 else 0 : ℕ) ≤ (S.filter V).card := by
    rw [sum_boole, Nat.cast_id]
    refine card_le_card_of_injOn (M.shift t) ?_ (M.injective t).injOn
    intro y hy
    exact mem_filter.mpr ⟨hs _ _ (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
  have h := sum_le_sum h₁
  rw [sum_const, smul_eq_mul, ← mul_sum, sum_comm] at h
  have he := h.trans (Nat.mul_le_mul_left 2 (sum_le_sum (s := univ) (fun t _ ↦ h₂ t)))
  rw [sum_const, card_univ, smul_eq_mul, mul_comm (Fintype.card K), ← mul_assoc] at he
  exact le_of_mul_le_mul_right he Fintype.card_pos

variable [Fintype Z] [Fintype I] [DecidableEq I] [DecidableEq K] {D L : ℕ}

theorem orbit_size (E : Finset A) (w : A → Y)
    (code : Y → Z → K) (hc : Injective code) (j : I → Z)
    (R : Relations I Z K D)
    (hfit : ∀ a ∈ E, ∀ t, R.Holds (fun i ↦ code (M.shift t (w a)) (j i))
      (code (M.shift t (w a))))
    (hvis : ∀ a ∈ E, R.Visible (fun i ↦ code (w a) (j i)))
    (hline : ∀ y, RationalLine L id (fun t ↦ code (M.shift t y)))
    (hlarge : 2 * (Fintype.card Z * (Fintype.card I * (D * L))) ≤ Fintype.card K) :
    (M.orbit E w).card ≤ 2 * (Fintype.card K ^ Fintype.card I * D ^ Fintype.card Z) := by
  let f (y : Y) := fun i ↦ code y (j i)
  let V (y : Y) := R.Visible (f y)
  have hv (y : Y) (hy : y ∈ M.orbit E w) :
      2 * (univ.filter fun t ↦ ¬ V (M.shift t y)).card ≤ Fintype.card K := by
    have he : ∃ t, R.Visible (f (M.shift t y)) := by
      obtain ⟨a, ha, s, rfl⟩ := M.mem_orbit.mp hy
      refine ⟨-s, ?_⟩
      rw [M.add, add_neg_cancel, M.zero]
      exact hvis a ha
    exact (Nat.mul_le_mul_left 2
      (R.count_hidden_line ((hline y).select j) injective_id he)).trans hlarge
  refine (M.card_le_visible _ (fun t _ ↦ M.orbit_closed E w t) V hv).trans ?_
  refine Nat.mul_le_mul_left 2 (R.card_image _ f code hc ?_)
  intro y hy
  obtain ⟨hm, hv⟩ := mem_filter.mp hy
  refine ⟨hv, ?_⟩
  obtain ⟨a, ha, t, rfl⟩ := M.mem_orbit.mp hm
  exact hfit a ha t

end Action

end Odd4.Finite.Box
