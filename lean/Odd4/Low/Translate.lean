module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disjoint translates in a cyclic group

Suppose a finite set injects into `ZMod q`. Multiplication by a fixed
residue admits integer representatives in an interval of positive length
`d`. The translates by twice the difference of the two extreme points
have disjoint images while their total span is smaller than `q`.
-/

@[expose] public section

namespace Odd4.Low

open Finset

private theorem translate_index {d lo hi x y j k : ℤ}
    (hd : d = hi - lo) (hpos : 0 < d) (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi)
    (he : x + 2 * j * d = y + 2 * k * d) : j = k := by
  rcases lt_trichotomy j k with hj | hj | hj
  · have hj' : j + 1 ≤ k := by omega
    nlinarith [mul_le_mul_of_nonneg_right hj' hpos.le]
  · exact hj
  · have hj' : k + 1 ≤ j := by omega
    nlinarith [mul_le_mul_of_nonneg_right hj' hpos.le]

/-- The number of disjoint translates bounds the size of the set. -/
theorem card_mul_translate_le {α : Type*} {q : ℕ} [NeZero q] (P : Finset α)
    (f : α → ZMod q) (hf : Set.InjOn f P) (a : ZMod q) (E : α → ℤ)
    (hE : ∀ p ∈ P, (E p : ZMod q) = a * f p)
    {x y : α} (hx : x ∈ P) (hy : y ∈ P) (hxy : E x ≠ E y)
    (K : ℕ) (hspan : ∀ p ∈ P, ∀ p' ∈ P,
      (2 * (K : ℤ) + 1) * (E p - E p') < (q : ℤ)) :
    (K + 1) * P.card ≤ q := by
  obtain ⟨l, hl, hlo⟩ := P.exists_min_image E ⟨x, hx⟩
  obtain ⟨r, hr, hhi⟩ := P.exists_max_image E ⟨x, hx⟩
  let d := E r - E l
  have hd : 0 < d := by
    dsimp [d]
    have := hlo x hx
    have := hhi x hx
    have := hlo y hy
    have := hhi y hy
    omega
  let F (p : ℕ × α) := f p.2 + 2 * (p.1 : ZMod q) * (f r - f l)
  let G (p : ℕ × α) : ℤ := E p.2 + 2 * (p.1 : ℤ) * d
  have hG (p : ℕ × α) (hp : p ∈ range (K + 1) ×ˢ P) :
      E l ≤ G p ∧ G p ≤ E r + 2 * (K : ℤ) * d := by
    obtain ⟨hj, hu⟩ := mem_product.mp hp
    have hj' : (p.1 : ℤ) ≤ K := by have := mem_range.mp hj; omega
    exact ⟨(hlo _ hu).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) hd.le)), add_le_add (hhi _ hu)
      (mul_le_mul_of_nonneg_right (by omega) hd.le)⟩
  have hGF (p : ℕ × α) (hp : p ∈ range (K + 1) ×ˢ P) :
      (G p : ZMod q) = a * F p := by
    dsimp [G, F, d]
    push_cast
    rw [hE _ (mem_product.mp hp).2, hE r hr, hE l hl]
    ring
  have hinj : Set.InjOn F (↑(range (K + 1) ×ˢ P) : Set (ℕ × α)) := by
    intro p hp p' hp' he
    have hmod : G p ≡ G p' [ZMOD (q : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff, hGF _ hp, hGF _ hp', he]
    have hdiff : |G p' - G p| < (q : ℤ) := by
      obtain ⟨h₁, h₂⟩ := hG p hp
      obtain ⟨h₃, h₄⟩ := hG p' hp'
      have hs : E r + 2 * (K : ℤ) * d - E l < (q : ℤ) := by
        dsimp [d]
        linarith [hspan r hr l hl]
      exact abs_lt.mpr ⟨by omega, by omega⟩
    have hg : G p = G p' := (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hmod.dvd hdiff)).symm
    have hp₂ := (mem_product.mp hp).2
    have hp₂' := (mem_product.mp hp').2
    have hj : p.1 = p'.1 := by
      apply Int.ofNat_inj.mp
      exact translate_index (lo := E l) (hi := E r) rfl hd
        ⟨hlo _ hp₂, hhi _ hp₂⟩ ⟨hlo _ hp₂', hhi _ hp₂'⟩ hg
    apply Prod.ext hj
    apply hf hp₂ hp₂'
    dsimp [F] at he
    rw [hj] at he
    exact add_right_cancel he
  have hcard := card_le_card_of_injOn (t := univ) F (fun _ _ => mem_univ _) hinj
  simpa only [card_product, card_range, card_univ, ZMod.card] using hcard

end Odd4.Low
