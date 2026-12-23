module

public import Odd4.RationalMaps.Fibre
public import Odd4.RationalMaps.Rank

/-!
# Lemma 10.1. Images and fibres of rational maps over prime fields

For m input and n output coordinates and degree bound D, the theorem
'lemma10_1_explicit' gives the three estimates for every prime p > (2m+n)D.
The rank is computed with formal polynomial minors after clearing the
denominators in the Jacobian. The chosen regular set works simultaneously
for all target values. The image bound includes every point of the domain.
-/

@[expose] public section

noncomputable section

namespace Odd4.RationalMaps

/-- Equations (10.1) and (10.2), with separate explicit constants.
The regular set is nonempty even in rank zero. -/
theorem lemma10_1_explicit {m n D p : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hn : 0 < n) (hD : 0 < D) (hp : m * (D+D) + n * D < p) {A B : Family m n p}
    (hA : ∀ i, (A i).totalDegree ≤ D) (hB : ∀ i, (B i).totalDegree ≤ D)
    (hb : ∀ i, B i ≠ 0) :
    ((domain B).image (value A B)).card ≤ (n * D)^n * p^rank A B ∧
    ∃ E : Finset (Space m p), E.Nonempty ∧ E ⊆ domain B ∧
      (domain B \ E).card ≤ m * (D+D) * p^(m-1) ∧
      ∀ y : Space n p, (E.filter fun x ↦ value A B x = y).card ≤
        (m * D + 1)^m * p^(m - rank A B) := by
  obtain ⟨a,b,hΔ⟩ := hasMinor_rank A B
  obtain ⟨x,hx,hxΔ⟩ := regular_point hA hB hb hp hΔ
  have hr := rank_le A B
  have hd : rank A B * D < p := lt_of_le_of_lt
    ((Nat.mul_le_mul hr (Nat.le_add_right D D)).trans (Nat.le_add_right _ _)) hp
  refine ⟨image_bound hn hD hA hB hb hp, regular B (minor A B a b),
    ⟨x, Finset.mem_filter.mpr ⟨hx,hxΔ⟩⟩, regular_subset _ _, ?_, fun y ↦ ?_⟩
  · exact (exception_bound hm hA hB hΔ).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr))
  · exact (fibre_bound hA hB hd hΔ y).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ hr)) _))

/-- Lemma 10.1, with one uniform constant chosen before the prime and map. -/
theorem lemma10_1 : Statement := by
  intro m n D hm hn hD
  refine ⟨m * (D+D) + n * D, max ((n * D)^n) (max (m * (D+D)) ((m * D + 1)^m)), ?_⟩
  intro p hp hlarge A B hA hB hb
  obtain ⟨hi,E,_,hE,he,hf⟩ := lemma10_1_explicit hm hn hD hlarge hA hB hb
  refine ⟨hi.trans (Nat.mul_le_mul_right _ (le_max_left _ _)), E, hE, ?_, fun y ↦ ?_⟩
  · exact he.trans (Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (hf y).trans (Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_right _ _)))

/-- Lemma 10.1 with the matrix rank over the rational function field. -/
theorem lemma10_1_jacobian (m n D : ℕ) (hm : 0 < m) (hn : 0 < n) (hD : 0 < D) :
    ∃ p₀ C : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ A B : Family m n p,
      (∀ i, (A i).totalDegree ≤ D) → (∀ i, (B i).totalDegree ≤ D) → (∀ i, B i ≠ 0) →
        ((domain B).image (value A B)).card ≤ C * p ^ (rationalJacobian A B).rank ∧
        ∃ E : Finset (Space m p), E ⊆ domain B ∧ (domain B \ E).card ≤ C * p ^ (m-1) ∧
          ∀ y : Space n p, (E.filter fun x ↦ value A B x = y).card ≤
            C * p ^ (m - (rationalJacobian A B).rank) := by
  obtain ⟨p₀,C,h⟩ := lemma10_1 m n D hm hn hD
  refine ⟨p₀,C,?_⟩
  intro p hp hlarge A B hA hB hb
  rw [← rank_eq hb]
  exact h p hlarge A B hA hB hb

end Odd4.RationalMaps
