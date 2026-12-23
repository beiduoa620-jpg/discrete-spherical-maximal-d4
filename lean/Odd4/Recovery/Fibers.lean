module

public import Odd4.Recovery.Bounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod

/-!
# Finite counting lemmas for polynomial recovery

The selection lemmas compare the number of incidences from each side.
The pruning lemma discards fibers smaller than a prescribed threshold.
-/

@[expose] public section

namespace Odd4.Recovery

open Finset

variable {α β : Type} {s : Finset α} {t : Finset β} {R B C : ℕ}

lemma nonempty_of_card_bound (hR : 0 < R) (hs : R ≤ B * s.card) : s.Nonempty := by
  apply card_pos.mp
  exact Nat.pos_of_mul_pos_left (lt_of_lt_of_le hR hs)

/-- Choose a common neighbor after paying the ratio of the size of the
ambient set to the minimum degree. -/
lemma select_common (hR : 0 < R) (hs : s.Nonempty) (ht : t.card ≤ C * R)
    (P : α → β → Prop) [DecidableRel P]
    (hd : ∀ x ∈ s, R ≤ B * (t.filter (P x)).card) :
    ∃ y ∈ t, ∃ s' : Finset α, s' ⊆ s ∧ s.card ≤ B * C * s'.card ∧ ∀ x ∈ s', P x y := by
  obtain ⟨a, ha⟩ := hs
  have ht' := (nonempty_of_card_bound hR (hd a ha)).mono (filter_subset _ _)
  let f (y : β) := (s.filter fun x => P x y).card
  obtain ⟨b, hb, hmax⟩ := exists_max_image t f ht'
  refine ⟨b, hb, s.filter (fun x => P x b), filter_subset _ _, ?_,
    fun _ h => (mem_filter.mp h).2⟩
  have heq : ∑ x ∈ s, (t.filter (P x)).card = ∑ y ∈ t, f y := by
    simp only [f, card_filter]
    exact sum_comm
  apply Nat.le_of_mul_le_mul_left _ hR
  calc
    R * s.card = ∑ _ ∈ s, R := by simp [mul_comm]
    _ ≤ ∑ x ∈ s, B * (t.filter (P x)).card := sum_le_sum hd
    _ = B * ∑ y ∈ t, f y := by rw [← Finset.mul_sum, heq]
    _ ≤ B * ∑ _ ∈ t, f b := Nat.mul_le_mul_left B (sum_le_sum hmax)
    _ = B * (t.card * f b) := by simp
    _ ≤ B * (C * R * f b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)
    _ = R * (B * C * f b) := by ring

/-- Choose a label with many preimages. A point can allow several labels. -/
lemma select_label (hs : s.Nonempty) (ht : t.card ≤ C)
    (P : α → β → Prop) (hd : ∀ x ∈ s, ∃ y ∈ t, P x y) :
    ∃ y ∈ t, ∃ s' : Finset α, s' ⊆ s ∧ s.card ≤ C * s'.card ∧ ∀ x ∈ s', P x y := by
  classical
  have hd' : ∀ x ∈ s, 1 ≤ 1 * (t.filter (P x)).card := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hd x hx
    rw [one_mul]
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩
  simpa using select_common (C := C) (by decide : 0 < 1) hs (by simpa using ht) P hd'

/-- Discard the fibers with fewer than `R/B` elements. If all fibers of
this size together could account for at most half the points, at least
half remain. -/
lemma prune_fibers [DecidableEq β] (f : α → β) (hB : 0 < B)
    (h : 2 * R * (s.image f).card ≤ B * s.card) :
    ∃ s' : Finset α, s' ⊆ s ∧ s.card ≤ 2 * s'.card ∧
      ∀ x ∈ s', R ≤ B * (s.filter fun y => f y = f x).card := by
  let large (x : α) := R ≤ B * (s.filter fun y => f y = f x).card
  classical
  let bad := s.filter fun x => ¬ large x
  refine ⟨s.filter large, filter_subset _ _, ?_, fun _ h => (mem_filter.mp h).2⟩
  have hbad (y : β) : B * (bad.filter fun x => f x = y).card ≤ R := by
    by_cases hy : (bad.filter fun x => f x = y).Nonempty
    · obtain ⟨x, hx⟩ := hy
      obtain ⟨hxb, rfl⟩ := mem_filter.mp hx
      have hx' := (mem_filter.mp hxb).2
      exact le_trans (Nat.mul_le_mul_left _ (card_le_card
        (filter_subset_filter _ (filter_subset _ _)))) (le_of_not_ge hx')
    · rw [not_nonempty_iff_eq_empty.mp hy, card_empty, mul_zero]
      exact Nat.zero_le _
  have hsum : B * bad.card ≤ (s.image f).card * R := by
    rw [card_eq_sum_card_fiberwise (s := bad) (f := f) (t := s.image f)
      (fun x hx => mem_image_of_mem f (mem_filter.mp hx).1), Finset.mul_sum]
    exact (sum_le_sum (fun y _ => hbad y)).trans (by simp)
  have hsmall : 2 * bad.card ≤ s.card := by
    apply Nat.le_of_mul_le_mul_left _ hB
    calc
      B * (2 * bad.card) = 2 * (B * bad.card) := by ring
      _ ≤ 2 * ((s.image f).card * R) := Nat.mul_le_mul_left _ hsum
      _ = 2 * R * (s.image f).card := by ring
      _ ≤ B * s.card := h
  have hcard : (s.filter large).card + bad.card = s.card := card_filter_add_card_filter_not _
  omega

/-- If every nonempty fiber in a prescribed family has many points,
the number of its indices is correspondingly small. -/
lemma projection_bound [DecidableEq β] (f : α → β)
    (h : ∀ y ∈ t, R ≤ B * (s.filter fun x => f x = y).card) :
    R * t.card ≤ B * s.card := by
  calc
    R * t.card = ∑ _ ∈ t, R := by simp [mul_comm]
    _ ≤ ∑ y ∈ t, B * (s.filter fun x => f x = y).card := sum_le_sum h
    _ = B * (s.filter fun x => f x ∈ t).card := by
      rw [← Finset.mul_sum, sum_card_fiberwise_eq_card_filter]
    _ ≤ B * s.card := Nat.mul_le_mul_left _ (card_filter_le _ _)

end Odd4.Recovery
