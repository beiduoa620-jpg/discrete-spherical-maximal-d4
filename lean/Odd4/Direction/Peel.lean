module

public import Odd4.Direction.Slices
public import Odd4.Recovery

@[expose] public section

noncomputable section
open Finset

namespace Odd4.Direction

/-!
# Decomposing the centres

One induction produces a set of removable points and an upper bound for
the cost of all polynomial pieces. A polynomial piece pays in proportion
to its cardinality. This makes the bound additive, irrespective of the
order in which the pieces are found.
-/

open Odd4.Recovery Odd4.Sieve

variable {R B : ℕ} {E X Y : Finset Point} {n : Point → ℕ} {x : Point}

theorem full_mono (hxy : X ⊆ Y) (h : FullAt R B X n x) : FullAt R B Y n x := by
  obtain ⟨u,hd,hu⟩ := h
  refine ⟨u,hd,fun i => ?_⟩
  obtain ⟨hne,hc,hs⟩ := hu i
  refine ⟨hne,hc,hs.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro L hl
  rw [mem_steps] at hl ⊢
  exact ⟨hl.1,hl.2.1,hxy hl.2.2.1,hl.2.2.2⟩

theorem Removable.insert (hrem : Removable R Y n) (hy : Y ⊆ X)
    (hx : x ∈ X) (hnf : ¬FullAt R (H R) X n x) :
    Removable R (insert x Y) n := by
  obtain ⟨r,hr⟩ := hrem
  let s : Point → ℕ := fun z => if z = x then 0 else r z + 1
  refine ⟨s,fun z hz h => ?_⟩
  by_cases he : z = x
  · subst z
    exact hnf (full_mono ((filter_subset ..).trans (insert_subset hx hy)) h)
  have hzy : z ∈ Y := (mem_insert.mp hz).resolve_left he
  apply hr z hzy
  refine full_mono ?_ h
  intro u hu
  obtain ⟨h1,h2⟩ := mem_filter.mp hu
  have hne : u ≠ x := by
    intro hux
    simp [s,he,hux] at h2
  exact mem_filter.mpr ⟨(mem_insert.mp h1).resolve_left hne,by simpa [s,he,hne] using h2⟩

def RecoverAt (R B : ℕ) : Prop :=
  ∀ (X : Finset Point) (n : Point → ℕ), X.Nonempty →
    (∀ x ∈ X, InBox R x) → (∀ x ∈ X, n x ≤ 4 * R ^ 2) →
    (∀ x ∈ X, FullAt R (H R) X n x) →
    ∃ P : Finset Point, P ⊆ X ∧ R ^ 4 ≤ B * P.card ∧ Fits R B P n

theorem decompose (hr : 0 < R) (hrec : RecoverAt R B)
    (hE : ∀ x ∈ E, InBox R x) (hn : ∀ x ∈ E, n x ≤ 4 * R ^ 2)
    (g : Point → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hp : ∀ P ⊆ E, R ^ 4 ≤ B * P.card → Fits R B P n →
      ∑ x ∈ P, g x ≤ K * P.card) :
    ∃ Y ⊆ E, Removable R Y n ∧
      ∑ x ∈ E, g x ≤ ∑ y ∈ Y, g y + K * E.card := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases he : E.Nonempty
    · by_cases hfull : ∀ x ∈ E, FullAt R (H R) E n x
      · obtain ⟨P,hpe,hsize,hfit⟩ := hrec E n he hE hn hfull
        have hpn : P.Nonempty := by
          by_contra h
          rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero] at hsize
          exact (pow_pos hr 4).not_ge hsize
        have hsub : E \ P ⊂ E := sdiff_ssubset hpe hpn
        obtain ⟨Y,hy,hrem,hg⟩ := ih (E \ P) hsub (fun x h => hE x (hsub.1 h))
          (fun x h => hn x (hsub.1 h)) (fun T ht => hp T (ht.trans hsub.1))
        refine ⟨Y,hy.trans hsub.1,hrem,?_⟩
        rw [← sum_sdiff hpe]
        refine (add_le_add hg (hp P hpe hsize hfit)).trans_eq ?_
        rw [add_assoc, ← mul_add, ← Nat.cast_add, card_sdiff_add_card_eq_card hpe]
      · push Not at hfull
        obtain ⟨x,hx,hnf⟩ := hfull
        have hsub := erase_ssubset hx
        obtain ⟨Y,hy,hrem,hg⟩ := ih (E.erase x) hsub (fun z h => hE z (hsub.1 h))
          (fun z h => hn z (hsub.1 h)) (fun T ht => hp T (ht.trans hsub.1))
        have hy' := hy.trans hsub.1
        refine ⟨insert x Y,insert_subset hx hy',hrem.insert hy' hx hnf,?_⟩
        have hxy : x ∉ Y := fun h => notMem_erase x E (hy h)
        rw [← sum_erase_add E g hx, sum_insert hxy]
        have hc : K * ((E.erase x).card : ℝ) ≤ K * E.card :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hsub.1) hk
        linarith
    · rw [not_nonempty_iff_eq_empty.mp he]
      refine ⟨∅,Subset.rfl,⟨fun _ => 0,by simp⟩,by simp⟩

theorem box_card (hE : ∀ x ∈ E, InBox R x) : E.card ≤ R ^ 4 := by
  let S := Fintype.piFinset (fun _ : Fin 4 => Ico (0 : ℤ) R)
  have hs : E ⊆ S := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun i => mem_Ico.mpr (hE x hx i)
  refine (card_le_card hs).trans_eq ?_
  simp [S,Int.card_Ico]


end Odd4.Direction
