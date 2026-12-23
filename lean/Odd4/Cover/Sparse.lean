module

public import Odd4.Cover.Graph

/-!
# Bounding the number of nonzero integer values

For the values outside the bounded range, the previous comparison
shows that the integer function is injective. Isolated inputs cost
at most a constant times `L³` by packing. At the remaining inputs a
neighbor at distance at most `L` supplies a pair consisting of that gap
and a nonzero difference of values. There are at most `B¹² L²` such
pairs, each occurring on a set of at most `B¹⁰ L` inputs.
-/

@[expose] public section

namespace Odd4.Cover.Graph

open Finset Odd4.Recovery

variable {B L : ℕ} {S T : Finset ℤ} {K : ℤ → ℤ} {A C : ℤ}
variable (h : Graph B L S K A C)

include h

private lemma small_card (hsub : T ⊆ S) (hne : ∀ s ∈ T, K s ≠ 0)
    (hb : ∀ s ∈ T, K s ∈ window (B^6)) : T.card ≤ B^11 * L^3 := by
  have hc : T.card ≤ (B^4 * L^3) * (window (B^6)).card := by
    apply card_le_mul_card_image_of_maps_to hb
    intro k _
    by_cases hk : k = 0
    · have he : (T.filter fun s => K s = k) = ∅ :=
        filter_eq_empty_iff.mpr fun s hs he => hne s hs (he.trans hk)
      rw [he,card_empty]
      exact Nat.zero_le _
    · exact h.level_card ((filter_subset _ _).trans hsub) hk
        (fun s hs => (mem_filter.mp hs).2)
  exact hc.trans ((Nat.mul_le_mul_left _ (card_window_pow h.three 6)).trans (by ring_nf; exact le_rfl))

private lemma isolated_card (hsub : T ⊆ S)
    (hsep : ∀ s ∈ T, ∀ t ∈ T, |s-t| ≤ (L : ℤ) → s = t) :
    T.card ≤ B^3 * L^3 := by
  have hcard : (T ×ˢ range L).card ≤ (window (B^2 * L^4)).card := by
    apply card_le_card_of_injOn (fun z : ℤ × ℕ => z.1 + z.2)
    · rintro ⟨s,t⟩ hz
      obtain ⟨hs,ht⟩ := mem_product.mp hz
      have ht' : Size B L 0 1 (t : ℤ) := by
        simpa [Size] using (show (t : ℤ) ≤ (L : ℤ) by exact_mod_cast (mem_range.mp ht).le)
      have hst : Size B L 2 4 (s + (t : ℤ)) :=
        (h.upper s (hsub hs)).add (ht'.raise h.scale (by decide : 1 ≤ 4)) h.two
      exact mem_window.mpr (by rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]; exact hst)
    · rintro ⟨s,i⟩ hs ⟨t,j⟩ ht he
      obtain ⟨hs,hi⟩ := mem_product.mp hs
      obtain ⟨ht,hj⟩ := mem_product.mp ht
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      change s + (i : ℤ) = t + (j : ℤ) at he
      have he' := hsep s hs t ht (abs_le.mpr (by omega))
      exact Prod.ext he' (show i = j by omega)
  rw [card_product,card_range] at hcard
  apply Nat.le_of_mul_le_mul_right _ h.scale
  exact (hcard.trans (window_size h.three h.scale 2 4)).trans (by ring_nf; exact le_rfl)

private lemma near_card (hsub : T ⊆ S) (hlarge : ∀ s ∈ T, K s ∉ window (B^6))
    (hn : ∀ s ∈ T, ∃ t ∈ S, t ≠ s ∧ |t-s| ≤ (L : ℤ)) :
    T.card ≤ B^22 * L^3 := by
  classical
  by_cases hT : T.Nonempty
  · let V := window L ×ˢ window (B^10*L)
    have hv : V.card ≤ B^12 * L^2 := by
      have h₁ : (window L).card ≤ B*L := by simpa using window_size h.three h.scale 0 1
      have h₂ : (window (B^10*L)).card ≤ B^11*L := by
        simpa using window_size h.three h.scale 10 1
      unfold V
      rw [card_product]
      exact (Nat.mul_le_mul h₁ h₂).trans (by ring_nf; exact le_rfl)
    let label (s : ℤ) (z : ℤ × ℤ) :=
      z.2 ≠ 0 ∧ s + z.1 ∈ S ∧ K s - K (s+z.1) = z.2
    have hex (s : ℤ) (hs : s ∈ T) : ∃ z ∈ V, label s z := by
      obtain ⟨t,ht,hne,hd⟩ := hn s hs
      have hk : K s ≠ K t := fun he => hlarge s hs
        (h.repeated (hsub hs) ht hne.symm he).mem
      have hδ : Size B L 0 1 (t-s) := by simpa [Size] using hd
      refine ⟨(t-s,K s-K t),mem_product.mpr
        ⟨mem_window.mpr hd,(h.pair_diff (hsub hs) ht hδ).mem_one⟩,?_⟩
      simp only [label,add_sub_cancel]
      exact ⟨sub_ne_zero.mpr hk,ht,trivial⟩
    obtain ⟨⟨d,k⟩,hz,U,hu,hcount,hall⟩ := select_label hT hv label hex
    have hd : Size B L 0 1 d := by
      simpa only [Size,pow_zero,pow_one,one_mul] using! mem_window.mp (mem_product.mp hz).1
    have hdiam : U.card ≤ (window (B^9 * L)).card := by
      apply card_of_diameter
      intro s hs t ht
      obtain ⟨hk,hs',hks⟩ := hall s hs
      obtain ⟨_,ht',hkt⟩ := hall t ht
      exact mem_window.mp (h.diameter hd hk (hsub (hu hs)) hs' (hsub (hu ht)) ht' hks hkt).mem_one
    have hu' : U.card ≤ B^10 * L :=
      hdiam.trans (by simpa using window_size h.three h.scale 9 1)
    exact hcount.trans ((Nat.mul_le_mul_left _ hu').trans (by ring_nf; exact le_rfl))
  · simp [not_nonempty_iff_eq_empty.mp hT]

/-- Uniform exception bound for any family of inputs sharing the same
three right neighbors, with no lower bound on the number of inputs. -/
theorem nonzero_card : (S.filter fun s => K s ≠ 0).card ≤ B^24 * L^3 := by
  classical
  let X := S.filter fun s => K s ≠ 0
  let small (s : ℤ) := K s ∈ window (B^6)
  let Y := X.filter fun s => ¬ small s
  let near (s : ℤ) := ∃ t ∈ S, t ≠ s ∧ |t-s| ≤ (L : ℤ)
  have hX : X ⊆ S := filter_subset _ _
  have hY : Y ⊆ S := (filter_subset _ _).trans hX
  have hsmall : (X.filter small).card ≤ B^11 * L^3 :=
    h.small_card ((filter_subset _ _).trans hX)
      (fun s hs => (mem_filter.mp (mem_filter.mp hs).1).2)
      (fun s hs => (mem_filter.mp hs).2)
  have hnear : (Y.filter near).card ≤ B^22 * L^3 :=
    h.near_card ((filter_subset _ _).trans hY)
      (fun s hs => (mem_filter.mp (mem_filter.mp hs).1).2)
      (fun s hs => (mem_filter.mp hs).2)
  have hiso : (Y.filter (fun s => ¬ near s)).card ≤ B^3 * L^3 := by
    apply h.isolated_card ((filter_subset _ _).trans hY)
    intro s hs t ht hst
    by_contra hne
    exact (mem_filter.mp ht).2 ⟨s,hY (mem_filter.mp hs).1,hne,hst⟩
  have h₁ : (X.filter small).card + Y.card = X.card := card_filter_add_card_filter_not _
  have h₂ := card_filter_add_card_filter_not (s := Y) near
  have h₃ := hsmall.trans (Nat.mul_le_mul_right _ (pow_le_loss h.one (by decide : 11 ≤ 22)))
  have h₄ := hiso.trans (Nat.mul_le_mul_right _ (pow_le_loss h.one (by decide : 3 ≤ 22)))
  change X.card ≤ _
  calc
    _ ≤ 3 * (B^22 * L^3) := by omega
    _ ≤ B * (B^22 * L^3) := Nat.mul_le_mul_right _ h.three
    _ = B^23 * L^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (pow_le_loss h.one (by decide))

end Odd4.Cover.Graph
