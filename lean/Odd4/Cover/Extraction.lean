module

public import Odd4.Cover.Anchors
public import Odd4.Cover.Iteration

/-!
# Selecting common neighbors for every nonempty remainder

The allowed right neighbors can be anywhere in the original index set.
Averaging over their short triples gives one triple serving at least
a fraction `B^(-14)` of the current remainder. The exception estimate
for that triple does not depend on the size of that remainder.
-/

@[expose] public section

namespace Odd4.Cover

open Finset Odd4.Recovery Polynomial

private lemma reflected_card (S : Finset ℤ) (a : ℤ) :
    (S.image (fun x => a-x)).card = S.card := by
  apply card_image_of_injective
  intro x y h
  dsimp at h
  omega

theorem one_graph {B R L : ℕ} {I S : Finset ℤ} {f : ℤ → ℤ}
    (hB : 16 ≤ B) (hR : B^4 ≤ R)
    (hL : 0 < L) (hr : R ≤ L^4) (hr' : L^4 ≤ 16*R)
    (hwin : I ⊆ window (B*R)) (hf : ∀ x ∈ I, Size B R 1 2 (f x))
    (hsub : S ⊆ I) (hs : S.Nonempty)
    (hdeg : ∀ x ∈ S, R ≤ B * (partners B R I f x).card) :
    ∃ P : ℚ[X], P.natDegree ≤ 2 ∧ S.card ≤ B^14 * (matched S f P).card + B^494 * L^3 := by
  have hR₀ : 0 < R := lt_of_lt_of_le (show 0 < B^4 by positivity) hR
  have hx' (x : ℤ) (_ : x ∈ S) : partners B R I f x ⊆ window (B*R) :=
    (filter_subset _ _).trans hwin
  obtain ⟨p,X,hp,hshort,hXS,hX,hall⟩ :=
    common_nodes (le_trans (by decide) hB) hR hs (partners B R I f) hx' hdeg
  obtain ⟨x₀,hx₀⟩ := nonempty_of_card_bound (card_pos.mpr hs) hX
  have ha := (mem_partners.mp (hall _ hx₀).1).1
  have hb := (mem_partners.mp (hall _ hx₀).2.1).1
  have hc := (mem_partners.mp (hall _ hx₀).2.2).1
  have hsize (y : ℤ) (hy : y ∈ I) : Size B R 1 1 y :=
    Size.of_window (hwin hy) (by simp)
  have hlarge (x y : ℤ) (hy : y ∈ partners B R I f x) : Gap B R 1 (y-x) :=
    Gap.of_le (by rw [pow_one]; exact (mem_partners.mp hy).2.1)
  let X' := X.image fun x => p.a-x
  have hxcard : X'.card = X.card := reflected_card _ _
  have hanchor : AnchorData B R X' (fun s => f (p.a-s)) (p.b-p.a) (p.c-p.a)
      (f p.a) (f p.b) (f p.c) := by
    refine ⟨hB,hR₀,?_,?_,⟨hf _ ha,hf _ hb,hf _ hc⟩,?_,?_,?_,?_,?_⟩
    · exact ⟨sub_ne_zero.mpr hp.1.symm, sub_ne_zero.mpr hp.2.1.symm,
        sub_ne_zero.mpr (fun h => hp.2.2 (sub_left_inj.mp h.symm))⟩
    · exact ⟨Size.of_window (mem_window.mpr hshort.1) (by simp),
        Size.of_window (mem_window.mpr hshort.2) (by simp)⟩
    · intro s hs
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      rw [sub_sub_cancel]
      exact hf _ (hsub (hXS hx))
    · intro s hs
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      exact pos_of_mul_pos_right (lt_of_lt_of_le (by exact_mod_cast hR₀)
        (mem_partners.mp (hall _ hx).1).2.1) (by positivity)
    · intro s hs
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      have hx' := hsize _ (hsub (hXS hx))
      rw [show p.a-x+(p.b-p.a) = p.b-x by ring, show p.a-x+(p.c-p.a) = p.c-x by ring]
      exact ⟨(hsize _ ha).sub hx' (by omega), (hsize _ hb).sub hx' (by omega),
        (hsize _ hc).sub hx' (by omega)⟩
    · intro s hs
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      obtain ⟨hx₁,hx₂,hx₃⟩ := hall x hx
      rw [show p.a-x+(p.b-p.a) = p.b-x by ring, show p.a-x+(p.c-p.a) = p.c-x by ring]
      exact ⟨hlarge _ _ hx₁, hlarge _ _ hx₂, hlarge _ _ hx₃⟩
    · intro s hs
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      obtain ⟨hx₁,hx₂,hx₃⟩ := hall x hx
      rw [sub_sub_cancel, show p.a-x+(p.b-p.a) = p.b-x by ring,
        show p.a-x+(p.c-p.a) = p.c-x by ring]
      exact ⟨(mem_partners.mp hx₁).2.2, (mem_partners.mp hx₂).2.2,
        (mem_partners.mp hx₃).2.2⟩
  obtain ⟨T,ht,hc,hq⟩ := hanchor.quadratic hL hr hr'
  obtain ⟨P,hpd,hp⟩ := polynomial_of_quadratic hq.reflect
  have hmatched : T.card ≤ (matched S f P).card := by
    rw [← reflected_card T p.a]
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨?_,hp _ hx⟩
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (ht hs)
    rw [sub_sub_cancel]
    exact hXS hy
  rw [hxcard] at hc
  refine ⟨P,hpd,?_⟩
  calc
    S.card ≤ B^14 * X.card := hX
    _ ≤ B^14 * ((matched S f P).card + B^480 * L^3) :=
      Nat.mul_le_mul_left _ (hc.trans (Nat.add_le_add_right hmatched _))
    _ = _ := by rw [mul_add,← mul_assoc,← pow_add,show 14+480 = 494 by decide]

theorem extraction {B R L : ℕ} {I S : Finset ℤ} {f : ℤ → ℤ}
    (hB : 16 ≤ B) (hR : B^4 ≤ R)
    (hL : 0 < L) (hr : R ≤ L^4) (hr' : L^4 ≤ 16*R)
    (hwin : I ⊆ window (B*R)) (hf : ∀ x ∈ I, Size B R 1 2 (f x))
    (hsub : S ⊆ I) (hdeg : ∀ x ∈ S, R ≤ B * (partners B R I f x).card) :
    Extraction S f (B^14) (B^494 * L^3) :=
  fun _ ht hne => one_graph hB hR hL hr hr' hwin hf (ht.trans hsub) hne
    (fun x hx => hdeg x (ht hx))

end Odd4.Cover
