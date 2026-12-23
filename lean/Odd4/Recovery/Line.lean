module

public import Odd4.Recovery.Anchors

/-!
# Recovering a quadratic on a dense part of a line

For each left abscissa we require many right abscissas at which the
difference in ordinates is divisible by the difference in abscissas.
The common nodes lemma fixes three right abscissas for a large subfamily.
Translating the first of them to zero then supplies the `Anchors` data.
-/

@[expose] public section

namespace Odd4.Recovery

open Finset

/-- Right neighbors in an ambient line `I`, with the size and congruence
conditions on the difference of the two abscissas. -/
def partners (B R : ℕ) (I : Finset ℤ) (f : ℤ → ℤ) (x : ℤ) : Finset ℤ :=
  I.filter fun y => (R : ℤ) ≤ (B : ℤ) * (y-x) ∧ y-x ∣ f y - f x

@[simp] theorem mem_partners {B R : ℕ} {I : Finset ℤ} {f : ℤ → ℤ} {x y : ℤ} :
    y ∈ partners B R I f x ↔
      y ∈ I ∧ (R : ℤ) ≤ (B : ℤ) * (y-x) ∧ y-x ∣ f y - f x := by
  simp [partners]

private lemma reflected_card (S : Finset ℤ) (a : ℤ) :
    (S.image (fun x => a-x)).card = S.card := by
  apply card_image_of_injective
  intro x y h
  dsimp at h
  omega

lemma QuadraticOn.reflect {S : Finset ℤ} {a : ℤ} {f : ℤ → ℤ}
    (h : QuadraticOn S (fun s => f (a-s))) :
    QuadraticOn (S.image fun s => a-s) f := by
  obtain ⟨d,u,v,w,hd,h⟩ := h
  refine ⟨d,u,-(2*a*u+v),u*a^2+v*a+w,hd,?_⟩
  intro x hx
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
  rw [h s hs]
  ring

/-- A dense family of left points having many admissible neighbors
has a dense subfamily on a common quadratic. The right neighbors need
only belong to `I`, and can lie outside the left family `S`. -/
theorem line_quadratic {B R : ℕ} {I S : Finset ℤ} {f : ℤ → ℤ}
    (hB : 8 ≤ B) (hR : B^3200 ≤ R)
    (hwin : I ⊆ window (B*R)) (hf : ∀ x ∈ I, Size B R 1 2 (f x))
    (hsub : S ⊆ I) (hd : R ≤ B * S.card)
    (hdeg : ∀ x ∈ S, R ≤ B * (partners B R I f x).card) :
    ∃ T : Finset ℤ, T ⊆ S ∧ S.card ≤ B^334 * T.card ∧ QuadraticOn T f := by
  have hB₁ : 1 ≤ B := by omega
  have hR₀ : 0 < R := lt_of_lt_of_le (show 0 < B^3200 by positivity) hR
  have hs := nonempty_of_card_bound hR₀ hd
  have h₄ : B^4 ≤ R := loss_le hB₁ (by decide) hR
  have hx' (x : ℤ) (_ : x ∈ S) : partners B R I f x ⊆ window (B*R) :=
    (filter_subset _ _).trans hwin
  obtain ⟨p,X,hp,hshort,hXS,hX,hall⟩ :=
    common_nodes hB h₄ hs (partners B R I f) hx' hdeg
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
  have hanchor : Anchors B R X' (fun s => f (p.a-s)) (p.b-p.a) (p.c-p.a)
      (f p.a) (f p.b) (f p.c) := by
    refine ⟨hB,hR,?_,?_,?_,⟨hf _ ha,hf _ hb,hf _ hc⟩,?_,?_,?_,?_,?_⟩
    · rw [hxcard]
      exact hd.trans ((Nat.mul_le_mul_left _ hX).trans (by ring_nf; exact le_rfl))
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
  obtain ⟨T,ht,hc,hq⟩ := hanchor.quadratic
  refine ⟨T.image (fun s => p.a-s), ?_, ?_, hq.reflect⟩
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (ht hs)
    rw [sub_sub_cancel]
    exact hXS hy
  · rw [reflected_card]
    rw [hxcard] at hc
    refine hX.trans ((Nat.mul_le_mul_left _ hc).trans ?_)
    rw [← mul_assoc, ← pow_add, show 14 + 320 = 334 by decide]

end Odd4.Recovery
