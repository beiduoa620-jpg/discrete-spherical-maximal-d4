module

public import Odd4.Recovery.Directions
public import Odd4.Recovery.Pullback

/-!
# Recovery of a quadratic on a positive proportion of the box

This proves the assertion `Odd4.Recovery.Statement`. The one-dimensional
input is a three-anchor argument using integral divided differences.
The four-dimensional part extracts the coordinate contributions in
succession, so the total degree bound is preserved at every step.
-/

@[expose] public section

namespace Odd4.Recovery

open Finset Matrix Function

lemma Fits.enlarge {R B C : ℕ} {E : Finset Point} {n : Point → ℕ}
    (h : Fits R B E n) (hB : B ≤ C) : Fits R C E n := by
  obtain ⟨A,l,c,d,hd,hdb,hs,hA,hl,hc,he⟩ := h
  have hb : (B : ℤ) ≤ C := by exact_mod_cast hB
  exact ⟨A,l,c,d,hd,hdb.trans hB,hs,fun i j => (hA _ _).trans hb,
    fun i => (hl i).trans (mul_le_mul_of_nonneg_left hb (by positivity)),
    hc.trans (mul_le_mul_of_nonneg_left hb (by positivity)),he⟩

private theorem recover_in_coordinates {B R : ℕ} {X Y : Finset Point} {f : Point → ℤ}
    (hB : 8 ≤ B) (hR : ((B^(3000^4))^(1000^4))^240 ≤ R)
    (hY : Y ⊆ cube (B*R)) (hf : ∀ y ∈ Y, Size B R 1 2 (f y))
    (hX : X ⊆ Y) (hd : R^4 ≤ B * X.card) (hr : ∀ i, Rich B R Y X f i) :
    ∃ W : Finset Point, W ⊆ Y ∧ R^4 ≤ (B^(3000^4))^(1000^4) * W.card ∧
      IntegralQuad ((B^(3000^4))^(1000^4)) R W f := by
  have hB₁ : 1 ≤ B := by omega
  have hb : B ≤ B^(3000^4) := by simpa using pow_le_loss hB₁ (by decide : 1 ≤ 3000^4)
  have h₁ : (B^(3000^4))^(1000^4 * 240) ≤ R := by rw [pow_mul]; exact hR
  have h₂ : B^(3000^4 * 25600) ≤ R := by
    rw [pow_mul]
    exact loss_le (by omega) (by decide) h₁
  obtain ⟨Z,hz,hzd,hsep⟩ := extract_separate hB h₂ hY hf hX hd hr
  have hzy := hz.trans hX
  obtain ⟨W,hw,hwd,hq⟩ := Expansion.recover (hB.trans hb) h₁
    ((hzy.trans hY).trans (cube_mono (Nat.mul_le_mul_right R hb))) hzd hsep
    (fun x hx => (hf x (hzy hx)).change_base hb)
  exact ⟨W,hw.trans hzy,hwd,hq⟩

private theorem from_coordinates {R B : ℕ} {n : Point → ℕ} {X : Finset Point}
    {T : Mat} {D : ℤ} {f : Point → ℤ} {Z : Finset Point}
    (hB : 4 ≤ B) (ht : Injective T.mulVec) (hD : 0 < D) (hDb : D ≤ (B : ℤ))
    (hT : ∀ i j, |T i j| ≤ (B : ℤ))
    (hlink : ∀ x ∈ X, f (T *ᵥ x) = D * (n x : ℤ))
    (hz : Z ⊆ X.image T.mulVec) (hzd : R^4 ≤ B * Z.card) (hq : IntegralQuad B R Z f) :
    ∃ E : Finset Point, E ⊆ X ∧ R^4 ≤ B * E.card ∧ Fits R (B^6) E n := by
  let E := X.filter fun x => T *ᵥ x ∈ Z
  have him : E.image T.mulVec = Z := by
    ext z
    rw [mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (mem_filter.mp hx).2
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hz h)
      exact ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩
  refine ⟨E,filter_subset _ _,?_,?_⟩
  · rw [← him, card_image_of_injective _ ht] at hzd
    exact hzd
  · apply pullback hB hD hDb hT (f := f) (fun x hx => hlink x (mem_filter.mp hx).1)
    rw [him]
    exact hq

/-- Polynomial recovery for every natural-number scale and height
satisfying a fixed power separation. -/
theorem recovery : Statement := by
  refine ⟨256 * (3000^4 * (1000^4 * 240)), ?_⟩
  intro R H hH hR X n hX hx hn hfull
  let B := H^256
  let L := (B^(3000^4))^(1000^4)
  have hR' : L^240 ≤ R := by
    rw [pow_mul H 256, pow_mul (H^256) (3000^4),pow_mul _ (1000^4)] at hR
    exact hR
  have hH₁ : 1 ≤ H := by omega
  have hB : 8 ≤ B := by
    exact le_trans (by decide : 8 ≤ 2^3) ((Nat.pow_le_pow_left hH 3).trans
      (pow_le_loss hH₁ (by decide)))
  have hHB : H^12 ≤ B := pow_le_loss hH₁ (by decide)
  have hBL : B ≤ L := by
    have hB' : 1 ≤ B := by omega
    have h₁ : B ≤ B^(3000^4) := by simpa using pow_le_loss hB' (by decide : 1 ≤ 3000^4)
    have h₂ : B^(3000^4) ≤ (B^(3000^4))^(1000^4) := by
      simpa using pow_le_loss (hB'.trans h₁) (by decide : 1 ≤ 1000^4)
    exact h₁.trans h₂
  have hR₀ : 0 < R := lt_of_lt_of_le (pow_pos (by omega : 0 < L) 240) hR'
  -- Fix the same four independent directions at a large subset W of the centers.
  obtain ⟨u,W,hdet,hw,hwn,hcard,hgood⟩ := fixed_directions hH hX hfull
  obtain ⟨x₀,hx₀⟩ := hwn
  obtain ⟨T,D,ht⟩ := exists_transform hH hdet (fun i => (hgood x₀ hx₀ i).2.1)
  let f (y : Point) := D * (n (invFun T.mulVec y) : ℤ)
  have hlink (x : Point) (_ : x ∈ X) : f (T *ᵥ x) = D * (n x : ℤ) := by
    unfold f
    rw [leftInverse_invFun ht.inj x]
  -- Both step lengths and ordinates acquire the factor D.
  have hr := ht.rich hH hw hgood hlink
  have him : (X.image T.mulVec).card ≤ H^48 * (W.image T.mulVec).card := by
    rw [card_image_of_injective _ ht.inj,card_image_of_injective _ ht.inj]
    exact hcard
  have hd := rich_density hH (image_nonempty.mpr (show W.Nonempty from ⟨x₀,hx₀⟩)) him hr
  obtain ⟨Z,hz,hzd,hq⟩ := recover_in_coordinates hB hR'
    ((ht.image_box hH hx).trans (cube_mono (Nat.mul_le_mul_right R hHB)))
    (fun y hy => (ht.image_values hH hn hlink y hy).change_base hHB) (image_subset_image hw)
    hd (fun i => (hr i).mono hR₀ hHB (Subset.refl _))
  -- Pull the resulting quadratic back through T and symmetrize its matrix.
  have hbound : (H : ℤ)^9 ≤ L := by
    exact_mod_cast (pow_le_loss hH₁ (by decide : 9 ≤ 12)).trans (hHB.trans hBL)
  obtain ⟨E,he,hed,hfit⟩ := from_coordinates (by omega : 4 ≤ L) ht.inj ht.positive
    (ht.factor.trans hbound) (fun i j => (ht.entries i j).trans hbound) hlink hz hzd hq
  rw [pow_mul H 256, pow_mul (H^256) (3000^4), pow_mul _ (1000^4)]
  change ∃ F : Finset Point, F ⊆ X ∧ R^4 ≤ L^240 * F.card ∧ Fits R (L^240) F n
  have hL : 1 ≤ L := by omega
  exact ⟨E,he,hed.trans (Nat.mul_le_mul_right _
    (by simpa using pow_le_loss hL (by decide : 1 ≤ 240))),
    hfit.enlarge (pow_le_loss hL (by decide))⟩

end Odd4.Recovery
