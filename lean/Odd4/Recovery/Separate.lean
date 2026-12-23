module

public import Odd4.Recovery.Axes
public import Odd4.Recovery.Line

/-!
# Passing from many congruences to separate quadraticity

On each of the long fibers select the quadratic subset given by the
one-dimensional argument. The choices are made independently on the
different fibers. Combining those choices preserves a fixed inverse
power of the loss parameter. Iterating over the axes preserves every
quadratic relation obtained in a previous step.
-/

@[expose] public section

namespace Odd4.Recovery

open Finset Function

variable {B C R : ℕ} {X Y Z : Finset Point} {f : Point → ℤ} {i : Fin 4}

/-- Agreement with one rational quadratic on each coordinate line
parallel to axis `i`. The quadratic can vary from line to line. -/
def Along (X : Finset Point) (i : Fin 4) (f : Point → ℤ) : Prop :=
  ∀ x : Point, QuadraticOn (axis X i x) (fun t => f (update x i t))

def Separate (X : Finset Point) (f : Point → ℤ) : Prop := ∀ i, Along X i f

/-- The many-neighbor hypothesis, in coordinates where a given direction
is parallel to the `i`th axis. -/
def Rich (B R : ℕ) (Y X : Finset Point) (f : Point → ℤ) (i : Fin 4) : Prop :=
  ∀ x ∈ X, R ≤ B *
    (partners B R (axis Y i x) (fun t => f (update x i t)) (x i)).card

lemma QuadraticOn.mono {s t : Finset ℤ} {g : ℤ → ℤ}
    (h : QuadraticOn s g) (hsub : t ⊆ s) : QuadraticOn t g := by
  obtain ⟨d,a,b,c,hd,h⟩ := h
  exact ⟨d,a,b,c,hd,fun x hx => h _ (hsub hx)⟩

lemma Along.mono (h : Along X i f) (hsub : Z ⊆ X) : Along Z i f :=
  fun x => (h x).mono (axis_mono hsub i x)

lemma Rich.mono (h : Rich B R Y X f i) (hR : 0 < R) (hB : B ≤ C)
    (hsub : Z ⊆ X) : Rich C R Y Z f i := by
  intro x hx
  refine (h x (hsub hx)).trans (Nat.mul_le_mul hB (card_le_card ?_))
  intro t ht
  obtain ⟨ht, hgap, hd⟩ := mem_partners.mp ht
  have hp : 0 < t-x i := pos_of_mul_pos_right
    (lt_of_lt_of_le (by exact_mod_cast hR) hgap) (by positivity)
  exact mem_partners.mpr ⟨ht,hgap.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hp.le),hd⟩

/-- Combine large quadratic subsets of individual lines, keeping the
proportion promised on every line selected by `Z`. -/
private lemma combine_lines (hz : Z ⊆ X)
    (hline : ∀ z ∈ Z.image (omitCoord i), ∃ T : Finset ℤ,
      T ⊆ axis X i z ∧ (axis X i z).card ≤ C * T.card ∧
      QuadraticOn T (fun t => f (update z i t))) :
    ∃ W : Finset Point, W ⊆ X ∧ Z.card ≤ C * W.card ∧ Along W i f := by
  classical
  let P := Z.image (omitCoord i)
  choose! T hT hcard hquad using hline
  let W := X.filter fun x => omitCoord i x ∈ P ∧ x i ∈ T (omitCoord i x)
  have hproj (z : Point) (hz : z ∈ P) : omitCoord i z = z := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact omitCoord_update _ _ _
  have haxis (z : Point) (hz : z ∈ P) : T z ⊆ axis W i z := by
    intro t ht
    apply mem_axis.mpr
    refine mem_filter.mpr ⟨mem_axis.mp (hT _ hz ht), ?_⟩
    rw [omitCoord_update, hproj _ hz, update_self]
    exact ⟨hz,ht⟩
  refine ⟨W,filter_subset _ _,?_,?_⟩
  · have hcount (z : Point) (hz' : z ∈ P) :
        (Z.filter fun x => omitCoord i x = z).card ≤
        C * (W.filter fun x => omitCoord i x = z).card := by
      have h₁ := card_le_card (axis_mono hz i z)
      have h₂ := (hcard z hz').trans (Nat.mul_le_mul_left _ (card_le_card (haxis z hz')))
      have he := h₁.trans h₂
      simpa only [axis_card, hproj _ hz'] using he
    rw [card_eq_sum_card_fiberwise (s := Z) (t := P) (f := omitCoord i)
      (fun x hx => mem_image_of_mem _ hx)]
    refine (sum_le_sum hcount).trans ?_
    rw [← Finset.mul_sum, sum_card_fiberwise_eq_card_filter]
    exact Nat.mul_le_mul_left _ (card_filter_le _ _)
  · intro x
    by_cases hp : omitCoord i x ∈ P
    · have hq := hquad _ hp
      simp only [update_omitCoord] at hq
      apply hq.mono
      intro t ht
      have h := (mem_filter.mp (mem_axis.mp ht)).2.2
      simpa only [omitCoord_update, update_self] using h
    · refine ⟨1,0,0,0,one_ne_zero,?_⟩
      intro t ht
      have h := (mem_filter.mp (mem_axis.mp ht)).2.1
      exact (hp (by simpa only [omitCoord_update] using h)).elim

lemma cube_mono {M N : ℕ} (h : M ≤ N) : cube M ⊆ cube N := by
  intro x hx
  apply mem_cube.mpr
  intro i
  have := mem_cube.mp hx i
  omega

lemma Size.change_base {k : ℕ} {x : ℤ} (h : Size B R 1 k x) (hB : B ≤ C) :
    Size C R 1 k x := by
  unfold Size at h ⊢
  simp only [pow_one] at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity))

/-- One coordinate extraction. The exponent in the density bound pays
for discarding short lines and then using the line theorem with loss `B^8`. -/
theorem extract_axis (hB : 8 ≤ B) (hR : B^25600 ≤ R)
    (hY : Y ⊆ cube (B*R)) (hf : ∀ y ∈ Y, Size B R 1 2 (f y))
    (hX : X ⊆ Y) (hd : R^4 ≤ B * X.card) (hr : Rich B R Y X f i) :
    ∃ W : Finset Point, W ⊆ X ∧ R^4 ≤ B^3000 * W.card ∧ Along W i f := by
  have hB₁ : 1 ≤ B := by omega
  have hB₈ : B ≤ B^8 := by simpa using pow_le_loss hB₁ (by decide : 1 ≤ 8)
  have hR₁ : 1 ≤ R := loss_le hB₁ (a := 0) (by decide) hR
  have hR' : (B^8)^3200 ≤ R := by rw [← pow_mul, show 8 * 3200 = 25600 by decide]; exact hR
  obtain ⟨Z,hz,hcount,hzrich⟩ := dense_axis hB hR₁ (hX.trans hY) hd i
  have hr' := hr.mono hR₁ hB₈ (Subset.refl _)
  have hy' := hY.trans (cube_mono (Nat.mul_le_mul_right R hB₈))
  have hline (z : Point) (hz' : z ∈ Z.image (omitCoord i)) :
      ∃ T : Finset ℤ, T ⊆ axis X i z ∧ (axis X i z).card ≤ (B^8)^334 * T.card ∧
      QuadraticOn T (fun t => f (update z i t)) := by
    have hdz : R ≤ B^8 * (axis X i z).card := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
      simpa only [omitCoord, axis_update] using hzrich x hx
    apply line_quadratic (base_pow hB (by decide)) hR' (axis_in_window hy' i z)
      (fun t ht => (hf _ (mem_axis.mp ht)).change_base hB₈) (axis_mono hX i z) hdz
    intro t ht
    have h := hr' _ (mem_axis.mp ht)
    simpa only [axis_update, update_idem, update_self] using h
  obtain ⟨W,hw,hcw,hq⟩ := combine_lines hz hline
  refine ⟨W,hw,?_,hq⟩
  calc
    R^4 ≤ B * X.card := hd
    _ ≤ B * (B * ((B^8)^334 * W.card)) :=
      Nat.mul_le_mul_left _ (hcount.trans (Nat.mul_le_mul (by omega) hcw))
    _ = B^(1+1+8*334) * W.card := by
      rw [← pow_mul, pow_add, pow_add, pow_one, mul_assoc, mul_assoc]
    _ ≤ B^3000 * W.card := Nat.mul_le_mul_right _ (pow_le_loss hB₁ (by decide))

/-- Apply the one-dimensional argument along all four axes. -/
theorem extract_separate (hB : 8 ≤ B) (hR : B^(3000^4 * 25600) ≤ R)
    (hY : Y ⊆ cube (B*R)) (hf : ∀ y ∈ Y, Size B R 1 2 (f y))
    (hX : X ⊆ Y) (hd : R^4 ≤ B * X.card) (hr : ∀ i, Rich B R Y X f i) :
    ∃ W : Finset Point, W ⊆ X ∧ R^4 ≤ B^(3000^4) * W.card ∧ Separate W f := by
  have hB₁ : 1 ≤ B := by omega
  have hR₁ : 1 ≤ R := loss_le hB₁ (a := 0) (by decide) hR
  have haxes (J : Finset (Fin 4)) :
      ∃ W : Finset Point, W ⊆ X ∧ R^4 ≤ B^(3000^J.card) * W.card ∧
        ∀ i ∈ J, Along W i f := by
    induction J using Finset.induction_on with
    | empty => exact ⟨X, Subset.refl _, by simpa using hd, by simp⟩
    | @insert i J hi ih =>
      obtain ⟨W,hw,hdw,hq⟩ := ih
      have hp : 1 ≤ 3000^J.card := Nat.one_le_pow _ _ (by decide)
      have hb : B ≤ B^(3000^J.card) := by simpa using pow_le_loss hB₁ hp
      have hj : J.card ≤ 4 := by simpa using card_le_univ J
      have hs : (B^(3000^J.card))^25600 ≤ R := by
        rw [← pow_mul]
        apply le_trans _ hR
        exact pow_le_loss hB₁ (Nat.mul_le_mul_right 25600
          (Nat.pow_le_pow_right (show 0 < 3000 by decide) hj))
      obtain ⟨Z,hz,hdz,hzi⟩ := extract_axis (hB.trans hb) hs
        (hY.trans (cube_mono (Nat.mul_le_mul_right R hb)))
        (fun y hy => (hf y hy).change_base hb) (hw.trans hX) hdw ((hr i).mono hR₁ hb hw)
      refine ⟨Z,hz.trans hw,?_,?_⟩
      · rw [card_insert_of_notMem hi, pow_succ 3000 J.card, pow_mul]
        exact hdz
      · intro j hj'
        rcases mem_insert.mp hj' with rfl | hj'
        · exact hzi
        · exact (hq _ hj').mono hz
  obtain ⟨W,hw,hdw,hq⟩ := haxes univ
  exact ⟨W,hw,by simpa only [card_univ,Fintype.card_fin] using hdw,
    fun i => hq i (mem_univ _)⟩

end Odd4.Recovery
