module

public import Odd4.Geometry.Mixed
public import Odd4.Geometry.Forms

/-!
# Counts on individual two-dimensional slices

The integer parameters `a,b` on each slice determine a point uniquely.
After clearing denominators the equation has coefficients `A,B,C,D,E,F`.
Only the first five enter the size estimates. In particular the estimates
are uniform in the level of the original polynomial.
-/

@[expose] public section

namespace Odd4.Geometry

open Finset Odd4.Recovery

structure Slice {α : Type} (P R : ℕ) (S : Finset α) (a b : α → ℤ)
    (A B C D E F : ℤ) : Prop where
  inj : ∀ x ∈ S, ∀ y ∈ S, a x = a y → b x = b y → x = y
  first : ∀ x ∈ S, Size P R 80 1 (a x)
  second : ∀ x ∈ S, Size P R 80 1 (b x)
  sizeA : Size P R 150 0 A
  sizeB : Size P R 150 0 B
  sizeC : Size P R 150 0 C
  sizeD : Size P R 250 1 D
  sizeE : Size P R 250 1 E
  eqn : ∀ x ∈ S, A*(a x)^2 + 2*B*a x*b x + C*(b x)^2 + D*a x + E*b x + F = 0

namespace Slice

variable {α : Type} {P R : ℕ} {S : Finset α} {a b : α → ℤ} {A B C D E F : ℤ}
variable (h : Slice P R S a b A B C D E F) (p : Budget P R)

include h p

/-- A nonzero quadratic coefficient or a nonzero constant linear slope
leaves at most two choices of the first parameter per second parameter. -/
theorem crude (hn : A ≠ 0 ∨ (B = 0 ∧ D ≠ 0)) : S.card ≤ P^82 * R := by
  have hcount : S.card ≤ 2 * (window (P^80 * R)).card := by
    apply card_le_mul_card_image_of_maps_to (f := b) (fun x hx => (h.second _ hx).mem_one)
    intro t _
    let T := S.filter fun x => b x = t
    by_contra! hmany
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hmany
    have hneq (r : α) (hr : r ∈ T) (s : α) (hs : s ∈ T) (hne : r ≠ s) : a r ≠ a s :=
      fun he => hne (h.inj _ (mem_filter.mp hr).1 _ (mem_filter.mp hs).1 he
        ((mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm))
    have hline (r : α) (hr : r ∈ T) (hne : x ≠ r) :
        A * (a x + a r) + 2*B*t + D = 0 := by
      have h₁ := h.eqn _ (mem_filter.mp hx).1
      have h₂ := h.eqn _ (mem_filter.mp hr).1
      rw [(mem_filter.mp hx).2] at h₁
      rw [(mem_filter.mp hr).2] at h₂
      apply mul_left_cancel₀ (sub_ne_zero.mpr (hneq x hx r hr hne))
      linear_combination h₁ - h₂
    have h₁ := hline y hy hxy
    have h₂ := hline z hz hxz
    rcases hn with ha | ⟨hb,hd⟩
    · have he : A * (a y - a z) = 0 := by linear_combination h₁ - h₂
      exact hneq y hy z hz hyz (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ha))
    · rw [hb,mul_zero,zero_mul,add_zero] at h₁ h₂
      have he : A * (a y - a z) = 0 := by linear_combination h₁ - h₂
      have ha := (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (hneq y hy z hz hyz))
      exact hd (by simpa [ha] using h₁)
  exact hcount.trans ((Nat.mul_le_mul p.two (p.window_bound 80)).trans
    (by rw [← mul_assoc,← pow_succ']))

/-- Completing both squares replaces the level by an integer represented
by a positive binary form. A single solution bounds that integer. -/
theorem definite (hΔ : 0 < A*C-B^2) : S.card ≤ P^3 := by
  by_cases hne : S.Nonempty
  · let Δ := A*C-B^2
    let t := A*E-B*D
    let X (x : α) := 2*A*a x + 2*B*b x + D
    let Y (x : α) := 2*Δ*b x + t
    let N := t^2 + Δ*(D^2 - 4*A*F)
    let g (x : α) : Binary.Pair := (Y x,X x)
    have ha : A ≠ 0 := by
      intro he
      rw [he,zero_mul] at hΔ
      exact (sq_nonneg _).not_gt (sub_pos.mp hΔ)
    have hΔ' : 0 < Δ := hΔ
    have hinj : Set.InjOn g (↑S : Set α) := by
      intro x hx y hy he
      obtain ⟨heY,heX⟩ := Prod.mk.inj he
      dsimp [Y,X] at heY heX
      have hb := mul_left_cancel₀ (by positivity : (2 : ℤ)*Δ ≠ 0) (add_right_cancel heY)
      rw [hb] at heX
      exact h.inj x hx y hy (mul_left_cancel₀ (mul_ne_zero (by decide) ha)
        (add_right_cancel (add_right_cancel heX))) hb
    have hrep (x : α) (hx : x ∈ S) : Binary.form Δ (g x) = N := by
      simp only [Binary.form,g,X,Y,N,t,Δ]
      linear_combination 4*A*(A*C-B^2) * h.eqn x hx
    have htwo : Size P R 1 0 2 := by simpa [Size] using (show (2 : ℤ) ≤ P by exact_mod_cast p.two)
    have ht : Size P R 401 1 t := (h.sizeA.mul h.sizeE).sub (h.sizeB.mul h.sizeD) p.two
    have hdelta : Size P R 301 0 Δ := (h.sizeA.mul h.sizeC).sub h.sizeB.sq p.two
    obtain ⟨x,hx⟩ := hne
    have hX : Size P R 251 1 (X x) :=
      (((htwo.mul h.sizeA).mul (h.first x hx)).add
        ((htwo.mul h.sizeB).mul (h.second x hx)) p.two).add h.sizeD p.two
    have hY : Size P R 402 1 (Y x) :=
      ((htwo.mul hdelta).mul (h.second x hx)).add ht p.two
    have hn : Size P R 805 2 N := by
      rw [← hrep _ hx]
      exact hY.sq.add (hdelta.mul hX.sq) p.two
    have hτ := p.divisor_size (by decide) hn
    have hs : ∀ z ∈ S.image g, Binary.form Δ z = N := by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact hrep w hw
    rw [← card_image_of_injOn hinj]
    refine (Binary.count hΔ' hs).trans ?_
    have hP := p.base
    have hP₂ : 1 ≤ P^2 := Nat.one_le_pow _ _ p.one
    calc
      _ ≤ 1 + 10*P^2 := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hτ 2)) 1
      _ ≤ 16*P^2 := by omega
      _ ≤ P^3 := by rw [pow_succ' P 2]; exact Nat.mul_le_mul_right _ hP
  · simp [not_nonempty_iff_eq_empty.mp hne]

/-- A nonzero quadratic direction and a nonzero linear slope in a kernel
direction give a square-root bound on the size of each slice. -/
theorem mixed (ha : A ≠ 0) (hb : B = 0) (hc : C = 0) (he : E ≠ 0) :
    S.card ^ 2 ≤ P^85 * R := by
  let α₀ := -4*A*E
  let c₀ := D^2 - 4*A*F
  let g (x : α) : Binary.Pair := (2*A*a x + D, b x)
  have hinj : Set.InjOn g (↑S : Set α) := by
    intro x hx y hy hxy
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hxy
    exact h.inj x hx y hy (mul_left_cancel₀ (mul_ne_zero (by decide) ha)
      (add_right_cancel h₁)) h₂
  have hne : α₀ ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) ha) he
  have hsol (x : Binary.Pair) (hx : x ∈ S.image g) : x.1^2 = α₀*x.2 + c₀ := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have hy' := h.eqn _ hy
    rw [hb,hc] at hy'
    dsimp [g,α₀,c₀]
    linear_combination 4*A * hy'
  have hs (x : Binary.Pair) (hx : x ∈ S.image g) : |x.2| ≤ (↑(P^80 * R : ℕ) : ℤ) := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_window.mp (h.second y hy).mem_one
  have hM : 2 * (P^80 * R) ≤ P^81 * R := by
    rw [pow_succ' P 80,mul_assoc]
    exact Nat.mul_le_mul_right _ p.two
  have hτ (t : ℤ) (ht : t ∈ window (2 * (P^80 * R))) :
      (α₀*t).natAbs.divisors.card ≤ P := by
    have h₄ : Size P R 1 0 (-4) := by
      simpa [Size] using (show (4 : ℤ) ≤ P by exact_mod_cast p.four)
    have hf : Size P R 401 1 α₀ := (h₄.mul h.sizeA).mul h.sizeE
    have ht' : Size P R 81 1 t := Size.of_window ht (by simpa using hM)
    exact p.divisor_size (by decide) (hf.mul ht')
  have hcount := Binary.mixed_count hne hsol hs hτ
  rw [card_image_of_injOn hinj] at hcount
  have hcard : (window (2 * (P^80 * R))).card ≤ P^82 * R := by
    refine le_trans (card_le_card ?_) (p.window_bound 81)
    intro x hx
    exact mem_window.mpr ((mem_window.mp hx).trans (by exact_mod_cast hM))
  have hb' : 2 * P * (window (2 * (P^80 * R))).card ≤ P^84 * R := by
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ p.two) hcard) ?_
    rw [← mul_assoc,← pow_two,← pow_add]
  have hp := p.base
  have hP₁ := p.oneR
  have hbound : 2 * (P^84 * R) ≤ P^85 * R := by
    rw [pow_succ' P 84,mul_assoc]
    exact Nat.mul_le_mul_right _ p.two
  by_cases hsmall : S.card ≤ 3
  · have hp₁ : 16 ≤ P^85 * R :=
      hp.trans (le_trans (by simpa using pow_le_loss p.one (by decide : 1 ≤ 85))
        (Nat.le_mul_of_pos_right _ p.posR))
    exact (Nat.pow_le_pow_left hsmall 2).trans (le_trans (by decide : 3^2 ≤ 16) hp₁)
  · have hsq : 4*S.card ≤ S.card^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

end Slice
end Odd4.Geometry
