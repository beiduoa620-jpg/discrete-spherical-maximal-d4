module

public import Odd4.Recovery.Line

/-!
# Integer quadratic interpolation with two choices of nodes

The product of the three pairwise differences clears all Lagrange
denominators. Nearby nodes give a small such product. A second triple
on the same line, now widely separated, estimates each coefficient.
The identity comparing those computations holds because both triples
evaluate the same rational quadratic.
-/

@[expose] public section

namespace Odd4.Recovery

open Finset

namespace Nodes

/-- Signed Vandermonde product for quadratic interpolation. -/
def den (p : Nodes) : ℤ := (p.a-p.b) * (p.a-p.c) * (p.b-p.c)

/-- Constant coefficient after clearing the denominator `p.den`. -/
def coef₀ (p : Nodes) (f : ℤ → ℤ) : ℤ :=
  ((p.b-p.c)*p.b*p.c) * f p.a + ((p.c-p.a)*p.c*p.a) * f p.b +
    ((p.a-p.b)*p.a*p.b) * f p.c

/-- Linear coefficient after clearing the denominator `p.den`. -/
def coef₁ (p : Nodes) (f : ℤ → ℤ) : ℤ :=
  (-((p.b-p.c)*(p.b+p.c))) * f p.a + (-((p.c-p.a)*(p.c+p.a))) * f p.b +
    (-((p.a-p.b)*(p.a+p.b))) * f p.c

/-- Quadratic coefficient after clearing the denominator `p.den`. -/
def coef₂ (p : Nodes) (f : ℤ → ℤ) : ℤ :=
  (p.b-p.c) * f p.a + (p.c-p.a) * f p.b + (p.a-p.b) * f p.c

variable {p q : Nodes} {S : Finset ℤ} {f : ℤ → ℤ} {B R k : ℕ}

theorem den_ne_zero (h : p.Distinct) : p.den ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h.1) (sub_ne_zero.mpr h.2.1))
    (sub_ne_zero.mpr h.2.2)

private theorem coefficients {d a b c : ℤ} (hp : p.In S)
    (h : ∀ t ∈ S, d * f t = a*t^2 + b*t + c) :
    d * p.coef₀ f = p.den * c ∧ d * p.coef₁ f = p.den * b ∧ d * p.coef₂ f = p.den * a := by
  have ha := h _ hp.1
  have hb := h _ hp.2.1
  have hc := h _ hp.2.2
  unfold coef₀ coef₁ coef₂ den
  refine ⟨?_,?_,?_⟩
  · linear_combination (p.b-p.c)*p.b*p.c * ha + (p.c-p.a)*p.c*p.a * hb +
      (p.a-p.b)*p.a*p.b * hc
  · linear_combination -((p.b-p.c)*(p.b+p.c)) * ha - ((p.c-p.a)*(p.c+p.a)) * hb -
      ((p.a-p.b)*(p.a+p.b)) * hc
  · linear_combination (p.b-p.c) * ha + (p.c-p.a) * hb + (p.a-p.b) * hc

theorem interpolate (hp : p.In S) (h : QuadraticOn S f) {t : ℤ} (ht : t ∈ S) :
    p.den * f t = p.coef₂ f * t^2 + p.coef₁ f * t + p.coef₀ f := by
  obtain ⟨d,a,b,c,hd,hf⟩ := h
  obtain ⟨h₀,h₁,h₂⟩ := coefficients hp hf
  apply mul_left_cancel₀ hd
  linear_combination p.den * hf t ht - t^2 * h₂ - t * h₁ - h₀

private theorem compare_nodes (hp : p.In S) (hq : q.In S) (h : QuadraticOn S f) :
    q.den * p.coef₀ f = p.den * q.coef₀ f ∧
    q.den * p.coef₁ f = p.den * q.coef₁ f ∧
    q.den * p.coef₂ f = p.den * q.coef₂ f := by
  obtain ⟨d,a,b,c,hd,hf⟩ := h
  obtain ⟨hp₀,hp₁,hp₂⟩ := coefficients hp hf
  obtain ⟨hq₀,hq₁,hq₂⟩ := coefficients hq hf
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ hd
  · linear_combination q.den * hp₀ - p.den * hq₀
  · linear_combination q.den * hp₁ - p.den * hq₁
  · linear_combination q.den * hp₂ - p.den * hq₂

theorem short_den (hB : 2 ≤ B) (hp : p.Short (B^4)) : Size B R 13 0 p.den := by
  have hba : Size B R 4 0 (p.b-p.a) := Size.of_window (mem_window.mpr hp.1) (by simp)
  have hca : Size B R 4 0 (p.c-p.a) := Size.of_window (mem_window.mpr hp.2) (by simp)
  have hbc : Size B R 5 0 (p.b-p.c) := by
    simpa only [sub_sub_sub_cancel_right] using! hba.sub hca hB
  have hab : Size B R 4 0 (p.a-p.b) := by simpa only [neg_sub] using hba.neg
  have hac : Size B R 4 0 (p.a-p.c) := by simpa only [neg_sub] using hca.neg
  exact (hab.mul hac).mul hbc

private theorem coef_size (hB : 2 ≤ B) (hwin : S ⊆ window (B*R)) (hq : q.In S)
    (hf : ∀ x ∈ S, Size B R 1 k (f x)) :
    Size B R 7 (k+3) (q.coef₀ f) ∧ Size B R 7 (k+2) (q.coef₁ f) ∧
      Size B R 7 (k+1) (q.coef₂ f) := by
  have hx (t : ℤ) (ht : t ∈ S) : Size B R 1 1 t := Size.of_window (hwin ht) (by simp)
  have ha := hx _ hq.1
  have hb := hx _ hq.2.1
  have hc := hx _ hq.2.2
  have hfa := hf _ hq.1
  have hfb := hf _ hq.2.1
  have hfc := hf _ hq.2.2
  have h₀ : Size B R 7 (3+k) (q.coef₀ f) :=
    (((((hb.sub hc hB).mul hb).mul hc).mul hfa).add
      ((((hc.sub ha hB).mul hc).mul ha).mul hfb) hB).add
      ((((ha.sub hb hB).mul ha).mul hb).mul hfc) hB
  have h₁ : Size B R 7 (2+k) (q.coef₁ f) :=
    ((((hb.sub hc hB).mul (hb.add hc hB)).neg.mul hfa).add
      (((hc.sub ha hB).mul (hc.add ha hB)).neg.mul hfb) hB).add
      (((ha.sub hb hB).mul (ha.add hb hB)).neg.mul hfc) hB
  have h₂ : Size B R 5 (1+k) (q.coef₂ f) :=
    (((hb.sub hc hB).mul hfa).add ((hc.sub ha hB).mul hfb) hB).add
      ((ha.sub hb hB).mul hfc) hB
  rw [Nat.add_comm 3] at h₀
  rw [Nat.add_comm 2] at h₁
  rw [Nat.add_comm 1] at h₂
  exact ⟨h₀,h₁,h₂.enlarge (by omega) (by decide)⟩

private theorem cancel_den {x : ℤ} (hr : 0 < R) (hq : q.Far B R)
    (h : Size B R 20 (k+3) (q.den * x)) : Size B R 29 k x := by
  rw [den, mul_comm _ x, ← mul_assoc, ← mul_assoc] at h
  have h₁ := hq.2.2.cancel (n := k+2) hr h
  have h₂ := hq.2.1.cancel (n := k+1) hr h₁
  exact hq.1.cancel (n := k) hr h₂

/-- Bounds on the three integer coefficients of the interpolant, with
one extra factor of `R` on each successive coefficient. -/
theorem interpolation_bounds (hB : 8 ≤ B) (hR : B^4 ≤ R)
    (hwin : S ⊆ window (B*R)) (hd : R ≤ B*S.card)
    (hp : p.In S) (hshort : p.Short (B^4))
    (h : QuadraticOn S f) (hf : ∀ x ∈ S, Size B R 1 k (f x)) :
    Size B R 29 k (p.coef₀ f) ∧ Size B R 29 k (p.coef₁ f * (R : ℤ)) ∧
      Size B R 29 k (p.coef₂ f * (R : ℤ) * (R : ℤ)) := by
  have hr : 0 < R := lt_of_lt_of_le (show 0 < B^4 by positivity) hR
  obtain ⟨q,hq,hfar⟩ := far_nodes hB hR hd
  obtain ⟨h₀,h₁,h₂⟩ := coef_size (by omega) hwin hq hf
  obtain ⟨he₀,he₁,he₂⟩ := compare_nodes hp hq h
  have hden : Size B R 13 0 p.den := short_den (by omega) hshort
  have hr' : Size B R 0 1 (R : ℤ) := by simp [Size]
  refine ⟨cancel_den hr hfar ?_,cancel_den hr hfar ?_,cancel_den hr hfar ?_⟩
  · rw [he₀]
    simpa only [Nat.zero_add] using! hden.mul h₀
  · rw [← mul_assoc, he₁]
    simpa only [Nat.zero_add] using! (hden.mul h₁).mul hr'
  · rw [← mul_assoc, ← mul_assoc, he₂]
    simpa only [Nat.zero_add] using! ((hden.mul h₂).mul hr').mul hr'

end Nodes
lemma Size.cancel_R {B R m k : ℕ} {x : ℤ} (hR : 0 < R)
    (h : Size B R m (k+1) (x * R)) : Size B R m k x := by
  have hgap : Gap B R 0 (R : ℤ) := by simp [Gap]
  simpa only [Nat.zero_add] using hgap.cancel hR (n := k) h

lemma Size.zero_of_small {B R m : ℕ} {x : ℤ} (hR : B^m < R)
    (h : Size B R m 0 (x * R)) : x = 0 := by
  have hgap : Gap B R 0 (R : ℤ) := by simp [Gap]
  exact hgap.force_zero (by simpa only [Nat.zero_add] using hR) h

end Odd4.Recovery
