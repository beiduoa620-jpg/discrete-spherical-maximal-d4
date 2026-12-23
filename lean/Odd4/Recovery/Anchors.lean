module

public import Odd4.Recovery.IntegerGraph
public import Mathlib.Tactic.LinearCombination

/-!
# A quadratic from three fixed right neighbors

Use the translated coordinate `s` equal to the first right abscissa
minus the left abscissa. The other two gaps are `s+u` and `s+v`.
Their prescribed ordinates are `a,b,c`. The three congruences produce
an integer `K s`. We verify the exact identities and bounds needed by
`IntegerGraph.many_zeros`, including when the offsets have either sign.
-/

@[expose] public section

namespace Odd4.Recovery

open Finset

/-- A single quadratic with rational coefficients on a finite set of integers.
The integer `d` clears the common denominator. -/
def QuadraticOn (S : Finset ℤ) (f : ℤ → ℤ) : Prop :=
  ∃ d a b c : ℤ, d ≠ 0 ∧ ∀ x ∈ S, d * f x = a * x^2 + b * x + c

/-- Data after translating the first right abscissa to zero.
The left abscissas are now `-s` for `s ∈ S`. -/
structure Anchors (B R : ℕ) (S : Finset ℤ) (m : ℤ → ℤ)
    (u v a b c : ℤ) : Prop where
  base : 8 ≤ B
  scale : B^3200 ≤ R
  dense : R ≤ B^15 * S.card
  distinct : u ≠ 0 ∧ v ≠ 0 ∧ v-u ≠ 0
  small : Size B R 4 0 u ∧ Size B R 4 0 v
  anchors : Size B R 1 2 a ∧ Size B R 1 2 b ∧ Size B R 1 2 c
  values : ∀ s ∈ S, Size B R 1 2 (m s)
  pos : ∀ s ∈ S, 0 < s
  upper : ∀ s ∈ S, Size B R 2 1 s ∧ Size B R 2 1 (s+u) ∧ Size B R 2 1 (s+v)
  lower : ∀ s ∈ S, Gap B R 1 s ∧ Gap B R 1 (s+u) ∧ Gap B R 1 (s+v)
  congr : ∀ s ∈ S, s ∣ a - m s ∧ s+u ∣ b - m s ∧ s+v ∣ c - m s

namespace Anchors

/-- The combination with coefficients `v-u,-v,u` cancels the two largest
powers of the varying abscissa in the coefficient of the left ordinate. -/
def K (m : ℤ → ℤ) (u v a b c s : ℤ) : ℤ :=
  (v-u) * ((a - m s) / s) - v * ((b - m s) / (s+u)) + u * ((c - m s) / (s+v))

variable {B R : ℕ} {S : Finset ℤ} {m : ℤ → ℤ} {u v a b c : ℤ}
variable (h : Anchors B R S m u v a b c)

include h

theorem identity {s : ℤ} (hs : s ∈ S) :
    K m u v a b c s * s * (s+u) * (s+v) =
      (v-u)*a*(s+u)*(s+v) + (-v)*b*s*(s+v) + u*c*s*(s+u) - u*v*(v-u)*m s := by
  obtain ⟨ha,hb,hc⟩ := h.congr s hs
  unfold K
  linear_combination (v-u)*(s+u)*(s+v) * Int.mul_ediv_cancel' ha -
    v*s*(s+v) * Int.mul_ediv_cancel' hb + u*s*(s+u) * Int.mul_ediv_cancel' hc

private theorem error_identity {s : ℤ} (hs : s ∈ S) :
    (K m u v a b c s * s^2 - ((v-u)*a + (-v)*b + u*c) * s -
      (-(u*((-v)*b)) - v*(u*c))) * (s+u) * (s+v) =
      u^2*((-v)*b)*(s+v) + v^2*(u*c)*(s+u) - u*v*(v-u)*m s*s := by
  linear_combination s * h.identity hs

theorem graph : IntegerGraph (B^20) R S (K m u v a b c)
    ((v-u)*a + (-v)*b + u*c) (-(u*((-v)*b)) - v*(u*c)) := by
  have hB : 2 ≤ B := le_trans (by decide) h.base
  have hB₁ : 1 ≤ B := by omega
  have hR : 0 < R := lt_of_lt_of_le (show 0 < B^3200 by positivity) h.scale
  obtain ⟨hu,hv⟩ := h.small
  obtain ⟨ha,hb,hc⟩ := h.anchors
  have huv := hv.sub hu hB
  have h₁ : Size B R 5 2 ((-v)*b) := hv.neg.mul hb
  have h₂ : Size B R 5 2 (u*c) := hu.mul hc
  refine ⟨base_pow h.base (by decide), ?_, ?_, h.pos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← pow_mul, show 20 * 160 = 3200 by decide]
    exact h.scale
  · exact h.dense.trans (Nat.mul_le_mul_right _ (pow_le_loss hB₁ (by decide)))
  · intro s hs
    exact ((h.upper s hs).1.enlarge hB₁ (by decide : 2 ≤ 20*1)).rescale
  · intro s hs
    exact ((h.lower s hs).1.enlarge hB₁ (by decide : 1 ≤ 20*1)).rescale
  · have hA : Size B R 8 2 ((v-u)*a + (-v)*b + u*c) :=
      (((huv.mul ha).add h₁ hB).add h₂ hB)
    exact (hA.enlarge hB₁ (by decide : 8 ≤ 20*1)).rescale
  · have hC : Size B R 10 2 (-(u*((-v)*b)) - v*(u*c)) :=
      (hu.mul h₁).neg.sub (hv.mul h₂) hB
    exact (hC.enlarge hB₁ (by decide : 10 ≤ 20*1)).rescale
  · intro s hs
    obtain ⟨hs₀, hsu, hsv⟩ := h.upper s hs
    obtain ⟨_,hgu,hgv⟩ := h.lower s hs
    have he : Size B R 17 3 (u^2*((-v)*b)*(s+v) + v^2*(u*c)*(s+u) - u*v*(v-u)*m s*s) :=
      (((hu.sq.mul h₁).mul hsv).add ((hv.sq.mul h₂).mul hsu) hB).sub
        ((((hu.mul hv).mul huv).mul (h.values s hs)).mul hs₀) hB
    rw [← h.error_identity hs] at he
    have herr := hgu.cancel (n := 1) hR (hgv.cancel (n := 2) hR he)
    exact (herr.enlarge hB₁ (by decide : 1+(1+17) ≤ 20*1)).rescale

theorem quadratic :
    ∃ T : Finset ℤ, T ⊆ S ∧ S.card ≤ B^320 * T.card ∧ QuadraticOn T m := by
  obtain ⟨T,hsub,hcard,hzero⟩ := h.graph.many_zeros
  rw [← pow_mul, show 20 * 16 = 320 by decide] at hcard
  refine ⟨T,hsub,hcard,u*v*(v-u),(v-u)*a + (-v)*b + u*c,
    (v-u)*a*(u+v) + (-v)*b*v + u*c*u, (v-u)*a*u*v, ?_, ?_⟩
  · obtain ⟨hu,hv,huv⟩ := h.distinct
    exact mul_ne_zero (mul_ne_zero hu hv) huv
  · intro s hs
    have he := h.identity (hsub hs)
    rw [hzero s hs] at he
    linear_combination he

end Anchors
end Odd4.Recovery
