module

public import Odd4.Cover.Scale

/-!
# Repeated values and integer differences

For the integer function `K` of the three-anchor construction we have
`K(s)s² = A s + C + E(s)`, with `E(s)` of order at most `B L⁴`.
The first comparison below shows that every repeated integer value
is bounded by a power of `B`. A three-point comparison then controls
each nonzero level. The last estimates treat nearby pairs of inputs
and will be used for the nonrepeated values.
-/

@[expose] public section

namespace Odd4.Cover

open Finset Odd4.Recovery

/-- Pointwise bounds for the integer graph on an arbitrary set of gaps.
The set can be much smaller than the scale of the gaps. -/
structure Graph (B L : ℕ) (S : Finset ℤ) (K : ℤ → ℤ) (A C : ℤ) : Prop where
  base : 8 ≤ B
  scale : 0 < L
  pos : ∀ s ∈ S, 0 < s
  upper : ∀ s ∈ S, Size B L 1 4 s
  lower : ∀ s ∈ S, Wide B L s
  boundA : Size B L 1 8 A
  boundC : Size B L 1 8 C
  error : ∀ s ∈ S, Size B L 1 4 (K s * s^2 - A*s - C)

namespace Graph

variable {B L : ℕ} {S : Finset ℤ} {K : ℤ → ℤ} {A C s t : ℤ}
variable (h : Graph B L S K A C)

include h

lemma two : 2 ≤ B := le_trans (by decide) h.base
lemma three : 3 ≤ B := le_trans (by decide) h.base
lemma one : 1 ≤ B := le_trans (by decide) h.base

/-- If the value at `s` is attained again at `t`, multiply the two error
identities by `t` and `s` to eliminate the potentially large slope `A`. -/
theorem repeated (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) (he : K s = K t) :
    Size B L 6 0 (K s) := by
  have h₁ : Size B L 3 8 ((K s * s * t + C) * (t-s)) := by
    rw [show (K s * s * t + C) * (t-s) =
        s * (K t * t^2 - A*t - C) - t * (K s * s^2 - A*s - C) by rw [← he]; ring]
    exact ((h.upper _ hs).mul (h.error _ ht)).sub ((h.upper _ ht).mul (h.error _ hs)) h.two
  have h₂ : Size B L 4 8 (K s * s * t) := by
    have hx := h₁.of_mul (sub_ne_zero.mpr hst.symm)
    simpa only [add_sub_cancel_right] using! hx.sub h.boundC h.two
  exact (h.lower _ hs).cancel h.scale (n := 0)
    ((h.lower _ ht).cancel h.scale (n := 4) h₂)

/-- The determinant formed from three inputs at a constant nonzero
level has size at most `B⁵ L⁸`. -/
private lemma three_distances {x y z k : ℤ} (hk : k ≠ 0)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hkx : K x = k) (hky : K y = k) (hkz : K z = k) :
    |(x-y)*(x-z)*(y-z)| ≤ (↑(B^2 * L^3 : ℕ) : ℤ)^3 := by
  have ha := h.upper x hx
  have hb := h.upper y hy
  have hc := h.upper z hz
  have he : Size B L 5 8 ((x-y)*(x-z)*(y-z)*k) := by
    rw [show (x-y)*(x-z)*(y-z)*k =
        (K x*x^2-A*x-C)*(y-z) + (K y*y^2-A*y-C)*(z-x) +
        (K z*z^2-A*z-C)*(x-y) by rw [hkx,hky,hkz]; ring]
    exact (((h.error x hx).mul (hb.sub hc h.two)).add
      ((h.error y hy).mul (hc.sub ha h.two)) h.two).add
        ((h.error z hz).mul (ha.sub hb h.two)) h.two
  have h₀ := ((he.of_mul hk).enlarge h.one (by decide : 5 ≤ 2*3)).raise h.scale
    (by decide : 8 ≤ 3*3)
  simpa only [Size, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul] using h₀

theorem level_card {T : Finset ℤ} (ht : T ⊆ S) {k : ℤ} (hk : k ≠ 0)
    (hkt : ∀ x ∈ T, K x = k) : T.card ≤ B^4 * L^3 := by
  have hcard : T.card ≤ 2 * (window (B^2 * L^3)).card :=
    card_of_three_distances (fun x hx y hy z hz =>
      h.three_distances hk (ht hx) (ht hy) (ht hz) (hkt x hx) (hkt y hy) (hkt z hz))
  exact hcard.trans ((Nat.mul_le_mul h.two (window_size h.three h.scale 2 3)).trans
    (by rw [← mul_assoc,← pow_succ']))

/-- At distance at most `L`, the signed difference of two values almost
determines the product of the two input coordinates. -/
lemma pair_error (hs : s ∈ S) (ht : t ∈ S)
    (hd : Size B L 0 1 (t-s)) :
    Size B L 7 5 ((K s - K t) * s * t - (t-s)*A) := by
  have he : Size B L 5 13 (((K s - K t) * s * t - (t-s)*A) * s * t) := by
    rw [show ((K s - K t) * s * t - (t-s)*A) * s * t =
        (K s * s^2 - A*s - C) * t^2 - (K t * t^2 - A*t - C) * s^2 +
          C * (t-s) * (t+s) by ring]
    have h₁ : Size B L 4 12
        ((K s * s^2 - A*s - C) * t^2 - (K t * t^2 - A*t - C) * s^2) :=
      ((h.error s hs).mul (h.upper t ht).sq).sub
        ((h.error t ht).mul (h.upper s hs).sq) h.two
    exact (h₁.raise h.scale (by decide : 12 ≤ 13)).add
       ((h.boundC.mul hd).mul ((h.upper t ht).add (h.upper s hs) h.two)) h.two
  exact (h.lower _ hs).cancel h.scale (n := 5)
    ((h.lower _ ht).cancel h.scale (n := 9) he)

lemma pair_diff (hs : s ∈ S) (ht : t ∈ S) (hd : Size B L 0 1 (t-s)) :
    Size B L 10 1 (K s - K t) := by
  have he : Size B L 8 9 ((K s - K t) * s * t) := by
    have h₁ := (h.pair_error hs ht hd).raise h.scale (by decide : 5 ≤ 9)
    simpa only [sub_add_cancel] using! h₁.add (hd.mul h.boundA) h.two
  exact (h.lower _ hs).cancel h.scale (n := 1)
    ((h.lower _ ht).cancel h.scale (n := 5) he)

/-- For fixed gap `d` and fixed nonzero difference `k` all starting
points lie in an interval of radius at most `B⁹ L`. -/
theorem diameter {d k : ℤ} (hd : Size B L 0 1 d) (hk : k ≠ 0)
    (hs : s ∈ S) (hs' : s+d ∈ S) (ht : t ∈ S) (ht' : t+d ∈ S)
    (hks : K s - K (s+d) = k) (hkt : K t - K (t+d) = k) :
    Size B L 9 1 (s-t) := by
  have h₁ := h.pair_error hs hs' (by simpa using hd)
  have h₂ := h.pair_error ht ht' (by simpa using hd)
  rw [hks,add_sub_cancel_left] at h₁
  rw [hkt,add_sub_cancel_left] at h₂
  have he : Size B L 8 5 ((s-t)*k*(s+d+t)) := by
    rw [show (s-t)*k*(s+d+t) = (k*s*(s+d)-d*A) - (k*t*(t+d)-d*A) by ring]
    exact h₁.sub h₂ h.two
  have hw := (h.lower _ hs').add_pos (h.pos _ hs') (h.pos _ ht)
  exact (hw.cancel (n := 1) h.scale he).of_mul hk

end Graph
end Odd4.Cover
