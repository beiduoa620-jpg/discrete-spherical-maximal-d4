module

public import Odd4.Cover.Sparse
public import Odd4.Recovery.Line

/-!
# The three-anchor identities on a sparse set of gaps

The right ordinates at offsets `0,u,v` are `a,b,c`, respectively.
Write `s` for the distance from a left point to the first right point.
Thus the three positive distances are `s,s+u,s+v`. The integer function
`Anchors.K` is the one used for the dense extraction in the recovery
proof. Here we use only its pointwise identities and obtain a bound
on the number of exceptions independent of the size of the left set.
-/

@[expose] public section

namespace Odd4.Cover

open Finset Odd4.Recovery

structure AnchorData (B R : ℕ) (S : Finset ℤ) (m : ℤ → ℤ)
    (u v a b c : ℤ) : Prop where
  base : 16 ≤ B
  positive : 0 < R
  distinct : u ≠ 0 ∧ v ≠ 0 ∧ v-u ≠ 0
  small : Size B R 4 0 u ∧ Size B R 4 0 v
  anchors : Size B R 1 2 a ∧ Size B R 1 2 b ∧ Size B R 1 2 c
  values : ∀ s ∈ S, Size B R 1 2 (m s)
  pos : ∀ s ∈ S, 0 < s
  upper : ∀ s ∈ S, Size B R 2 1 s ∧ Size B R 2 1 (s+u) ∧ Size B R 2 1 (s+v)
  lower : ∀ s ∈ S, Gap B R 1 s ∧ Gap B R 1 (s+u) ∧ Gap B R 1 (s+v)
  congr : ∀ s ∈ S, s ∣ a - m s ∧ s+u ∣ b - m s ∧ s+v ∣ c - m s

namespace AnchorData

open Odd4.Recovery.Anchors

variable {B R L : ℕ} {S : Finset ℤ} {m : ℤ → ℤ} {u v a b c : ℤ}
variable (h : AnchorData B R S m u v a b c)
include h

private lemma identity {s : ℤ} (hs : s ∈ S) :
    K m u v a b c s * s * (s+u) * (s+v) =
      (v-u)*a*(s+u)*(s+v) + (-v)*b*s*(s+v) + u*c*s*(s+u) - u*v*(v-u)*m s := by
  obtain ⟨ha,hb,hc⟩ := h.congr s hs
  unfold K
  linear_combination (v-u)*(s+u)*(s+v) * Int.mul_ediv_cancel' ha -
    v*s*(s+v) * Int.mul_ediv_cancel' hb + u*s*(s+u) * Int.mul_ediv_cancel' hc

private theorem graph (hL : 0 < L) (hr : R ≤ L^4) (hr' : L^4 ≤ 16*R) :
    Graph (B^20) L S (K m u v a b c)
      ((v-u)*a + (-v)*b + u*c) (-(u*((-v)*b)) - v*(u*c)) := by
  have hb : 2 ≤ B := le_trans (by decide) h.base
  have hb₁ : 1 ≤ B := by omega
  obtain ⟨hu,hv⟩ := h.small
  obtain ⟨ha,hb',hc⟩ := h.anchors
  have huv := hv.sub hu hb
  have h₁ : Size B R 5 2 ((-v)*b) := hv.neg.mul hb'
  have h₂ : Size B R 5 2 (u*c) := hu.mul hc
  have hA : Size B R 8 2 ((v-u)*a + (-v)*b + u*c) :=
    (((huv.mul ha).add h₁ hb).add h₂ hb)
  have hC : Size B R 10 2 (-(u*((-v)*b)) - v*(u*c)) :=
    (hu.mul h₁).neg.sub (hv.mul h₂) hb
  have hbound {x : ℤ} {k n : ℕ} (hx : Size B R k n x) (hk : k ≤ 20) :
      Size (B^20) L 1 (4*n) x :=
    ((size_four_of_le hx hr).enlarge hb₁ (by simpa using hk : k ≤ 20*1)).rescale
  refine ⟨base_pow (le_trans (by decide) h.base) (by decide),hL,h.pos,
    fun s hs => hbound (h.upper _ hs).1 (by decide),?_,
    hbound hA (by decide),hbound hC (by decide),?_⟩
  · intro s hs
    have hgap := (h.lower _ hs).1
    unfold Gap at hgap
    rw [pow_one] at hgap
    unfold Wide
    calc
      _ ≤ (B : ℤ) * R := by exact_mod_cast hr'.trans (Nat.mul_le_mul_right _ h.base)
      _ ≤ (B : ℤ) * ((B : ℤ) * |s|) := mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = (B : ℤ)^2 * |s| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast pow_le_loss hb₁ (by decide : 2 ≤ 20)) (abs_nonneg _)
  · intro s hs
    obtain ⟨hs₀,hsu,hsv⟩ := h.upper s hs
    obtain ⟨_,hgu,hgv⟩ := h.lower s hs
    have he : Size B R 17 3
        ((K m u v a b c s*s^2 - ((v-u)*a + (-v)*b + u*c)*s -
          (-(u*((-v)*b)) - v*(u*c))) * (s+u) * (s+v)) := by
      rw [show (K m u v a b c s*s^2 - ((v-u)*a + (-v)*b + u*c)*s -
          (-(u*((-v)*b)) - v*(u*c))) * (s+u) * (s+v) =
          u^2*((-v)*b)*(s+v) + v^2*(u*c)*(s+u) - u*v*(v-u)*m s*s by
            linear_combination s * h.identity hs]
      exact (((hu.sq.mul h₁).mul hsv).add ((hv.sq.mul h₂).mul hsu) hb).sub
        ((((hu.mul hv).mul huv).mul (h.values s hs)).mul hs₀) hb
    exact hbound (hgu.cancel (n := 1) h.positive (hgv.cancel (n := 2) h.positive he)) (by decide)

/-- On each common-anchor set all but at most `B^480 * L³` ordinates
agree with one quadratic. -/
theorem quadratic (hL : 0 < L) (hr : R ≤ L^4) (hr' : L^4 ≤ 16*R) :
    ∃ T : Finset ℤ, T ⊆ S ∧ S.card ≤ T.card + B^480 * L^3 ∧ QuadraticOn T m := by
  let f := K m u v a b c
  let T := S.filter fun s => f s = 0
  have hc : (S.filter fun s => ¬ f s = 0).card ≤ B^480 * L^3 := by
    have he := (h.graph hL hr hr').nonzero_card
    rw [← pow_mul,show 20*24 = 480 by decide] at he
    exact he
  have hsum : T.card + (S.filter fun s => ¬ f s = 0).card = S.card :=
    card_filter_add_card_filter_not _
  refine ⟨T,filter_subset _ _,by omega,
    u*v*(v-u),(v-u)*a + (-v)*b + u*c,(v-u)*a*(u+v) + (-v)*b*v + u*c*u,
    (v-u)*a*u*v,?_,?_⟩
  · obtain ⟨hu,hv,huv⟩ := h.distinct
    exact mul_ne_zero (mul_ne_zero hu hv) huv
  · intro s hs
    obtain ⟨hs,hzero⟩ := mem_filter.mp hs
    have he := h.identity hs
    unfold f at hzero
    rw [hzero] at he
    linear_combination he

end AnchorData
end Odd4.Cover
