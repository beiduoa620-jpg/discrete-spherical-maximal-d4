module

public import Odd4.Recovery.Nodes
public import Mathlib.Data.Nat.Sqrt

/-!
# Fourth-root scale for the one-dimensional covering argument

Choose an integer `L` with `R ≤ L⁴ ≤ 16R`. Constant values of the
integer function coming from the three anchors are controlled by a
three-point determinant. Points where the integer values are all
distinct will be counted by differences at distance at most `L`.
-/

@[expose] public section

namespace Odd4.Cover

open Finset Odd4.Recovery

variable {L B m n R : ℕ} {x y : ℤ}

theorem fourth_scale (hR : 0 < R) : ∃ L : ℕ, 0 < L ∧ R ≤ L^4 ∧ L^4 ≤ 16*R := by
  let t := R.sqrt.sqrt
  have h₁ : 1 ≤ R.sqrt := Nat.le_sqrt'.mpr (by simpa using! hR)
  have ht : 1 ≤ t := Nat.le_sqrt'.mpr (by simpa using h₁)
  have hu : t^4 ≤ R := by
    rw [show 4 = 2*2 by decide,pow_mul]
    exact (Nat.pow_le_pow_left (Nat.sqrt_le' _) _).trans (Nat.sqrt_le' _)
  have h₂ : R.sqrt < (t+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have h₃ : R < (R.sqrt+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  refine ⟨t+1,Nat.succ_pos _,?_,?_⟩
  · rw [show 4 = 2*2 by decide,pow_mul]
    exact h₃.le.trans (Nat.pow_le_pow_left h₂ 2)
  · calc
      _ ≤ (2*t)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 16*t^4 := by rw [mul_pow]; norm_num
      _ ≤ 16*R := Nat.mul_le_mul_left _ hu

/-- A lower bound of fourth-root scale to the fourth power, with a
single loss factor `B`. -/
def Wide (B L : ℕ) (x : ℤ) : Prop := (L : ℤ)^4 ≤ (B : ℤ) * |x|

lemma Wide.cancel (h : Wide B L y) (hL : 0 < L)
    (g : Size B L m (n+4) (x*y)) : Size B L (m+1) n x := by
  have hL' : 0 < (L : ℤ)^4 := by positivity
  unfold Size at g ⊢
  rw [abs_mul] at g
  apply le_of_mul_le_mul_right _ hL'
  calc
    |x| * (L : ℤ)^4 ≤ |x| * ((B : ℤ) * |y|) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (B : ℤ) * (|x| * |y|) := by ring
    _ ≤ (B : ℤ) * ((B : ℤ)^m * (L : ℤ)^(n+4)) :=
      mul_le_mul_of_nonneg_left g (by positivity)
    _ = _ := by ring

lemma Wide.add_pos (h : Wide B L x) (hx : 0 < x) (hy : 0 < y) : Wide B L (x+y) := by
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [abs_of_pos hx,abs_of_pos (_root_.add_pos hx hy)]
  exact le_add_of_nonneg_right hy.le

lemma size_four_of_le {k : ℕ} (h : Size B R m k x) (hr : R ≤ L^4) :
    Size B L m (4*k) x := by
  unfold Size at *
  rw [pow_mul]
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) _) (by positivity))

lemma window_size (hB : 3 ≤ B) (hL : 0 < L) (m n : ℕ) :
    (window (B^m * L^n)).card ≤ B^(m+1) * L^n := by
  have h₁ : 1 ≤ B^m * L^n := by exact Nat.mul_pos (by positivity) (by positivity)
  rw [card_window,pow_succ',mul_assoc]
  exact le_trans (show 2*(B^m * L^n)+1 ≤ 3*(B^m*L^n) by omega)
    (Nat.mul_le_mul_right _ hB)

lemma card_of_diameter {S : Finset ℤ} {M : ℕ}
    (h : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ (M : ℤ)) :
    S.card ≤ (window M).card := by
  by_cases hn : S.Nonempty
  · obtain ⟨y,hy⟩ := hn
    apply card_le_card_of_injOn (fun x : ℤ => x-y)
    · exact fun x hx => mem_window.mpr (h x hx _ hy)
    · exact fun _ _ _ _ he => sub_left_inj.mp he
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- If the product of the three pairwise distances is bounded by `M³`,
the set lies in two intervals of radius `M`. -/
lemma card_of_three_distances {S : Finset ℤ} {M : ℕ}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, |(x-y)*(x-z)*(y-z)| ≤ (M : ℤ)^3) :
    S.card ≤ 2 * (window M).card := by
  by_cases hnear : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ (M : ℤ)
  · exact (card_of_diameter hnear).trans (Nat.le_mul_of_pos_left _ (by decide))
  push Not at hnear
  obtain ⟨x,hx,y,hy,hxy⟩ := hnear
  let ball (a : ℤ) := (window M).image (fun t => a-t)
  have hin (a z : ℤ) (haz : |a-z| ≤ (M : ℤ)) : z ∈ ball a :=
    mem_image.mpr ⟨a-z,mem_window.mpr haz,sub_sub_cancel _ _⟩
  have hs : S ⊆ ball x ∪ ball y := by
    intro z hz
    rcases le_or_gt |x-z| (M : ℤ) with h₁ | h₁
    · exact mem_union.mpr (Or.inl (hin _ _ h₁))
    rcases le_or_gt |y-z| (M : ℤ) with h₂ | h₂
    · exact mem_union.mpr (Or.inr (hin _ _ h₂))
    have he := h x hx y hy z hz
    rw [abs_mul,abs_mul,pow_succ,pow_two] at he
    have h' : (M : ℤ)*M*M < |x-y| * |x-z| * |y-z| := by gcongr
    exact (h'.not_ge he).elim
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

end Odd4.Cover
