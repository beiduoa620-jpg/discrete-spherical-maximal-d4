module

public import Odd4.Weighted.Statement
public import Odd4.Jacobi

/-!
# Point masses and finite indicator tests

The untrimmed average of a point mass is the reciprocal sphere size
on the sphere about the origin. Removing one largest value makes it
identically zero.
-/

@[expose] public section

noncomputable section

namespace Odd4

open Finset

/-- The unit point mass at the origin of the four-dimensional lattice. -/
def delta (y : Point) : ℂ := if y = 0 then 1 else 0

@[simp] lemma delta_zero : delta 0 = 1 := by simp [delta]

@[simp] lemma delta_of_ne {y : Point} (h : y ≠ 0) : delta y = 0 := by simp [delta,h]

lemma delta_summable {p : ℝ} (hp : 0 < p) :
    Summable (fun y => ‖delta y‖ ^ p) := by
  apply summable_of_ne_finset_zero (s := {0})
  intro y hy
  have hy' : y ≠ 0 := by simpa using hy
  simp [hy',Real.zero_rpow hp.ne']

lemma delta_tsum {p : ℝ} (hp : 0 < p) : (∑' y, ‖delta y‖ ^ p) = 1 := by
  rw [tsum_eq_single (0 : Point)]
  · simp
  · intro y hy
    simp [hy,Real.zero_rpow hp.ne']

lemma delta_summable_sq : Summable (fun y => ‖delta y‖ ^ 2) := by
  simpa using delta_summable (by norm_num : (0 : ℝ) < 2)

lemma norm_avg_delta {n : ℕ} {x : Point} (hx : x ∈ sphere n) :
    ‖avg n delta x‖ = 1 / ((sphere n).card : ℝ) := by
  rw [avg,norm_div,Complex.norm_natCast]
  simp [delta,sub_eq_zero,hx]

lemma trim_delta (n : ℕ) (x : Point) : trim n (fun y => ‖delta y‖) x = 0 := by
  let F (y : Point) := ‖delta y‖
  have hF (v : Point) : F (x-v) = if x = v then 1 else 0 := by
    by_cases h : x = v <;> simp [F,delta,sub_eq_zero,h]
  have hsum : (∑ v ∈ sphere n, F (x-v)) = if x ∈ sphere n then 1 else 0 := by
    simp [hF]
  have hmax : largest n F x = if x ∈ sphere n then 1 else 0 := by
    obtain ⟨v,hv,he⟩ := largest_attained n F x
    by_cases hx : x ∈ sphere n
    · have h := le_largest n F x x hx
      rw [hF,ite_eq_left rfl] at h
      rw [ite_eq_left hx]
      refine le_antisymm ?_ h
      rw [he,hF]
      split <;> norm_num
    · have hne : x ≠ v := fun he => hx (he.symm ▸ hv)
      rw [he,hF,ite_eq_right hne,ite_eq_right hx]
  change trim n F x = 0
  rw [trim,hsum,hmax,sub_self,zero_div]

namespace Weighted.Below

lemma sphere_card_pow_le (j : ℕ) : (sphere (2^j)).card ≤ 24 := by
  cases j with
  | zero => simp [sphere_card_one]
  | succ j => exact (sphere_card_two_pow_succ j).le

lemma norm_avg_delta_pow {j : ℕ} {x : Point} (hx : x ∈ sphere (2^j)) :
    (1 : ℝ)/24 ≤ ‖avg (2^j) delta x‖ := by
  rw [norm_avg_delta hx]
  exact one_div_le_one_div_of_le (card_sphere_pos _) (by exact_mod_cast sphere_card_pow_le j)

/-- Turn a finite collection of witnesses into the two total indexing
functions required by the weak operator bound. -/
lemma weak_delta_test {p C t : ℝ} {w : ℕ → ℝ} {E : Finset Point}
    (hp : 0 < p) (h : WeakBound w p C) (ht : 0 < t)
    (he : ∀ x ∈ E, ∃ j a : ℕ, Odd a ∧ t < w j * ‖avg (2^j*a) delta x‖) :
    t^p * E.card ≤ C := by
  choose! j a ha hval using he
  have hb := h delta (delta_summable hp) t ht E j a ha hval
  rwa [delta_tsum hp,mul_one] at hb

end Weighted.Below
end Odd4
