module

public import Odd4.Geometry.BinaryPrimitive

/-!
# Counting representations by positive binary forms

Group the solutions according to their positive common divisor. Dividing
by it gives primitive solutions of a positive divisor of the original
integer. Both the number of groups and the divisor count of each new
integer are bounded by the original divisor count.
-/

@[expose] public section

namespace Odd4.Geometry.Binary

open Finset

variable {D N : ℤ} {S : Finset Pair} {d : ℕ}

private def common (x : Pair) : ℕ := Int.gcd x.1 x.2

private def primitive (x : Pair) : Pair := (x.1 / (common x : ℤ),x.2 / (common x : ℤ))

private theorem common_pos {x : Pair} (hn : 0 < N) (hx : form D x = N) :
    0 < common x := by
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨ha,hb⟩ := Int.gcd_eq_zero_iff.mp h
  exact hn.ne (by simpa only [form,ha,hb,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using hx)

private lemma restore (x : Pair) :
    (common x : ℤ) * (primitive x).1 = x.1 ∧
    (common x : ℤ) * (primitive x).2 = x.2 :=
  ⟨Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _),Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)⟩

private lemma scale_form (D : ℤ) (x : Pair) :
    (common x : ℤ)^2 * form D (primitive x) = form D x := by
  unfold form
  rw [mul_add,← mul_pow,mul_left_comm _ D,← mul_pow,(restore x).1,(restore x).2]

private theorem count_common (hD : 0 < D) (hN : 0 < N)
    (hsol : ∀ x ∈ S, form D x = N) (he : ∀ x ∈ S, common x = d) :
    S.card ≤ 10 * N.natAbs.divisors.card := by
  by_cases hs : S.Nonempty
  · obtain ⟨r,hr⟩ := hs
    have hd : 0 < d := (he r hr) ▸ common_pos hN (hsol _ hr)
    let M := form D (primitive r)
    have hM : (d : ℤ)^2 * M = N := by
      rw [← he _ hr]
      exact (scale_form D r).trans (hsol _ hr)
    have hM₀ : 0 < M := pos_of_mul_pos_right (hM ▸ hN) (by positivity)
    have hdiv : M.natAbs ∣ N.natAbs :=
      Int.natAbs_dvd_natAbs.mpr ⟨(d : ℤ)^2,by rw [mul_comm]; exact hM.symm⟩
    have him (x : Pair) (hx : x ∈ S.image primitive) : form D x = M := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      apply mul_left_cancel₀ (show (d : ℤ)^2 ≠ 0 by positivity)
      rw [hM,← he _ hy,scale_form,hsol _ hy]
    have hprim (x : Pair) (hx : x ∈ S.image primitive) : IsCoprime x.1 x.2 := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact Int.isCoprime_iff_gcd_eq_one.mpr
        (Int.gcd_div_gcd_div_gcd (common_pos hN (hsol _ hy)))
    have hinj : Set.InjOn primitive (↑S : Set Pair) := by
      intro x hx y hy hxy
      have h := (he _ hx).trans (he _ hy).symm
      have hr := restore x
      rw [h,hxy,(restore y).1,(restore y).2] at hr
      exact Prod.ext hr.1.symm hr.2.symm
    rw [← card_image_of_injOn hinj]
    exact (primitive_count hD hM₀ him hprim).trans
      (Nat.mul_le_mul_left _ (card_le_card
        (Nat.divisors_subset_of_dvd (Int.natAbs_ne_zero.mpr hN.ne') hdiv)))
  · simp [not_nonempty_iff_eq_empty.mp hs]

/-- A uniform divisor bound for positive binary equations. -/
theorem count_pos (hD : 0 < D) (hN : 0 < N) (hsol : ∀ x ∈ S, form D x = N) :
    S.card ≤ 10 * N.natAbs.divisors.card ^ 2 := by
  have hmap (x : Pair) (hx : x ∈ S) : common x ∈ N.natAbs.divisors := by
    rw [Nat.mem_divisors, ← Int.natCast_dvd]
    refine ⟨?_,Int.natAbs_ne_zero.mpr hN.ne'⟩
    rw [← hsol _ hx,← scale_form D x,pow_two,mul_assoc]
    exact dvd_mul_right _ _
  rw [pow_two,← mul_assoc]
  apply card_le_mul_card_image_of_maps_to hmap
  intro d _
  exact count_common hD hN (fun x hx => hsol _ (mem_filter.mp hx).1)
    (fun x hx => (mem_filter.mp hx).2)

/-- For a nonpositive right side the only possible point is the origin. -/
theorem count (hD : 0 < D) (hsol : ∀ x ∈ S, form D x = N) :
    S.card ≤ 1 + 10 * N.natAbs.divisors.card ^ 2 := by
  rcases lt_or_ge 0 N with hN | hN
  · exact le_trans (count_pos hD hN hsol) (Nat.le_add_left _ _)
  · have hsub : S ⊆ {(0,0)} := by
      intro x hx
      have he := (hsol _ hx).le.trans hN
      unfold form at he
      have hx₀ : x.1 = 0 := by
        nlinarith [mul_nonneg hD.le (sq_nonneg x.2)]
      have hx₁ : x.2 = 0 := by
        by_contra hne
        exact (not_lt_of_ge he) (add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos hD (sq_pos_of_ne_zero hne)))
      exact mem_singleton.mpr (Prod.ext hx₀ hx₁)
    exact (card_le_card hsub).trans (by simp)

end Odd4.Geometry.Binary
