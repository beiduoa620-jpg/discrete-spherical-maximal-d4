module

public import Odd4.Geometry.Binary
public import Odd4.Recovery.Bounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A quadratic coordinate and a nonzero linear coordinate

For solutions `(z,t)` of `z² = a*t + c`, count pairs by the difference
`h = t-t'`. At nonzero difference the product `(z-z')*(z+z') = a*h`
is nonzero, so each choice of a signed divisor determines at most one
ordered pair. The equal-coordinate pairs contribute at most twice the
number of solutions.
-/

@[expose] public section

namespace Odd4.Geometry

open Finset Odd4.Recovery

/-- There are at most two signed divisors above each positive divisor. -/
lemma signed_divisor_count {m : ℤ} (hm : m ≠ 0) {S : Finset ℤ} (h : ∀ x ∈ S, x ∣ m) :
    S.card ≤ 2 * m.natAbs.divisors.card := by
  have him (x : ℤ) (hx : x ∈ S) : x.natAbs ∈ m.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (h x hx),Int.natAbs_ne_zero.mpr hm⟩
  apply card_le_mul_card_image_of_maps_to him
  intro d _
  have hsub : (S.filter fun x => x.natAbs = d) ⊆ {(d : ℤ), -(d : ℤ)} := by
    intro x hx
    have hx' := (mem_filter.mp hx).2
    simp only [mem_insert,mem_singleton]
    omega
  exact (card_le_card hsub).trans (card_le_two)

namespace Binary

variable {S : Finset Pair} {a c : ℤ}

/-- For a nonzero difference in the second coordinate, the difference
in the first coordinate is a nonzero signed divisor of a fixed integer. -/
private theorem nonzero_pairs (ha : a ≠ 0)
    (hs : ∀ x ∈ S, x.1^2 = a*x.2 + c) {h : ℤ} (hh : h ≠ 0)
    {T : Finset (Pair × Pair)} (ht : T ⊆ S ×ˢ S)
    (hd : ∀ z ∈ T, z.1.2 - z.2.2 = h) :
    T.card ≤ 2 * (a*h).natAbs.divisors.card := by
  let f (z : Pair × Pair) := z.1.1 - z.2.1
  have hmul (z : Pair × Pair) (hz : z ∈ T) : f z * (z.1.1 + z.2.1) = a*h := by
    obtain ⟨hx,hy⟩ := mem_product.mp (ht hz)
    unfold f
    rw [← hd z hz]
    linear_combination hs _ hx - hs _ hy
  have hinj : Set.InjOn f (↑T : Set (Pair × Pair)) := by
    intro z hz w hw he
    have hn : f w ≠ 0 := left_ne_zero_of_mul ((hmul w hw).trans_ne (mul_ne_zero ha hh))
    have hzw := hmul z hz
    rw [he] at hzw
    have he' := mul_left_cancel₀ hn (hzw.trans (hmul w hw).symm)
    unfold f at he
    have hx : z.1.1 = w.1.1 := by omega
    have hy : z.2.1 = w.2.1 := by omega
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp (ht hz)
    obtain ⟨hw₁,hw₂⟩ := mem_product.mp (ht hw)
    refine Prod.ext (Prod.ext hx ?_) (Prod.ext hy ?_)
    · apply mul_left_cancel₀ ha
      apply add_right_cancel (b := c)
      rw [← hs _ hz₁, ← hs _ hw₁,hx]
    · apply mul_left_cancel₀ ha
      apply add_right_cancel (b := c)
      rw [← hs _ hz₂, ← hs _ hw₂,hy]
  rw [← card_image_of_injOn hinj]
  apply signed_divisor_count (mul_ne_zero ha hh)
  intro u hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  exact ⟨_,(hmul z hz).symm⟩

private theorem zero_pairs (hs : ∀ x ∈ S, x.1^2 = a*x.2 + c) :
    ((S ×ˢ S).filter fun z => z.1.2 = z.2.2).card ≤ 2 * S.card := by
  apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun z hz =>
    (mem_product.mp (mem_filter.mp hz).1).1)
  intro x hx
  let y : Pair := (-x.1,x.2)
  have hsub :
      (((S ×ˢ S).filter fun z => z.1.2 = z.2.2).filter fun z => z.1 = x) ⊆
        {(x,x),(x,y)} := by
    rintro ⟨u,v⟩ hv
    obtain ⟨hv', he⟩ := mem_filter.mp hv
    change u = x at he
    subst u
    obtain ⟨hmem,he'⟩ := mem_filter.mp hv'
    have hvx : v.2 = x.2 := he'.symm
    have hsq : v.1 ^ 2 = x.1 ^ 2 := by rw [hs _ (mem_product.mp hmem).2, hvx, hs x hx]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact mem_insert.mpr (Or.inl (Prod.ext rfl (Prod.ext h hvx)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext rfl (Prod.ext h hvx))))
  exact (card_le_card hsub).trans card_le_two

theorem mixed_count {M P : ℕ} (ha : a ≠ 0)
    (hs : ∀ x ∈ S, x.1^2 = a*x.2 + c) (hb : ∀ x ∈ S, |x.2| ≤ (M : ℤ))
    (htau : ∀ h ∈ window (2*M), (a*h).natAbs.divisors.card ≤ P) :
    S.card ^ 2 ≤ 2 * S.card + 2 * P * (window (2*M)).card := by
  let T := (S ×ˢ S).filter (fun z => ¬ z.1.2 = z.2.2)
  let f (z : Pair × Pair) := z.1.2 - z.2.2
  have hmap (z : Pair × Pair) (hz : z ∈ T) : f z ∈ window (2*M) := by
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hz).1
    have hx' := abs_le.mp (hb _ hx)
    have hy' := abs_le.mp (hb _ hy)
    rw [mem_window,abs_le]
    unfold f
    omega
  have hT : T.card ≤ 2 * P * (window (2*M)).card := by
    apply card_le_mul_card_image_of_maps_to hmap
    intro h hh
    by_cases h₀ : h = 0
    · have hempty : (T.filter (fun z => f z = h)) = ∅ := by
        rw [filter_eq_empty_iff]
        exact fun z hz h' => (mem_filter.mp hz).2 (sub_eq_zero.mp (h'.trans h₀))
      simp [hempty]
    · exact (nonzero_pairs ha hs h₀ (fun z hz => (mem_filter.mp (mem_filter.mp hz).1).1)
        (fun z hz => (mem_filter.mp hz).2)).trans (Nat.mul_le_mul_left _ (htau _ hh))
  rw [pow_two,← card_product,← card_filter_add_card_filter_not (fun z : Pair × Pair =>
    z.1.2 = z.2.2)]
  exact Nat.add_le_add (zero_pairs hs) hT

end Binary
end Odd4.Geometry
