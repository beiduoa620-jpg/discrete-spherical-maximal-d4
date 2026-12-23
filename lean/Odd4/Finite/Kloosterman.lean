module

public import Odd4.Finite.Fibres

/-!
# Fourth moment of Kloosterman sums

The Fourier transform of the ordered pair counts on the inverse graph
is the square of the Kloosterman sum.  Off the zero-sum fibre, the sum
and the sum of reciprocals determine the product, giving at most two
ordered pairs.  The zero-sum fibre is counted separately.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset ZMod
open scoped ComplexConjugate

section Collisions

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq Y]

/-- Plancherel for the multiplicity function of a map g. -/
theorem collision_identity (K : X → Y → ℂ) (C : ℝ)
    (h : ∀ i j, (∑ x, K x i * conj (K x j)) = if i = j then (C : ℂ) else 0)
    (g : I → Y) :
    (∑ x, ‖∑ i, K x (g i)‖ ^ 2) =
      C * ∑ i, ((univ.filter fun j ↦ g j = g i).card : ℝ) := by
  let count (y : Y) := (univ.filter fun i ↦ g i = y).card
  have he (x : X) : (∑ i, K x (g i)) = ∑ y, K x y * (count y : ℂ) := by
    simpa only [mul_one, sum_const, nsmul_eq_mul, count] using
      sum_fibre univ g (fun _ ↦ (1 : ℂ)) (K x)
  simp only [he]
  rw [sum_energy_eq K C h]
  refine congrArg (C * ·) ?_
  rw [← sum_fiberwise univ g (fun i ↦ (count (g i) : ℝ))]
  refine Fintype.sum_congr _ _ fun y ↦ ?_
  have hc : (∑ i with g i = y, (count (g i) : ℝ)) =
      ∑ _i with g _i = y, (count y : ℝ) :=
    sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
  rw [hc, sum_const, nsmul_eq_mul, Complex.norm_natCast, sq]

end Collisions

variable {p : ℕ} [Fact p.Prime]

/-- The inverse graph convolved with itself is indexed by ordered pairs. -/
def pairSums (z : (ZMod p)ˣ × (ZMod p)ˣ) : ZMod p × ZMod p :=
  ((z.1 : ZMod p) + z.2, (z.1 : ZMod p)⁻¹ + (z.2 : ZMod p)⁻¹)

theorem pairSums_mul (a b : (ZMod p)ˣ) :
    (pairSums (a,b)).2 * ((a : ZMod p) * b) = (pairSums (a,b)).1 := by
  simp only [pairSums]
  field_simp
  exact add_comm _ _

theorem pairSums_eq {a b c d : (ZMod p)ˣ}
    (hab : (a : ZMod p) + b ≠ 0) (he : pairSums (c,d) = pairSums (a,b)) :
    (c,d) = (a,b) ∨ (c,d) = (b,a) := by
  have hs : (c : ZMod p) + d = (a : ZMod p) + b := congrArg Prod.fst he
  have ht : (pairSums (a,b)).2 ≠ 0 := by
    intro h
    have hh := pairSums_mul a b
    rw [h, zero_mul] at hh
    exact hab hh.symm
  have hm : (c : ZMod p) * d = (a : ZMod p) * b := by
    apply mul_left_cancel₀ ht
    rw [pairSums_mul, ← he, pairSums_mul]
  have hz : ((c : ZMod p) - a) * ((c : ZMod p) - b) = 0 := by
    linear_combination (c : ZMod p) * hs - hm
  rcases mul_eq_zero.mp hz with h | h
  · have hc : c = a := Units.ext (sub_eq_zero.mp h)
    subst c
    exact Or.inl (Prod.ext rfl (Units.ext (add_left_cancel hs)))
  · have hc : c = b := Units.ext (sub_eq_zero.mp h)
    subst c
    rw [add_comm (a : ZMod p)] at hs
    exact Or.inr (Prod.ext rfl (Units.ext (add_left_cancel hs)))

theorem pairSums_count (a b : (ZMod p)ˣ) :
    ((univ.filter fun z ↦ pairSums z = pairSums (a,b)).card : ℝ) ≤
      2 + if b = -a then (Fintype.card (ZMod p)ˣ : ℝ) else 0 := by
  by_cases h : b = -a
  · rw [ite_eq_left h]
    have hsub : (univ.filter fun z ↦ pairSums z = pairSums (a,b)) ⊆
        univ.image (fun t : (ZMod p)ˣ ↦ (t,-t)) := by
      rintro ⟨c,d⟩ hz
      have hs : (c : ZMod p) + d = (a : ZMod p) + b := congrArg Prod.fst (mem_filter.mp hz).2
      rw [h, Units.val_neg, add_neg_cancel] at hs
      refine mem_image.mpr ⟨c, mem_univ _, Prod.ext rfl ?_⟩
      apply Units.ext
      exact (eq_neg_of_add_eq_zero_right hs).symm
    have hc := (card_le_card hsub).trans card_image_le
    rw [card_univ] at hc
    exact (Nat.cast_le.mpr hc).trans (le_add_of_nonneg_left (by norm_num))
  · rw [ite_eq_right h, add_zero]
    have hab : (a : ZMod p) + b ≠ 0 := fun he ↦
      h (Units.ext (eq_neg_of_add_eq_zero_right he))
    have hsub : (univ.filter fun z ↦ pairSums z = pairSums (a,b)) ⊆ {(a,b),(b,a)} := by
      rintro ⟨c,d⟩ hz
      rw [mem_insert, mem_singleton]
      exact pairSums_eq hab (mem_filter.mp hz).2
    exact_mod_cast (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))

theorem pairSums_collisions (p : ℕ) [Fact p.Prime] :
    (∑ z : (ZMod p)ˣ × (ZMod p)ˣ,
      ((univ.filter fun w ↦ pairSums w = pairSums z).card : ℝ)) ≤
      3 * (Fintype.card (ZMod p)ˣ : ℝ) ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ pairSums_count a b).trans_eq ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ,
    ite_true]
  ring

/-- Kloosterman sum Kₚ(s,t) in Section 14. -/
def klo (s t : ZMod p) : ℂ :=
  ∑ a : (ZMod p)ˣ, stdAddChar (s * (a : ZMod p) + t / (a : ZMod p))

def char2 (x z : ZMod p × ZMod p) : ℂ := stdAddChar (x.1 * z.1 + x.2 * z.2)

theorem klo_sq (s t : ZMod p) :
    klo s t ^ 2 = ∑ z : (ZMod p)ˣ × (ZMod p)ˣ, char2 (s,t) (pairSums z) := by
  rw [klo, sq, sum_mul, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun a ↦ ?_
  rw [mul_sum]
  refine Fintype.sum_congr _ _ fun b ↦ ?_
  rw [← AddChar.map_add_eq_mul]
  unfold char2 pairSums
  apply congrArg stdAddChar
  simp only [div_eq_mul_inv]
  ring

theorem char2_orthogonal (u v : ZMod p × ZMod p) :
    (∑ x, char2 x u * conj (char2 x v)) = if u = v then (((p : ℝ) ^ 2 : ℝ) : ℂ) else 0 := by
  calc
    _ = (∑ s, stdAddChar (s * (u.1 - v.1))) * ∑ t, stdAddChar (t * (u.2 - v.2)) := by
        rw [Fintype.sum_prod_type, sum_mul]
        refine Fintype.sum_congr _ _ fun s ↦ ?_
        rw [mul_sum]
        refine Fintype.sum_congr _ _ fun t ↦ ?_
        simp only [char2, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
        apply congrArg stdAddChar
        ring
    _ = _ := by
        rw [sum_char, sum_char]
        simp only [sub_eq_zero, Prod.ext_iff, Complex.ofReal_pow, Complex.ofReal_natCast]
        by_cases h₁ : u.1 = v.1 <;> by_cases h₂ : u.2 = v.2 <;> simp [h₁, h₂, sq]

/-- The fourth moment, with p−1 kept in the cardinality factor. -/
theorem klo_moment (p : ℕ) [Fact p.Prime] :
    (∑ s : ZMod p, ∑ t, ‖klo s t‖ ^ 4) ≤
      (p : ℝ) ^ 2 * (3 * (Fintype.card (ZMod p)ˣ : ℝ) ^ 2) := by
  have he := collision_identity char2 ((p : ℝ) ^ 2) char2_orthogonal (pairSums (p := p))
  rw [Fintype.sum_prod_type] at he
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (pairSums_collisions p)
    (sq_nonneg (p : ℝ)))
  rw [← he]
  refine Fintype.sum_congr _ _ fun s ↦ Fintype.sum_congr _ _ fun t ↦ ?_
  rw [← klo_sq, norm_pow]
  ring

theorem klo_scale (s t : ZMod p) (u : (ZMod p)ˣ) :
    klo (s * (u : ZMod p)) (t / (u : ZMod p)) = klo s t := by
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun a ↦ ?_
  apply congrArg stdAddChar
  change s * (u : ZMod p) * (a : ZMod p) + t / (u : ZMod p) / (a : ZMod p) = s * (↑(u * a) : ZMod p) + t / ↑(u * a)
  rw [Units.val_mul, mul_assoc, div_div]

/-- The multiplicative orbit has p−1 points when s is nonzero. -/
theorem klo_bound (s t : ZMod p) (hs : s ≠ 0) : ‖klo s t‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3 := by
  let j (u : (ZMod p)ˣ) := (s * (u : ZMod p), t / (u : ZMod p))
  let H (x : ZMod p × ZMod p) := ‖klo x.1 x.2‖ ^ 4
  have hj : Function.Injective j := fun _ _ h ↦ Units.ext (mul_left_cancel₀ hs (congrArg Prod.fst h))
  have hpos : 0 < (Fintype.card (ZMod p)ˣ : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ∑ x ∈ univ.image j, H x := by
        rw [sum_image hj.injOn]
        simp only [H, j, klo_scale, sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ x, H x := sum_le_univ_sum_of_nonneg (fun _ ↦ by unfold H; positivity)
    _ ≤ (p : ℝ) ^ 2 * (3 * (Fintype.card (ZMod p)ˣ : ℝ) ^ 2) := by
        rw [Fintype.sum_prod_type]
        exact klo_moment p
    _ = (Fintype.card (ZMod p)ˣ : ℝ) * ((3 * p ^ 2) * (Fintype.card (ZMod p)ˣ : ℝ)) := by ring
    _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (card_units_le p) (show 0 ≤ 3 * (p : ℝ) ^ 2 by positivity)
        apply mul_le_mul_of_nonneg_left _ hpos.le
        exact h.trans_eq (by ring)

end Odd4.Finite
