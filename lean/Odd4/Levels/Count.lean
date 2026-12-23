module

public import Odd4.Levels.Scale

/-!
# Counting denominators by the chosen squarefree divisor

The exceptional counts are unweighted. On the large denominator range the
loss from replacing 1/q by J(R)²/R is harmless. The same argument bounds
small chosen moduli and chosen moduli dividing a specified nonzero integer.
-/

@[expose] public section

noncomputable section

namespace Odd4.Levels

open Finset

set_option exponentiation.threshold 100000

def denominators (R : ℕ) : Finset ℕ := Ioc (Low.smallCut R) (2*R)

theorem denominator_card (R : ℕ) : (denominators R).card ≤ 2*R := by
  rw [denominators, Nat.card_Ioc]
  exact Nat.sub_le _ _

variable {R u k D q : ℕ}

theorem denominator_pos (h : q ∈ denominators R) : 0 < q :=
  lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp h).1

theorem denominator_upper (h : q ∈ denominators R) : q ≤ 2*R := (mem_Ioc.mp h).2

theorem Scale.twice_upper (h : Scale R u k) : 2*R ≤ u^8101 := by
  rw [show 8101 = 8100 + 1 by rfl, pow_succ']
  exact Nat.mul_le_mul ((show 2 ≤ 16 by decide).trans h.big) h.high

theorem Scale.parameters (h : Scale R u k) (hq : q ∈ denominators R) (s : Factors D q) :
    s.b ∈ Icc 1 (u^4100) ∧ s.c ∈ Icc 1 (u^2800) := by
  have hp := denominator_pos hq
  have hu := (denominator_upper hq).trans h.twice_upper
  have hsq := (Nat.le_of_dvd hp s.square_dvd).trans hu
  have hcu := (Nat.le_of_dvd hp s.cube_dvd).trans hu
  have hb : s.b ≠ 0 := by
    intro he
    have hs := s.factor
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, mul_zero] at hs
    exact hp.ne' hs
  have hc : s.c ≠ 0 := by
    intro he
    have hs := s.factor
    rw [he, zero_pow (by decide : 3 ≠ 0), mul_zero, mul_zero] at hs
    exact hp.ne' hs
  refine ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hb,?_⟩, mem_Icc.mpr ⟨Nat.pos_of_ne_zero hc,?_⟩⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul]
    exact hsq.trans (Nat.pow_le_pow_right h.positive (by decide))
  · apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [← pow_mul]
    exact hcu.trans (Nat.pow_le_pow_right h.positive (by decide))

theorem Scale.count_moduli (h : Scale R u k) (hD : 0 < D) (hD' : D ≤ R^10)
    (T : Finset ℕ) (hT : T.card ≤ u ^ 8) :
    ((denominators R).filter fun q ↦ (factors D q).modulus ∈ T).card * u^1000 ≤ R := by
  let X := (denominators R).filter fun q ↦ (factors D q).modulus ∈ T
  let Y := T ×ˢ D.divisors ×ˢ Icc 1 (u^4100) ×ˢ Icc 1 (u^2800)
  let j (q : ℕ) := ((factors D q).modulus, (factors D q).a, (factors D q).b, (factors D q).c)
  have hj : Function.Injective j := by
    let prod (z : ℕ × ℕ × ℕ × ℕ) := z.1 * (z.2.1 * z.2.2.1 ^ 2 * z.2.2.2 ^ 3)
    have he : Function.LeftInverse prod j := fun q ↦ (factors D q).factor.symm
    exact he.injective
  have hm : Set.MapsTo j ↑X ↑Y := by
    intro q hq
    obtain ⟨hd, ht⟩ := mem_filter.mp hq
    obtain ⟨hb,hc⟩ := h.parameters hd (factors D q)
    exact mem_product.mpr ⟨ht, mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨(factors D q).divides,hD.ne'⟩, mem_product.mpr ⟨hb,hc⟩⟩⟩
  have hy : Y.card ≤ u^8 * (u * (u^4100 * u^2800)) := by
    simp only [Y, card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul hT (Nat.mul_le_mul_right _ (h.tau hD hD'))
  refine le_trans (Nat.mul_le_mul_right _ ((card_le_card_of_injOn j hm hj.injOn).trans hy))
    (le_trans ?_ h.low)
  rw [← pow_add, ← pow_succ', ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right h.positive (by decide)

theorem Scale.count_small (h : Scale R u k) (hD : 0 < D) (hD' : D ≤ R^10) :
    ((denominators R).filter fun q ↦ (factors D q).modulus < u^8).card * u^1000 ≤ R := by
  simpa only [mem_range] using h.count_moduli hD hD' (range (u^8)) (card_range _).le

theorem Scale.count_divides (h : Scale R u k) (hD : 0 < D) (hD' : D ≤ R^10)
    {t : ℕ} (ht : 0 < t) (ht' : t ≤ R^10) :
    ((denominators R).filter fun q ↦ (factors D q).modulus ∣ t).card * u^1000 ≤ R := by
  have hc := h.count_moduli hD hD' t.divisors
    ((h.tau ht ht').trans (Nat.le_self_pow (by decide) _))
  simpa only [Nat.mem_divisors, and_iff_left ht.ne'] using hc


/-- For fixed radii we can afford a substantially larger threshold
for the squarefree part e. Group q = e a b² c³ by t = e b c.
Then t² divides e q, and t, a, b and c determine q. -/
theorem Scale.count_fixed (h : Scale R u k) (hD : 0 < D) (hD' : D ≤ R^10) :
    ((denominators R).filter fun q ↦ (factors D q).modulus < u^3000).card * u^1401 ≤ R := by
  let T := Icc 1 (u^5600)
  let Y (t : ℕ) := (D.divisors ×ˢ t.divisors ×ˢ t.divisors).image
    (fun v => t * (v.1 * v.2.1 * v.2.2 ^ 2))
  let X := (denominators R).filter fun q ↦ (factors D q).modulus < u^3000
  have hx : X ⊆ T.biUnion Y := by
    intro q hq
    obtain ⟨hq,he⟩ := mem_filter.mp hq
    let s := factors D q
    let t := s.modulus * s.b * s.c
    have heq : q = t * (s.a * s.b * s.c^2) := by
      calc
        _ = s.modulus * (s.a * s.b^2 * s.c^3) := s.factor
        _ = _ := by unfold t; ring
    have hp := denominator_pos hq
    have ht0 : 0 < t := Nat.pos_of_mul_pos_right (hp.trans_eq heq)
    have hd : t ^ 2 ∣ s.modulus * q := by
      refine ⟨s.a * s.c,?_⟩
      refine (congrArg (s.modulus * ·) heq).trans ?_
      unfold t
      ring
    have ht : t ≤ u ^ 5600 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      refine (Nat.le_of_dvd (mul_pos (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right ht0))
        hp) hd).trans ?_
      refine (Nat.mul_le_mul he.le ((denominator_upper hq).trans h.twice_upper)).trans ?_
      rw [← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right h.positive (by decide)
    refine mem_biUnion.mpr ⟨t,mem_Icc.mpr ⟨ht0,ht⟩,
      mem_image.mpr ⟨(s.a,s.b,s.c),?_,heq.symm⟩⟩
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨s.divides,hD.ne'⟩,mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _),ht0.ne'⟩,
       Nat.mem_divisors.mpr ⟨Nat.dvd_mul_left _ _,ht0.ne'⟩⟩⟩
  have hy (t : ℕ) (ht : t ∈ T) : (Y t).card ≤ u ^ 3 := by
    obtain ⟨ht0,ht⟩ := mem_Icc.mp ht
    have hr := ht.trans ((Nat.pow_le_pow_right h.positive (by decide : 5600 ≤ 8000)).trans h.low)
    have ht' := h.tau ht0 (hr.trans (Nat.le_self_pow (by decide : 10 ≠ 0) _))
    refine card_image_le.trans ?_
    rw [card_product,card_product,pow_succ',sq]
    exact Nat.mul_le_mul (h.tau hD hD') (Nat.mul_le_mul ht' ht')
  have hcount := (card_le_card hx).trans (card_biUnion_le.trans (sum_le_sum hy))
  rw [sum_const,smul_eq_mul,show T.card = u^5600 by simp [T],← pow_add] at hcount
  refine (Nat.mul_le_mul_right _ hcount).trans ?_
  rw [← pow_add]
  exact (Nat.pow_le_pow_right h.positive (by decide)).trans h.low


end Odd4.Levels
