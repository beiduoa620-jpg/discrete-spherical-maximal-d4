module

public import Odd4.Finite.Kernel

/-!
# Elementary finite Fourier identities

The orthogonality lemma is stated for rectangular matrices.  Its columns may be
indexed by an arbitrary subset of the frequency group, including just the units.
-/

@[expose] public section

noncomputable section

namespace Odd4.Finite

open Finset ZMod
open scoped ComplexConjugate

section Rectangular
variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem sum_energy_eq [DecidableEq Y] (K : X → Y → ℂ) (C : ℝ)
    (h : ∀ i j, (∑ x, K x i * conj (K x j)) = if i = j then (C : ℂ) else 0)
    (f : Y → ℂ) :
    (∑ x, ‖∑ i, K x i * f i‖ ^ 2) = C * ∑ i, ‖f i‖ ^ 2 := by
  apply Complex.ofReal_injective
  calc
    _ = ∑ x, ∑ i, ∑ j, K x i * conj (K x j) * (f i * conj (f j)) := by
      simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, map_sum, map_mul,
        sum_mul]
      simp only [mul_sum]
      refine Fintype.sum_congr _ _ fun x ↦ Fintype.sum_congr _ _ fun i ↦
        Fintype.sum_congr _ _ fun j ↦ ?_
      ring
    _ = ∑ i, ∑ j, (∑ x, K x i * conj (K x j)) * (f i * conj (f j)) := by
      rw [sum_comm]
      refine Fintype.sum_congr _ _ fun i ↦ ?_
      rw [sum_comm]
      simp only [sum_mul]
    _ = _ := by
      simp only [h, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Complex.mul_conj,
        Complex.sq_norm, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]

/-- Bounding a pullback by adding a coordinate which makes the map injective. -/
theorem sum_comp_le {A : Type*} [Fintype A] (j : X → Y) (u : X → A)
    (h : Function.Injective (fun x ↦ (j x, u x))) (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ x, f (j x)) ≤ (Fintype.card A : ℝ) * ∑ y, f y := by
  classical
  let g (z : Y × A) := f z.1
  calc
    _ = ∑ z ∈ univ.image (fun x ↦ (j x, u x)), g z :=
      (sum_image h.injOn).symm
    _ ≤ ∑ z, g z := sum_le_univ_sum_of_nonneg (fun z ↦ hf z.1)
    _ = _ := by simp only [Fintype.sum_prod_type, g, sum_const, card_univ,
        nsmul_eq_mul, mul_sum]

end Rectangular

section Cyclic
variable {q : ℕ} [NeZero q]

theorem sum_char (a : ZMod q) :
    (∑ x : ZMod q, stdAddChar (x * a)) = if a = 0 then (q : ℂ) else 0 := by
  simp only [AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar q), ZMod.card,
    apply_ite Nat.cast, Nat.cast_zero]

theorem char_energy {I : Type*} [Fintype I] (j : I → ZMod q)
    (hj : Function.Injective j) (f : I → ℂ) :
    (∑ x, ‖∑ i, stdAddChar (x * j i) * f i‖ ^ 2) = (q : ℝ) * ∑ i, ‖f i‖ ^ 2 := by
  classical
  refine sum_energy_eq (fun x i ↦ stdAddChar (x * j i)) q ?_ f
  intro i l
  simp only [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg, ← mul_sub, sum_char, sub_eq_zero, hj.eq_iff, Complex.ofReal_natCast]

theorem sum_char_dot (a : Vec q) :
    (∑ x : Vec q, stdAddChar (dotProduct a x)) =
      if a = 0 then (q : ℂ) ^ 4 else 0 := by
  by_cases h : a = 0
  · simp [h]
  simp only [h, ite_false]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hne : stdAddChar (a i) ≠ 1 := by
    rw [← (stdAddChar (N := q)).map_zero_eq_one, Ne, ZMod.injective_stdAddChar.eq_iff]
    exact hi
  have e := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : Vec q))
    (fun x : Vec q ↦ stdAddChar (dotProduct a x))
  simp only [Equiv.coe_addRight, dotProduct_add, dotProduct_single_one,
    AddChar.map_add_eq_mul, ← sum_mul] at e
  by_contra h0
  exact hne (mul_left_cancel₀ h0 (e.trans (mul_one _).symm))

/-- Unnormalised Fourier transform with the positive sign convention. -/
def dft4 (f : Vec q → ℂ) (x : Vec q) : ℂ :=
  ∑ i, stdAddChar (dotProduct i x) * f i

theorem dft4_energy (f : Vec q → ℂ) :
    (∑ x, ‖dft4 f x‖ ^ 2) = (q : ℝ) ^ 4 * ∑ i, ‖f i‖ ^ 2 := by
  refine sum_energy_eq (fun x i ↦ stdAddChar (dotProduct i x)) ((q : ℝ) ^ 4) ?_ f
  intro i l
  simp only [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg, ← sub_dotProduct, sum_char_dot, sub_eq_zero,
    Complex.ofReal_pow, Complex.ofReal_natCast]

end Cyclic

end Odd4.Finite
