module

public import Odd4.RationalMaps.Basic
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Encoding functions on a finite image

Each indicator on the prime field is represented by 1−(X−a)^(p−1).
Multiplying these indicators over the output coordinates and expanding the
finite product gives a sum of monomials with individual exponents below p.
-/

@[expose] public section

noncomputable section

namespace Odd4.RationalMaps

open Finset

variable {m n p : ℕ} [Fact p.Prime]

abbrev Exponents (n p : ℕ) := Fin n → Fin p

def indicator (a : ZMod p) : Polynomial (ZMod p) :=
  1 - (Polynomial.X - Polynomial.C a) ^ (p-1)

theorem degree_indicator (a : ZMod p) : (indicator a).natDegree < p := by
  have hp := (Fact.out : p.Prime).two_le
  unfold indicator
  refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
  · rw [Polynomial.natDegree_one]
    omega
  · exact Polynomial.natDegree_pow_le.trans_lt
      (by rw [Polynomial.natDegree_X_sub_C, mul_one]; omega)

theorem eval_indicator (a x : ZMod p) :
    (∑ i : Fin p, (indicator a).coeff i.val * x ^ i.val) = if x = a then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (indicator a).coeff i * x ^ i),
    ← Polynomial.eval_eq_sum_range' (degree_indicator a)]
  simp only [indicator, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  by_cases h : x = a
  · have hp := (Fact.out : p.Prime).two_le
    rw [ite_eq_left h, h, sub_self, zero_pow (by omega : p-1 ≠ 0), sub_zero]
  · rw [ite_eq_right h, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h), sub_self]

def powerValue (e : Exponents n p) (x : Space n p) : ZMod p :=
  ∏ i, (x i) ^ (e i).val

def pointCoeff (z : Space n p) (e : Exponents n p) : ZMod p :=
  ∏ i, (indicator (z i)).coeff (e i).val

theorem point_indicator (z x : Space n p) :
    (∑ e : Exponents n p, pointCoeff z e * powerValue e x) = if x = z then 1 else 0 := by
  simp only [pointCoeff, powerValue, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n ↦ Fin p)
    (fun i j ↦ (indicator (z i)).coeff j.val * x i ^ j.val)]
  simp only [eval_indicator, prod_boole, mem_univ, forall_const, funext_iff]

def interpolation {S : Finset (Space n p)} (g : S → ZMod p) (e : Exponents n p) : ZMod p :=
  ∑ z : S, g z * pointCoeff z e

theorem interpolate {S : Finset (Space n p)} (g : S → ZMod p) (x : S) :
    (∑ e : Exponents n p, interpolation g e * powerValue e x.val) = g x := by
  simp only [interpolation, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, point_indicator, Subtype.val_inj, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ite_true]

/-- An injective code for all scalar functions bounds the number of points. -/
theorem code_card {X Z : Type} [Fintype X] [Fintype Z]
    (code : (X → ZMod p) → Z → ZMod p) (h : Function.Injective code) :
    Fintype.card X ≤ Fintype.card Z := by
  classical
  have hc := Fintype.card_le_of_injective code h
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card] at hc
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hc

end Odd4.RationalMaps
