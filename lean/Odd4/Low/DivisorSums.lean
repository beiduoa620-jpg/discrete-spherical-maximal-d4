module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Units

/-!
# Finite sums over reduced residues

The Möbius expansion below separates the coprimality conditions for `v`
and `d`. It never assumes that `v` and `d` are coprime.
-/

@[expose] public section

namespace Odd4.Low

open Finset ZMod ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem sum_zmod_range {A : Type*} [AddCommMonoid A] {q : ℕ} [NeZero q] (f : ZMod q → A) :
    (∑ z : ZMod q, f z) = ∑ a ∈ range q, f (a : ZMod q) := by
  refine sum_bij (fun z _ => z.val) (fun z _ => mem_range.mpr z.val_lt)
    (fun _ _ _ _ he => ZMod.val_injective q he) ?_ (fun z _ => ?_)
  · intro a ha
    exact ⟨a, mem_univ _, ZMod.val_cast_of_lt (mem_range.mp ha)⟩
  · rw [ZMod.natCast_zmod_val]

theorem sum_units_range {A : Type*} [AddCommMonoid A] {q : ℕ} [NeZero q]
    (f : ZMod q → A) :
    (∑ a : (ZMod q)ˣ, f a) = ∑ a ∈ range q with a.Coprime q, f (a : ZMod q) := by
  refine sum_bij (fun a _ => (a : ZMod q).val) ?_ ?_ ?_ ?_
  · intro a _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), val_coe_unit_coprime a⟩
  · intro x _ y _ hxy
    exact Units.ext (ZMod.val_injective q hxy)
  · intro a ha
    obtain ⟨haq, ha'⟩ := mem_filter.mp ha
    exact ⟨unitOfCoprime a ha', mem_univ _, by rw [coe_unitOfCoprime, val_cast_of_lt (mem_range.mp haq)]⟩
  · intro a _
    rw [natCast_zmod_val]

theorem sum_blocks {A : Type*} [AddCommMonoid A] (v h : ℕ) (f : ℕ → A) :
    (∑ a ∈ range (v * h), f a) = ∑ a ∈ range v, ∑ l ∈ range h, f (a + v * l) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib, add_comm (v * h)]

theorem sum_multiples_range {A : Type*} [AddCommMonoid A] (m e : ℕ)
    (he : 0 < e) (f : ℕ → A) :
    (∑ a ∈ range (m * e) with e ∣ a, f a) = ∑ x ∈ range m, f (e * x) := by
  symm
  refine sum_bij (fun x _ => e * x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right _ _⟩
    rw [Nat.mul_comm m e]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hx) he
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left he h
  · intro a ha
    obtain ⟨ha', hea⟩ := mem_filter.mp ha
    exact ⟨a / e, mem_range.mpr ((Nat.div_lt_iff_lt_mul he).mpr (mem_range.mp ha')),
      Nat.mul_div_cancel' hea⟩

theorem sum_moebius_coprime (a d : ℕ) (hd : d ≠ 0) :
    (∑ e ∈ d.divisors with e ∣ a, (μ e : ℂ)) = if a.Coprime d then 1 else 0 := by
  have hfilter : (d.divisors.filter fun e => e ∣ a) = (a.gcd d).divisors := by
    ext e
    simp [Nat.mem_divisors, hd, Nat.gcd_ne_zero_right hd, Nat.dvd_gcd_iff, and_comm]
  rw [hfilter, ← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  simp only [Nat.coprime_iff_gcd_eq_one, apply_ite Int.cast, Int.cast_one, Int.cast_zero]

theorem sum_moebius_coprime_mul (v d : ℕ) (hd : d ≠ 0) (f : ℕ → ℂ) :
    (∑ a ∈ range (v * d) with a.Coprime (v * d), f a) =
      ∑ p ∈ d.divisorsAntidiagonal,
        if p.2.Coprime v then (μ p.2 : ℂ) *
          (∑ a ∈ range (v * p.1) with a.Coprime v, f (p.2 * a)) else 0 := by
  calc
    _ = ∑ a ∈ range (v * d), ∑ e ∈ d.divisors,
        if e ∣ a then (μ e : ℂ) * (if a.Coprime v then f a else 0) else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_filter, ← sum_mul, sum_moebius_coprime a d hd]
      simp only [Nat.coprime_mul_iff_right, Nat.coprime_iff_gcd_eq_one]
      by_cases h : a.gcd v = 1 <;> by_cases h' : a.gcd d = 1 <;> simp [h, h']
    _ = _ := by
      rw [sum_comm, Nat.sum_divisorsAntidiagonal' (fun h e =>
        if e.Coprime v then (μ e : ℂ) *
          (∑ a ∈ range (v * h) with a.Coprime v, f (e * a)) else 0)]
      refine sum_congr rfl fun e he => ?_
      have hde := (Nat.mem_divisors.mp he).1
      have hprod : v * d = v * (d / e) * e := by
        rw [Nat.mul_assoc, Nat.div_mul_cancel hde]
      rw [← sum_filter, ← mul_sum, hprod,
        sum_multiples_range _ e (Nat.pos_of_mem_divisors he)]
      simp only [sum_filter, Nat.coprime_mul_iff_left, Nat.coprime_iff_gcd_eq_one]
      by_cases hev : e.gcd v = 1 <;> simp [hev]

/-- The unit is chosen before the spatial frequency. -/
theorem exists_unit_mul_gcd {v : ℕ} [NeZero v] (h : ℕ) :
    ∃ w : (ZMod v)ˣ, (h : ZMod v) = (w : ZMod v) * (h.gcd v : ℕ) := by
  obtain ⟨d, hd, u, hu, he⟩ := ZMod.eq_unit_mul_divisor (h : ZMod v)
  have hmod : h ≡ u.val * d [MOD v] := by
    rw [← natCast_eq_natCast_iff, Nat.cast_mul, natCast_zmod_val]
    exact he
  have hcop : u.val.Coprime v := by
    rw [← ZMod.isUnit_iff_coprime, natCast_zmod_val]
    exact hu
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec, hmod.gcd_eq, hcop.gcd_mul_left_cancel, Nat.gcd_eq_left hd, he]

end Odd4.Low
