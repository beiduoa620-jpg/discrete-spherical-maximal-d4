module

public import Odd4.Low.LiftPhase
import Mathlib.Tactic.FieldSimp

/-!
# Lifting an odd denominator

The formula for `C_lift` sums over `(h,e)` with `h*e=d`. In the proof, the
Möbius coefficient removes the condition that the numerator be coprime to
`d`. Summing the `h` lifts over a fixed residue modulo `v` then imposes
`h ∣ n`. The unit used in `K_gcd` depends only on `v,h`.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset ZMod Odd4.Finite
open scoped ArithmeticFunction.Moebius

variable {v : ℕ} [NeZero v]

omit [NeZero v] in
theorem inv_mul_cancel_unit (x y : ZMod v) (hx : IsUnit x) (hy : IsUnit y) :
    (x * y)⁻¹ * y = x⁻¹ := by
  apply hx.mul_right_inj.mp
  rw [ZMod.mul_inv_of_unit x hx, mul_comm _ y, ← mul_assoc, ZMod.mul_inv_of_unit _ (hx.mul hy)]

theorem K_unit (hv : Odd v) (w : (ZMod v)ˣ) (r t : ZMod v) (b : Vec v) :
    K r ((w : ZMod v) * t) b = K ((w : ZMod v) * r) t b := by
  unfold K
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun a => ?_
  have he : (4 * ((w : ZMod v) * a))⁻¹ * ((w : ZMod v) * t) =
      (4 * (a : ZMod v))⁻¹ * t := by
    rw [mul_comm (w : ZMod v) (a : ZMod v), ← mul_assoc, ← mul_assoc,
      inv_mul_cancel_unit _ _ (four_mul_unit hv a) w.isUnit]
  simp only [Equiv.coe_mulLeft, Units.val_mul, he]
  rw [show (w : ZMod v) * r * -(a : ZMod v) = r * -((w : ZMod v) * a) by ring]

theorem K_gcd (hv : Odd v) (h : ℕ) :
    ∃ w : (ZMod v)ˣ, ∀ (r : ZMod v) (b : Vec v),
      K r (h : ZMod v) b = K ((w : ZMod v) * r) (h.gcd v : ZMod v) b := by
  obtain ⟨w, hw⟩ := exists_unit_mul_gcd (v := v) h
  refine ⟨w, fun r b => ?_⟩
  rw [hw, K_unit hv]

theorem liftPhase_cancel (hv : Odd v) {e a : ℕ} (he : e.Coprime v) (ha : a.Coprime v)
    (h : ℕ) (b : Vec v) : liftPhase (h * e) (e * a) b = liftPhase h a b := by
  have hu : IsUnit (4 * (a : ZMod v)) := by
    simpa only [coe_unitOfCoprime] using four_mul_unit hv (unitOfCoprime a ha)
  unfold liftPhase
  rw [Nat.cast_mul, Nat.cast_mul, mul_comm (e : ZMod v) (a : ZMod v),
    mul_comm (h : ZMod v) (e : ZMod v), ← mul_assoc (4 : ZMod v),
    ← mul_assoc _ (e : ZMod v) (h : ZMod v),
    inv_mul_cancel_unit _ _ hu ((ZMod.isUnit_iff_coprime e v).mpr he)]

theorem sum_liftPhase (h : ℕ) [NeZero h] (n : ℕ) (b : Vec v) :
    (∑ a ∈ range (v * h) with a.Coprime v, charNat (v * h) n a * liftPhase h a b) =
      if h ∣ n then (h : ℂ) * (v : ℂ) ^ 2 * K ((n / h : ℕ) : ZMod v) (h : ZMod v) b
        else 0 := by
  have hv : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  have hphase (a l : ℕ) : liftPhase h (a + v * l) b = liftPhase h a b := by
    simp only [liftPhase, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  have hcop (a l : ℕ) : (a + v * l).Coprime v ↔ a.Coprime v := by
    simp only [← ZMod.isUnit_iff_coprime, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, add_zero]
  rw [sum_filter, sum_blocks]
  have hinner (a : ℕ) :
      (∑ l ∈ range h, if (a + v * l).Coprime v then
        charNat (v * h) n (a + v * l) * liftPhase h (a + v * l) b else 0) =
      if a.Coprime v then
        (if h ∣ n then (h : ℂ) * charNat v (n / h) a else 0) * liftPhase h a b else 0 := by
    simp only [hphase, hcop]
    split
    · rw [← sum_mul, sum_charNat_lifts]
    · simp
  simp only [hinner]
  by_cases hd : h ∣ n
  · simp only [hd, ite_true, ← sum_filter, K_as_sum, mul_assoc, ← mul_sum]
    field_simp
  · simp [hd]

theorem sum_liftPhase_multiple {d h e : ℕ} [NeZero d] [NeZero h] [NeZero e]
    (hv : Odd v) (hd : h * e = d) (he : e.Coprime v) (n : ℕ) (b : Vec v) :
    (∑ a ∈ range (v * h) with a.Coprime v,
      charNat (v * d) n (e * a) * liftPhase d (e * a) b) =
      if h ∣ n then (h : ℂ) * (v : ℂ) ^ 2 * K ((n / h : ℕ) : ZMod v) (h : ZMod v) b
        else 0 := by
  rw [← sum_liftPhase h n b]
  refine sum_congr rfl fun a ha => ?_
  rw [charNat_cancel (show v * d = v * h * e by rw [← hd, Nat.mul_assoc])]
  rw [← hd, liftPhase_cancel hv he (mem_filter.mp ha).2]

/-- The lift formula with no coprimality assumption between the two odd moduli. -/
theorem C_lift {d : ℕ} [NeZero d] (hv : Odd v) (hd : Odd d) (n : ℕ) (b : Vec v) :
    C (n : ZMod (v * d)) (liftVec d b) =
      ∑ p ∈ d.divisorsAntidiagonal,
        if p.2.Coprime v ∧ p.1 ∣ n then
          (μ p.2 : ℂ) / ((p.1 : ℂ) * (p.2 : ℂ) ^ 2) *
            K ((n / p.1 : ℕ) : ZMod v) (p.1 : ZMod v) b
        else 0 := by
  rw [C_lift_as_sum d (hv.mul hd), sum_moebius_coprime_mul v d (NeZero.ne d), mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h, e⟩ := p
  have hde : h * e = d := (Nat.mem_divisorsAntidiagonal.mp hp).1
  have hh := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hp)
  have he := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)
  have : NeZero h := ⟨hh.ne'⟩
  have : NeZero e := ⟨he.ne'⟩
  have hv' : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  have hh' : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  have he' : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne e)
  dsimp only
  by_cases hev : e.Coprime v
  · rw [ite_eq_left hev, sum_liftPhase_multiple hv hde hev n b]
    by_cases hhn : h ∣ n
    · rw [ite_eq_left hhn, ite_eq_left (And.intro hev hhn), ← hde]
      push_cast
      field_simp
    · rw [ite_eq_right hhn, ite_eq_right (fun h' => hhn h'.2), mul_zero, mul_zero]
  · rw [ite_eq_right hev, ite_eq_right (fun h' => hev h'.1), mul_zero]

end Odd4.Low
