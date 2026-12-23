module

public import Odd4.Low.CRT
public import Odd4.Low.DivisorSums
import Mathlib.Tactic.FieldSimp

/-!
# Quadratic phases at a lifted frequency

The vector `liftVec d b` represents `b/v` at modulus `v*d`. We first
write the coefficient as a sum over ordinary integers. This separates the
character at modulus `v*d` from the remaining quadratic phase at modulus `v`.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset ZMod Odd4.Finite

def charNat (q : ℕ) [NeZero q] (n a : ℕ) : ℂ :=
  stdAddChar ((n : ZMod q) * -(a : ZMod q))

theorem charNat_cancel {q m e : ℕ} [NeZero q] [NeZero m] [NeZero e]
    (he : q = m * e) (n a : ℕ) : charNat q n (e * a) = charNat m n a := by
  unfold charNat
  rw [Nat.cast_mul, show (n : ZMod q) * -((e : ZMod q) * a) =
    (e : ZMod q) * ((n : ZMod q) * -(a : ZMod q)) by ring, std_scale he]
  simp only [map_mul, map_neg, map_natCast]

theorem charNat_cancel_left {q m e : ℕ} [NeZero q] [NeZero m] [NeZero e]
    (he : q = m * e) (n a : ℕ) : charNat q (e * n) a = charNat m n a := by
  unfold charNat
  rw [Nat.cast_mul, mul_assoc, std_scale he]
  simp only [map_mul, map_neg, map_natCast]

theorem sum_charNat (q : ℕ) [NeZero q] (n : ℕ) :
    ∑ l ∈ range q, charNat q n l = if q ∣ n then (q : ℂ) else 0 := by
  have h := Finite.sum_char (-(n : ZMod q))
  rw [sum_zmod_range] at h
  simpa only [charNat, mul_neg, neg_mul, mul_comm (n : ZMod q), neg_eq_zero,
    ZMod.natCast_eq_zero_iff] using h

theorem sum_charNat_lifts (v h : ℕ) [NeZero v] [NeZero h] (n a : ℕ) :
    ∑ l ∈ range h, charNat (v * h) n (a + v * l) =
      if h ∣ n then (h : ℂ) * charNat v (n / h) a else 0 := by
  have hsplit (l : ℕ) :
      charNat (v * h) n (a + v * l) = charNat (v * h) n a * charNat h n l := by
    rw [← charNat_cancel (Nat.mul_comm v h) n l]
    simp only [charNat, Nat.cast_add, neg_add, mul_add, AddChar.map_add_eq_mul]
  simp only [hsplit, ← mul_sum, sum_charNat]
  by_cases hd : h ∣ n
  · rw [ite_eq_left hd, ite_eq_left hd, mul_comm,
      ← charNat_cancel_left (show v * h = v * h from rfl) (n / h) a, Nat.mul_div_cancel' hd]
  · rw [ite_eq_right hd, ite_eq_right hd, mul_zero]

variable {v : ℕ} [NeZero v]

def liftVec (d : ℕ) (b : Vec v) : Vec (v * d) :=
  (d : ZMod (v * d)) • (fun i => ((b i).val : ZMod (v * d)))

omit [NeZero v] in
theorem liftVec_apply (d : ℕ) (b : Vec v) (i : Fin 4) :
    liftVec d b i = (d : ZMod (v * d)) * (b i).val := rfl

omit [NeZero v] in
/-- The inverse of a unit commutes with reduction, including to modulus one. -/
theorem cast_inv_unit {m : ℕ} (h : v ∣ m) (x : ZMod m) (hx : IsUnit x) :
    castHom h (ZMod v) x⁻¹ = (castHom h (ZMod v) x)⁻¹ := by
  have hu := hx.map (castHom h (ZMod v))
  apply hu.mul_right_inj.mp
  rw [← map_mul, ZMod.mul_inv_of_unit x hx, map_one, ZMod.mul_inv_of_unit _ hu]

def liftPhase (d a : ℕ) (b : Vec v) : ℂ :=
  stdAddChar (-((4 * (a : ZMod v))⁻¹ * (d : ZMod v) * quad b))

theorem phase_reduce (d : ℕ) [NeZero d] (hd : Odd (v * d))
    (a : ℕ) (ha : a.Coprime (v * d)) (b : Vec v) :
    stdAddChar (-((4 * (a : ZMod (v * d)))⁻¹ * quad (liftVec d b))) = liftPhase d a b := by
  let c : Vec (v * d) := fun i => ((b i).val : ZMod (v * d))
  let π := castHom (dvd_mul_right v d) (ZMod v)
  have hquad : π (quad c) = quad b := by
    simp only [quad, c, map_sum, map_pow, map_natCast, natCast_zmod_val]
  have hu : IsUnit (4 * (a : ZMod (v * d))) := by
    simpa only [coe_unitOfCoprime] using four_mul_unit hd (unitOfCoprime a ha)
  change stdAddChar (-((4 * (a : ZMod (v * d)))⁻¹ * quad ((d : ZMod (v * d)) • c))) = _
  rw [quad_smul, show -((4 * (a : ZMod (v * d)))⁻¹ * ((d : ZMod (v * d)) ^ 2 * quad c)) =
    (d : ZMod (v * d)) * (-((4 * (a : ZMod (v * d)))⁻¹ * d * quad c)) by ring,
    std_scale (m := v) rfl]
  change stdAddChar (π _) = _
  rw [map_neg π, map_mul π, map_mul π, hquad, map_natCast π]
  dsimp only [π]
  rw [cast_inv_unit _ _ hu]
  simp only [map_mul, map_ofNat, map_natCast, liftPhase]

theorem C_lift_as_sum (d : ℕ) [NeZero d] (hd : Odd (v * d)) (n : ℕ) (b : Vec v) :
    C (n : ZMod (v * d)) (liftVec d b) =
      ((↑(v * d) : ℂ) ^ 2)⁻¹ *
        ∑ a ∈ range (v * d) with a.Coprime (v * d), charNat (v * d) n a * liftPhase d a b := by
  rw [C_eq_K_one hd]
  unfold K
  rw [sum_units_range (fun a : ZMod (v * d) =>
    stdAddChar ((n : ZMod (v * d)) * -a) *
      (((↑(v * d) : ℂ) ^ 2)⁻¹ * stdAddChar (-((4 * a)⁻¹ * 1 * quad (liftVec d b))))), mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_one, phase_reduce d hd a (mem_filter.mp ha).2 b, charNat]
  ring

theorem K_as_sum (r t : ℕ) (b : Vec v) :
    K (r : ZMod v) (t : ZMod v) b =
      ((v : ℂ) ^ 2)⁻¹ * ∑ a ∈ range v with a.Coprime v, charNat v r a * liftPhase t a b := by
  unfold K
  rw [sum_units_range (fun a : ZMod v => stdAddChar ((r : ZMod v) * -a) *
    (((v : ℂ) ^ 2)⁻¹ * stdAddChar (-((4 * a)⁻¹ * (t : ZMod v) * quad b)))), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold charNat liftPhase
  ring

end Odd4.Low
