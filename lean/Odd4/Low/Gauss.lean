module

public import Odd4.Finite.Fourier
public import Odd4.Low.TwoSquares
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# One-dimensional quadratic Gauss sums

The difference of two quadratic phases is linear after translation. The
orthogonality relation therefore restricts the squared norm to the two-torsion
subgroup. For odd moduli a second change of variables determines the fourth
power of the Gauss sum itself.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset ZMod
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q]

def g (a : (ZMod q)ˣ) (b : ZMod q) : ℂ :=
  ∑ z, stdAddChar ((a : ZMod q) * z ^ 2 - b * z)

theorem g_mul_conj (a : (ZMod q)ˣ) (b : ZMod q) :
    g a b * conj (g a b) =
      ∑ h : ZMod q with 2 * h = 0, stdAddChar ((a : ZMod q) * h ^ 2 - b * h) * q := by
  let f (z : ZMod q) := (a : ZMod q) * z ^ 2 - b * z
  calc
    _ = ∑ z : ZMod q, ∑ y : ZMod q, stdAddChar (f y) * conj (stdAddChar (f z)) := by
      unfold g
      rw [map_sum, sum_mul_sum, sum_comm]
    _ = ∑ z : ZMod q, ∑ h : ZMod q,
        stdAddChar (f h) * stdAddChar (z * ((a : ZMod q) * (2 * h))) := by
      refine Fintype.sum_congr _ _ fun z => ?_
      symm
      refine Fintype.sum_equiv (Equiv.addLeft z) _ _ fun h => ?_
      change _ = stdAddChar (f (z + h)) * conj (stdAddChar (f z))
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      dsimp [f]
      ring
    _ = _ := by
      rw [sum_comm, sum_filter]
      refine Fintype.sum_congr _ _ fun h => ?_
      rw [← mul_sum, Finite.sum_char]
      simp only [a.mul_right_eq_zero, mul_ite, mul_zero, f]

theorem card_two_torsion_le (q : ℕ) [NeZero q] :
    #{h : ZMod q | 2 * h = 0} ≤ 2 := by
  have sub : (univ.filter fun h : ZMod q => 2 * h = 0) ⊆ ({0, (↑(q / 2) : ZMod q)} : Finset (ZMod q)) := by
    intro h hh
    have hz := (mem_filter.mp hh).2
    by_cases h0 : h = 0
    · simp [h0]
    have hn : h.val ≠ 0 := mt (ZMod.val_eq_zero h).mp h0
    have hd : q ∣ 2 * h.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using hz
    have h2 : 2 * h.val = q :=
      Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by have := h.val_lt; omega)
    have he : h.val = q / 2 := by omega
    exact mem_insert_of_mem (mem_singleton.mpr (by rw [← he, ZMod.natCast_zmod_val]))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

/-- This upper bound includes even moduli and the trivial ring. -/
theorem g_norm_sq_le (a : (ZMod q)ˣ) (b : ZMod q) :
    ‖g a b‖ ^ 2 ≤ 2 * (q : ℝ) := by
  have h := congrArg (fun z : ℂ => ‖z‖) (g_mul_conj a b)
  simp only [norm_mul, RCLike.norm_conj, ← sq] at h
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, AddChar.norm_apply, Complex.norm_natCast, one_mul, sum_const,
    nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_two_torsion_le q) (Nat.cast_nonneg _)

/-- For odd moduli the only surviving translation is zero. -/
theorem g_mul_conj_odd (hq : Odd q) (a : (ZMod q)ˣ) (b : ZMod q) :
    g a b * conj (g a b) = (q : ℂ) := by
  rw [g_mul_conj]
  simp [sum_filter, (two_unit hq).mul_right_eq_zero]

theorem g_zero_sq_eq (a : (ZMod q)ˣ) :
    g a 0 ^ 2 = ∑ z : ZMod q × ZMod q, stdAddChar ((a : ZMod q) * (z.1 ^ 2 + z.2 ^ 2)) := by
  rw [sq, g, sum_mul_sum, Fintype.sum_prod_type]
  simp only [zero_mul, sub_zero, mul_add, AddChar.map_add_eq_mul]

theorem g_zero_sq_conj (hq : Odd q) (a : (ZMod q)ˣ) :
    conj (g a 0 ^ 2) = g a 0 ^ 2 := by
  obtain ⟨u, v, huv⟩ := neg_one_two_squares hq
  rw [g_zero_sq_eq, map_sum]
  refine Fintype.sum_equiv (negateSquaresEquiv u v huv) _ _ fun z => ?_
  rw [negateSquaresEquiv_sq, mul_neg, AddChar.map_neg_eq_conj]

/-- The sign in the square of the odd Gauss sum disappears in four variables. -/
theorem g_zero_fourth (hq : Odd q) (a : (ZMod q)ˣ) :
    g a 0 ^ 4 = (q : ℂ) ^ 2 := by
  calc
    _ = g a 0 ^ 2 * conj (g a 0 ^ 2) := by rw [g_zero_sq_conj hq]; ring
    _ = (g a 0 * conj (g a 0)) ^ 2 := by rw [map_pow, mul_pow]
    _ = _ := by rw [g_mul_conj_odd hq]

omit [NeZero q] in
theorem four_mul_unit (hq : Odd q) (a : (ZMod q)ˣ) :
    IsUnit (4 * (a : ZMod q)) := by
  rw [show (4 : ZMod q) = 2 * 2 by ring]
  exact ((two_unit hq).mul (two_unit hq)).mul a.isUnit

/-- Completing the square in the presence of a linear phase. -/
theorem g_odd (hq : Odd q) (a : (ZMod q)ˣ) (b : ZMod q) :
    g a b = g a 0 * stdAddChar (-((4 * (a : ZMod q))⁻¹ * b ^ 2)) := by
  let c := (2 * (a : ZMod q))⁻¹ * b
  have hc : 2 * (a : ZMod q) * c = b := by
    dsimp [c]
    rw [← mul_assoc, ZMod.mul_inv_of_unit _ ((two_unit hq).mul a.isUnit), one_mul]
  have hcc : (a : ZMod q) * c ^ 2 = (4 * (a : ZMod q))⁻¹ * b ^ 2 := by
    apply (four_mul_unit hq a).mul_right_inj.mp
    rw [← mul_assoc (4 * (a : ZMod q)) _ (b ^ 2),
      ZMod.mul_inv_of_unit _ (four_mul_unit hq a), one_mul, ← hc]
    ring
  unfold g
  rw [sum_mul]
  symm
  refine Fintype.sum_equiv (Equiv.addRight c) _ _ fun z => ?_
  change _ = stdAddChar ((a : ZMod q) * (z + c) ^ 2 - b * (z + c))
  rw [← AddChar.map_add_eq_mul, ← hcc, ← hc]
  congr 1
  ring

end Odd4.Low
