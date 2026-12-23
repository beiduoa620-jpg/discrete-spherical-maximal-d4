module

public import Odd4.Low.Lift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Coefficients acting on a common family of values

Only the two finite residue vectors of each frequency enter. The index type
is arbitrary, so the same identities apply to every finite family of
frequencies and to restrictions of that family.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset ZMod Odd4.Finite
open scoped ArithmeticFunction.Moebius

variable {Γ : Type*} [Fintype Γ] {u v : ℕ} [NeZero u] [NeZero v]

def row (a : Γ → Vec u) (b : Γ → Vec v) (z : Γ → ℂ)
    (x : ZMod u) (r : ZMod v) (t : ℕ) : ℂ :=
  ∑ γ, C x (a γ) * K r (t : ZMod v) (b γ) * z γ

/-- The coefficient sum for the denominator `u*v*d`, before normalisation. -/
def liftRow (a : Γ → Vec u) (b : Γ → Vec v) (z : Γ → ℂ) (n d : ℕ) : ℂ :=
  if hd : d = 0 then 0 else
    have : NeZero d := ⟨hd⟩
    ∑ γ, C (n : ZMod (u * (v * d))) (joinVec (a γ) (liftVec d (b γ))) * z γ

theorem liftRow_eq (a : Γ → Vec u) (b : Γ → Vec v) (z : Γ → ℂ) (n : ℕ)
    {d : ℕ} (hv : Odd v) (hd : Odd d) (hcop : u.Coprime (v * d)) :
    liftRow a b z n d =
      ∑ p ∈ d.divisorsAntidiagonal,
        if p.2.Coprime v ∧ p.1 ∣ n then
          (μ p.2 : ℂ) / ((p.1 : ℂ) * (p.2 : ℂ) ^ 2) *
            row a b z (n : ZMod u) ((n / p.1 : ℕ) : ZMod v) p.1
        else 0 := by
  have hd0 : d ≠ 0 := by obtain ⟨k, hk⟩ := hd; omega
  have : NeZero d := ⟨hd0⟩
  rw [liftRow, dite_eq_right hd0]
  simp only [C_join_nat hcop, C_lift hv hd, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  split
  · simp only [row, mul_sum]
    refine Fintype.sum_congr _ _ fun γ => ?_
    ring
  · simp

theorem row_gcd (a : Γ → Vec u) (b : Γ → Vec v) (z : Γ → ℂ) (hv : Odd v) (h : ℕ) :
    ∃ w : (ZMod v)ˣ, ∀ (x : ZMod u) (r : ZMod v),
      row a b z x r h = row a b z x ((w : ZMod v) * r) (h.gcd v) := by
  obtain ⟨w, hw⟩ := K_gcd hv h
  exact ⟨w, fun x r => by simp only [row, hw]⟩

theorem norm_moebius_le (e : ℕ) : ‖(μ e : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)

/-- A bound for a single lifted row, with a separate majorant at each divisor. -/
theorem liftRow_norm_le (a : Γ → Vec u) (b : Γ → Vec v) (z : Γ → ℂ) (n : ℕ)
    {d : ℕ} (hv : Odd v) (hd : Odd d) (hcop : u.Coprime (v * d))
    (M : ℕ → ℝ) (hM : ∀ t, 0 ≤ M t)
    (hrow : ∀ (x : ZMod u) (r : ZMod v) (t : ℕ), t ∣ v → ‖row a b z x r t‖ ≤ M t) :
    ‖liftRow a b z n d‖ ≤ ∑ p ∈ d.divisorsAntidiagonal,
      if p.1 ∣ n then M (p.1.gcd v) / (p.1 : ℝ) * (1 / (p.2 : ℝ) ^ 2) else 0 := by
  rw [liftRow_eq a b z n hv hd hcop]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  by_cases hn : p.1 ∣ n
  · rw [ite_eq_left hn]
    by_cases he : p.2.Coprime v
    · rw [ite_eq_left (And.intro he hn)]
      obtain ⟨w, hw⟩ := row_gcd a b z hv p.1
      rw [hw, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
      calc
        _ ≤ (1 / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2)) * M (p.1.gcd v) :=
          mul_le_mul (div_le_div_of_nonneg_right (norm_moebius_le p.2) (by positivity))
            (hrow _ _ _ (Nat.gcd_dvd_right _ _)) (norm_nonneg _) (by positivity)
        _ = _ := by rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
    · rw [ite_eq_right (fun h => he h.1), norm_zero]
      exact mul_nonneg (div_nonneg (hM _) (Nat.cast_nonneg _)) (by positivity)
  · rw [ite_eq_right (fun h => hn h.2), ite_eq_right hn, norm_zero]

/-- The square sum over `x,r` for one coefficient, uniform in `t`. -/
theorem row_coeff_energy (a : Vec u) (b : Vec v) (t : ℕ) :
    ∑ x : ZMod u, ∑ r : ZMod v, ‖C x a * K r (t : ZMod v) b‖ ^ 2 ≤
      16 / ((u : ℝ) * v) ^ 2 := by
  simp only [norm_mul, mul_pow, ← mul_sum, ← sum_mul]
  refine (mul_le_mul (C_energy_le a) (K_energy_le (t : ZMod v) b)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_
  rw [div_mul_div_comm, mul_one]

end Odd4.Low
