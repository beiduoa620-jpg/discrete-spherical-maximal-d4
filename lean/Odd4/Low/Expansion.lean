module

public import Odd4.Low.Quotient
public import Odd4.Jacobi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exact finite Fourier expansion of a single denominator

The choice of squared radius enters through the scalar `scaleCoeff` and
two phases of modulus one. The operator `unitOn` is independent of the
squared radius. The `C`-expansion of `qOn` will let us regroup denominators
by the order of the rational frequency.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset Odd4.Finite ZMod

variable {N q : ℕ} [NeZero N] [NeZero q]

def waveOn (R : ℕ) (t : ℤ) (η : RealVec) (f : Vec N → ℂ) : Vec N → ℂ :=
  action (fun ξ => W4 R t (η - frequency ξ)) f

theorem waveOn_eq (R : ℕ) (t : ℤ) (η : RealVec) (f : Vec N → ℂ) (x : Vec N) :
    waveOn R t η f x = (∑ v ∈ cube (4 * R),
      (window R v : ℂ) * phase R t (Q v) * pairPhase η v * f (x - reduce N v)) / (R : ℂ) ^ 4 := by
  let K (v : Point) := (window R v : ℂ) * phase R t (Q v) * pairPhase η v / (R : ℂ) ^ 4
  have he : (fun ξ : Vec N => W4 R t (η - frequency ξ)) = symbol N (cube (4 * R)) K := by
    funext ξ
    rw [W4_eq, symbol, sum_div]
    refine sum_congr rfl fun v _ => ?_
    rw [pairPhase_sub]
    dsimp only [K]
    ring
  rw [waveOn, he, action_symbol, convolve, sum_div]
  exact sum_congr rfl fun v _ => div_mul_eq_mul_div _ _ _

def unitOn (R : ℕ) (t : ℤ) (a : (ZMod q)ˣ) (f : Vec N → ℂ) : Vec N → ℂ :=
  action (fun ξ => unitMultiplier R t a (frequency ξ)) f

theorem unitOn_sum (R : ℕ) (t : ℤ) (a : (ZMod q)ˣ) (f : Vec N → ℂ) (x : Vec N) :
    unitOn R t a f x = ∑ b : Vec q, G a b * waveOn R t (frequency b) f x :=
  action_sum univ (fun b ξ => W4 R t (frequency b - frequency ξ)) (G a) f x

theorem unitOn_energy {R : ℕ} (hR : 64 ≤ R) (t : ℤ) (a : (ZMod q)ˣ) (f : Vec N → ℂ) :
    ∑ x, ‖unitOn R t a f x‖ ^ 2 ≤
      (4 / (q : ℝ) ^ 2 * (gridCost * gain t * (1 + q * time t / R) ^ 4)) ^ 2 *
        ∑ x, ‖f x‖ ^ 2 :=
  action_energy_le _ f (fun ξ => unitMultiplier_norm hR t a (frequency ξ))

theorem unitOn_eq (R : ℕ) (t : ℤ) (a : (ZMod q)ˣ) (f : Vec N → ℂ) (x : Vec N) :
    unitOn R t a f x = (∑ v ∈ cube (4 * R),
      (window R v : ℂ) * phase R t (Q v) * stdAddChar ((a : ZMod q) * (Q v : ZMod q)) *
        f (x - reduce N v)) / (R : ℂ) ^ 4 := by
  rw [unitOn_sum]
  simp only [waveOn_eq, mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm]
  refine congrArg (· / (R : ℂ) ^ 4) (sum_congr rfl (fun v _ => ?_))
  rw [reduce_Q, ← G_inversion, mul_sum, sum_mul]
  refine Fintype.sum_congr _ _ fun b => ?_
  rw [pairPhase_frequency]
  ring

def qOn (R q : ℕ) (t : ℤ) (n : ℕ) (f : Vec N → ℂ) (x : Vec N) : ℂ :=
  if hq : q = 0 then 0 else
    have : NeZero q := ⟨hq⟩
    ∑ a : (ZMod q)ˣ, stdAddChar ((n : ZMod q) * -(a : ZMod q)) * unitOn R t a f x

theorem qOn_sum (R : ℕ) (q : ℕ) [NeZero q] (t : ℤ) (n : ℕ) (f : Vec N → ℂ) (x : Vec N) :
    qOn R q t n f x =
      ∑ b : Vec q, C (n : ZMod q) b * waveOn R t (frequency b) f x := by
  rw [qOn, dite_eq_right (NeZero.ne q)]
  simp only [unitOn_sum, C, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem qOn_eq (R : ℕ) (q : ℕ) [NeZero q] (t : ℤ) (n : ℕ) (f : Vec N → ℂ) (x : Vec N) :
    qOn R q t n f x = (∑ v ∈ cube (4 * R),
      (window R v : ℂ) * phase R t (Q v) * Low.ram q (Q v - n) *
        f (x - reduce N v)) / (R : ℂ) ^ 4 := by
  rw [qOn, dite_eq_right (NeZero.ne q)]
  simp only [unitOn_eq, mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm]
  refine congrArg (· / (R : ℂ) ^ 4) (sum_congr rfl (fun v _ => ?_))
  rw [ram_eq, Odd4.Finite.ram, mul_sum, sum_mul]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [Int.cast_sub, Int.cast_natCast,
    show (a : ZMod q) * ((Q v : ZMod q) - n) =
      (n : ZMod q) * -(a : ZMod q) + a * (Q v : ZMod q) by ring, AddChar.map_add_eq_mul]
  ring

def scaleCoeff (R n : ℕ) : ℂ := (R : ℂ) ^ 2 / ((sphere n).card : ℂ)

theorem scaleCoeff_le_rho {R n : ℕ} (hn : Admissible n) (hR : R ^ 2 ≤ n) :
    ‖scaleCoeff R n‖ ≤ 1 / rho n := by
  have hρ : 0 < rho n := zero_lt_one.trans_le (one_le_rho hn.pos.ne')
  have hr : (R : ℝ) ^ 2 ≤ n := by exact_mod_cast hR
  have hc : ((sphere n).card : ℝ) = 8 * ((n : ℝ) * rho n) := by
    rw [mul_rho_eq_divisorSum, jacobi hn, Nat.cast_mul, Nat.cast_ofNat]
    rfl
  rw [scaleCoeff, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
    div_le_div_iff₀ (card_sphere_pos n) hρ, hc, one_mul]
  nlinarith [mul_le_mul_of_nonneg_right hr hρ.le,
    mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hρ.le]

theorem scaleCoeff_le_one {R n : ℕ} (hn : Admissible n) (hR : R ^ 2 ≤ n) :
    ‖scaleCoeff R n‖ ≤ 1 :=
  (scaleCoeff_le_rho hn hR).trans (div_le_self zero_le_one (one_le_rho hn.pos.ne'))

def finiteD (W : Weights) (R q n : ℕ) (f : Vec N → ℂ) (x : Vec N) : ℂ :=
  ((R : ℂ) ^ 2 * ((sphere n).card : ℂ))⁻¹ *
    convolve N (cube (4 * R)) (kernel W R q n) f x

theorem finiteD_eq_sum {W : Weights} {A : ℝ} (hW : WeightLaws W A)
    {R : ℕ} (hR : 64 ≤ R) (hq : 1 ≤ q) (hq' : q ≤ 2 * R)
    (n : ℕ) (f : Vec N → ℂ) (x : Vec N) :
    finiteD W R q n f x = scaleCoeff R n * ∑ t ∈ freq R,
      W.H R q t * phase R t (-(n : ℤ)) * qOn R q t n f x := by
  have hr : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs : ((sphere n).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (sphere_card_pos n).ne'
  rw [finiteD, convolve]
  simp only [kernel, hW.expand R q hR hq hq', mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [qOn_eq, sum_div, mul_sum, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sub_eq_add_neg, phase_add, scaleCoeff]
  field_simp

end Odd4.Low
