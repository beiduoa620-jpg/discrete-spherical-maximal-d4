module

public import Odd4.Low.Gauss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The coefficients at a rational frequency

A vector `b : Vec q` represents `b/q` on the torus. The definitions of `G`,
`C` and `K` use this common denominator, with no primitivity condition on `b`.
All norm identities here use counting measure on the residue class ring.
-/

@[expose] public section

noncomputable section

namespace Odd4.Low

open Finset ZMod Odd4.Finite

variable {q : ℕ} [NeZero q]

/-- Normalised Fourier transform of the quadratic phase. -/
def G (a : (ZMod q)ˣ) (b : Vec q) : ℂ :=
  ((q : ℂ) ^ 4)⁻¹ * ∑ z : Vec q, stdAddChar ((a : ZMod q) * quad z - dotProduct b z)

/-- Sum over the reduced fractions with denominator `q`. -/
def C (n : ZMod q) (b : Vec q) : ℂ :=
  ∑ a : (ZMod q)ˣ, stdAddChar (n * -(a : ZMod q)) * G a b

/-- The two-parameter sum from the odd part of the denominator. -/
def K (r t : ZMod q) (b : Vec q) : ℂ :=
  ∑ a : (ZMod q)ˣ, stdAddChar (r * -(a : ZMod q)) *
    (((q : ℂ) ^ 2)⁻¹ * stdAddChar (-((4 * (a : ZMod q))⁻¹ * t * quad b)))

theorem std_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod q) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

theorem G_eq_prod (a : (ZMod q)ˣ) (b : Vec q) :
    G a b = ((q : ℂ) ^ 4)⁻¹ * ∏ i, g a (b i) := by
  unfold G g
  rw [Fintype.prod_sum (fun (i : Fin 4) (z : ZMod q) =>
    stdAddChar ((a : ZMod q) * z ^ 2 - b i * z))]
  refine congrArg (((q : ℂ) ^ 4)⁻¹ * ·) (Fintype.sum_congr _ _ fun z => ?_)
  rw [← std_sum, sum_sub_distrib, ← mul_sum]
  rfl

/-- Finite Fourier inversion, with the positive sign in the reconstructed chirp. -/
theorem G_inversion (a : (ZMod q)ˣ) (x : Vec q) :
    ∑ b : Vec q, G a b * stdAddChar (dotProduct b x) =
      stdAddChar ((a : ZMod q) * quad x) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp only [G, mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]
  have hinner (z : Vec q) :
      (∑ b : Vec q, stdAddChar ((a : ZMod q) * quad z - dotProduct b z) *
        stdAddChar (dotProduct b x)) =
        stdAddChar ((a : ZMod q) * quad z) * (if z = x then (q : ℂ) ^ 4 else 0) := by
    have h := Finite.sum_char_dot (x - z)
    simp only [sub_eq_zero, eq_comm (a := x) (b := z)] at h
    rw [← h, mul_sum]
    refine Fintype.sum_congr _ _ fun b => ?_
    rw [dotProduct_comm (x - z), dotProduct_sub, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [hinner, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  field_simp

/-- The Fourier coefficient bound for every modulus. -/
theorem G_norm_le (a : (ZMod q)ˣ) (b : Vec q) :
    ‖G a b‖ ≤ 4 / (q : ℝ) ^ 2 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hprod : (∏ i, ‖g a (b i)‖) ≤ 4 * (q : ℝ) ^ 2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [← prod_pow]
    calc
      _ ≤ ∏ _i : Fin 4, 2 * (q : ℝ) :=
        prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => g_norm_sq_le a (b i))
      _ = _ := by simp only [prod_const, card_univ, Fintype.card_fin]; ring
  rw [G_eq_prod, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_prod]
  refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq ?_
  field_simp

/-- The phase for odd moduli after completing four squares. -/
theorem G_odd (hq : Odd q) (a : (ZMod q)ˣ) (b : Vec q) :
    G a b = ((q : ℂ) ^ 2)⁻¹ * stdAddChar (-((4 * (a : ZMod q))⁻¹ * quad b)) := by
  have hqn : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [G_eq_prod, prod_congr rfl (fun i _ => g_odd hq a (b i))]
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    g_zero_fourth hq, ← std_sum, sum_neg_distrib, ← mul_sum, quad]
  field_simp

theorem C_eq_K_one (hq : Odd q) (n : ZMod q) (b : Vec q) : C n b = K n 1 b := by
  simp only [C, K, G_odd hq, mul_one]

theorem units_card_le (q : ℕ) [NeZero q] : (Fintype.card (ZMod q)ˣ : ℝ) ≤ q := by
  have h := Fintype.card_le_of_injective (fun a : (ZMod q)ˣ => (a : ZMod q))
    (fun _ _ h => Units.ext h)
  rw [ZMod.card] at h
  exact_mod_cast h

theorem C_energy (b : Vec q) :
    (∑ n, ‖C n b‖ ^ 2) = (q : ℝ) * ∑ a : (ZMod q)ˣ, ‖G a b‖ ^ 2 :=
  char_energy (fun a : (ZMod q)ˣ => -(a : ZMod q))
    (fun _ _ h => Units.ext (neg_injective h)) (fun a => G a b)

theorem C_energy_le (b : Vec q) :
    (∑ n, ‖C n b‖ ^ 2) ≤ 16 / (q : ℝ) ^ 2 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [C_energy]
  calc
    _ ≤ (q : ℝ) * ∑ _a : (ZMod q)ˣ, (4 / (q : ℝ) ^ 2) ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (G_norm_le a b) 2) hq.le
    _ ≤ (q : ℝ) * (q * (4 / (q : ℝ) ^ 2) ^ 2) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      gcongr
      exact_mod_cast units_card_le q
    _ = _ := by field_simp; ring

theorem K_energy (t : ZMod q) (b : Vec q) :
    (∑ r, ‖K r t b‖ ^ 2) = (Fintype.card (ZMod q)ˣ : ℝ) / (q : ℝ) ^ 3 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  unfold K
  rw [char_energy (fun a : (ZMod q)ˣ => -(a : ZMod q))
    (fun _ _ h => Units.ext (neg_injective h))]
  simp only [norm_mul, AddChar.norm_apply, norm_inv, norm_pow, Complex.norm_natCast, mul_one,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem K_energy_le (t : ZMod q) (b : Vec q) :
    (∑ r, ‖K r t b‖ ^ 2) ≤ 1 / (q : ℝ) ^ 2 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [K_energy]
  refine (div_le_div_of_nonneg_right (units_card_le q) (by positivity : 0 ≤ (q : ℝ) ^ 3)).trans_eq ?_
  field_simp

theorem C_norm_le (n : ZMod q) (b : Vec q) : ‖C n b‖ ≤ 4 / (q : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (single_le_sum (f := fun r => ‖C r b‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ n)).trans ?_
  refine (C_energy_le b).trans_eq ?_
  rw [div_pow]
  norm_num

theorem K_norm_le (r t : ZMod q) (b : Vec q) : ‖K r t b‖ ≤ 1 / (q : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (single_le_sum (f := fun n => ‖K n t b‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ r)).trans ?_
  simpa only [div_pow, one_pow] using K_energy_le t b

end Odd4.Low
